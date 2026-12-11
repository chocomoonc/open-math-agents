import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2.H3`

3-coordinate iterative degree peeling on a dense triple system `T ⊆ S × S × S`:
repeatedly deleting all triples touching a coordinate value of degree `< (η/6) * n`
removes each coordinate value in each of the 3 slots at most once (at most `3 * |S| ≤ 3 * n`
peeling steps), losing at most `3 * n * (η/6) * n = (η/2) * n^2` triples.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

private lemma triple_peel_poly {α : Type*} [Fintype α] [DecidableEq α]
    (θ : ℝ) (hθ : 0 ≤ θ) :
    ∀ k : ℕ, ∀ T : Finset (α × α × α),
      (Finset.univ.filter (fun x : α => ∃ e ∈ T, e.1 = x)).card +
      (Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.1 = x)).card +
      (Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.2 = x)).card ≤ k →
      ∃ T' ⊆ T,
        (T.card : ℝ) ≤ (T'.card : ℝ) + θ *
          (((Finset.univ.filter (fun x : α => ∃ e ∈ T, e.1 = x)).card +
            (Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.1 = x)).card +
            (Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.2 = x)).card : ℕ) : ℝ) ∧
        ∀ t ∈ T',
          θ ≤ ((T'.filter (fun u => u.1 = t.1)).card : ℝ) ∧
          θ ≤ ((T'.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
          θ ≤ ((T'.filter (fun u => u.2.2 = t.2.2)).card : ℝ) := by
  let a1 (T : Finset (α × α × α)) := Finset.univ.filter (fun x : α => ∃ e ∈ T, e.1 = x)
  let a2 (T : Finset (α × α × α)) := Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.1 = x)
  let a3 (T : Finset (α × α × α)) := Finset.univ.filter (fun x : α => ∃ e ∈ T, e.2.2 = x)
  intro k
  induction k with
  | zero =>
    intro T hTk
    refine ⟨T, Subset.rfl, ?_, ?_⟩
    · have : 0 ≤ θ * (((a1 T).card + (a2 T).card + (a3 T).card : ℕ) : ℝ) := by positivity
      linarith
    · intro t ht
      have hpos : 0 < (a1 T).card := card_pos.mpr ⟨t.1, mem_filter.mpr ⟨mem_univ _, t, ht, rfl⟩⟩
      dsimp only [a1] at hpos; omega
  | succ k ih =>
    intro T hTk
    by_cases hgood : ∀ t ∈ T,
        θ ≤ ((T.filter (fun u => u.1 = t.1)).card : ℝ) ∧
        θ ≤ ((T.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
        θ ≤ ((T.filter (fun u => u.2.2 = t.2.2)).card : ℝ)
    · refine ⟨T, Subset.rfl, ?_, hgood⟩
      have : 0 ≤ θ * (((a1 T).card + (a2 T).card + (a3 T).card : ℕ) : ℝ) := by positivity
      linarith
    · push Not at hgood
      obtain ⟨e₀, he₀, hbad⟩ := hgood
      have hstep : ∀ T' : Finset (α × α × α), T' ⊆ T →
          (T.card : ℝ) - (T'.card : ℝ) < θ →
          (a1 T').card + (a2 T').card + (a3 T').card + 1 ≤ (a1 T).card + (a2 T).card + (a3 T).card →
          ∃ T₂ ⊆ T,
            (T.card : ℝ) ≤ (T₂.card : ℝ) + θ * (((a1 T).card + (a2 T).card + (a3 T).card : ℕ) : ℝ) ∧
            ∀ t ∈ T₂,
              θ ≤ ((T₂.filter (fun u => u.1 = t.1)).card : ℝ) ∧
              θ ≤ ((T₂.filter (fun u => u.2.1 = t.2.1)).card : ℝ) ∧
              θ ≤ ((T₂.filter (fun u => u.2.2 = t.2.2)).card : ℝ) := by
        intro T' hsub hdiff hpot
        obtain ⟨T₂, hT₂sub, hT₂card, hT₂deg⟩ := ih T' (by dsimp only [a1, a2, a3] at hpot; omega)
        refine ⟨T₂, Subset.trans hT₂sub hsub, ?_, hT₂deg⟩
        have hpotR : (((a1 T').card + (a2 T').card + (a3 T').card : ℕ) : ℝ) + 1 ≤
            (((a1 T).card + (a2 T).card + (a3 T).card : ℕ) : ℝ) := by exact_mod_cast hpot
        nlinarith
      rcases lt_or_ge ((T.filter (fun u => u.1 = e₀.1)).card : ℝ) θ with h1 | h1
      · let T' := T.filter (fun u => u.1 ≠ e₀.1)
        have hsub : T' ⊆ T := filter_subset _ _
        have hsp : ((T.filter (fun u => u.1 = e₀.1)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
          exact_mod_cast card_filter_add_card_filter_not (s := T) (fun u => u.1 = e₀.1)
        have ha1 : (a1 T').card + 1 ≤ (a1 T).card := by
          have hm : e₀.1 ∈ a1 T := mem_filter.mpr ⟨mem_univ _, e₀, he₀, rfl⟩
          have hs : a1 T' ⊆ (a1 T).erase e₀.1 := fun x hx => by
            rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
            exact mem_erase.mpr ⟨(mem_filter.mp hf).2, mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩⟩
          have hc := card_le_card hs
          rw [card_erase_of_mem hm] at hc
          have hp := card_pos.mpr ⟨e₀.1, hm⟩
          omega
        have ha2 : (a2 T').card ≤ (a2 T).card := card_le_card fun x hx => by
          rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
        have ha3 : (a3 T').card ≤ (a3 T).card := card_le_card fun x hx => by
          rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
          exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
        exact hstep T' hsub (by linarith) (by omega)
      · rcases lt_or_ge ((T.filter (fun u => u.2.1 = e₀.2.1)).card : ℝ) θ with h2 | h2
        · let T' := T.filter (fun u => u.2.1 ≠ e₀.2.1)
          have hsub : T' ⊆ T := filter_subset _ _
          have hsp : ((T.filter (fun u => u.2.1 = e₀.2.1)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
            exact_mod_cast card_filter_add_card_filter_not (s := T) (fun u => u.2.1 = e₀.2.1)
          have ha2 : (a2 T').card + 1 ≤ (a2 T).card := by
            have hm : e₀.2.1 ∈ a2 T := mem_filter.mpr ⟨mem_univ _, e₀, he₀, rfl⟩
            have hs : a2 T' ⊆ (a2 T).erase e₀.2.1 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
              exact mem_erase.mpr ⟨(mem_filter.mp hf).2, mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩⟩
            have hc := card_le_card hs
            rw [card_erase_of_mem hm] at hc
            have hp := card_pos.mpr ⟨e₀.2.1, hm⟩
            omega
          have ha1 : (a1 T').card ≤ (a1 T).card := card_le_card fun x hx => by
            rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
          have ha3 : (a3 T').card ≤ (a3 T).card := card_le_card fun x hx => by
            rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
          exact hstep T' hsub (by linarith) (by omega)
        · have h3 : ((T.filter (fun u => u.2.2 = e₀.2.2)).card : ℝ) < θ := hbad h1 h2
          let T' := T.filter (fun u => u.2.2 ≠ e₀.2.2)
          have hsub : T' ⊆ T := filter_subset _ _
          have hsp : ((T.filter (fun u => u.2.2 = e₀.2.2)).card : ℝ) + (T'.card : ℝ) = (T.card : ℝ) := by
            exact_mod_cast card_filter_add_card_filter_not (s := T) (fun u => u.2.2 = e₀.2.2)
          have ha3 : (a3 T').card + 1 ≤ (a3 T).card := by
            have hm : e₀.2.2 ∈ a3 T := mem_filter.mpr ⟨mem_univ _, e₀, he₀, rfl⟩
            have hs : a3 T' ⊆ (a3 T).erase e₀.2.2 := fun x hx => by
              rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
              exact mem_erase.mpr ⟨(mem_filter.mp hf).2, mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩⟩
            have hc := card_le_card hs
            rw [card_erase_of_mem hm] at hc
            have hp := card_pos.mpr ⟨e₀.2.2, hm⟩
            omega
          have ha1 : (a1 T').card ≤ (a1 T).card := card_le_card fun x hx => by
            rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
          have ha2 : (a2 T').card ≤ (a2 T).card := card_le_card fun x hx => by
            rcases (mem_filter.mp hx).2 with ⟨f, hf, rfl⟩
            exact mem_filter.mpr ⟨mem_univ _, f, hsub hf, rfl⟩
          exact hstep T' hsub (by linarith) (by omega)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H3 := by
  intro η hη n S hSn T hT
  let θ : ℝ := (η / 6) * (n : ℝ)
  have hθ : 0 ≤ θ := by positivity
  obtain ⟨T', hT'sub, hT'card, hT'deg⟩ := triple_peel_poly (α := ↥S) θ hθ _ T le_rfl
  refine ⟨T', hT'sub, ?_, hT'deg⟩
  have hle1 : (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.1 = x)).card ≤ S.card := by
    calc _ ≤ (Finset.univ : Finset ↥S).card := card_le_card (filter_subset _ _)
      _ = S.card := by rw [card_univ, Fintype.card_coe]
  have hle2 : (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.1 = x)).card ≤ S.card := by
    calc _ ≤ (Finset.univ : Finset ↥S).card := card_le_card (filter_subset _ _)
      _ = S.card := by rw [card_univ, Fintype.card_coe]
  have hle3 : (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.2 = x)).card ≤ S.card := by
    calc _ ≤ (Finset.univ : Finset ↥S).card := card_le_card (filter_subset _ _)
      _ = S.card := by rw [card_univ, Fintype.card_coe]
  have hsum_le : (((Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.1 = x)).card +
      (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.1 = x)).card +
      (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.2 = x)).card : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    have : (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.1 = x)).card +
      (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.1 = x)).card +
      (Finset.univ.filter (fun x : ↥S => ∃ e ∈ T, e.2.2 = x)).card ≤ 3 * n := by omega
    exact_mod_cast this
  have hmul := mul_le_mul_of_nonneg_left hsum_le hθ
  dsimp only [θ] at hmul hT'card
  nlinarith
