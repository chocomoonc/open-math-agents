import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1
import Mathlib

open scoped BigOperators

namespace BoundedRatioGap

private lemma one_add_inv_pow_le {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    (1 + x) ^ n ≤ 1 + (3 : ℚ) ^ n * x := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [pow_succ, pow_succ]
    have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ n := one_le_pow₀ (by norm_num)
    have hmul : (1 + x) ^ n * (1 + x) ≤ (1 + (3 : ℚ) ^ n * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hx3 : x ≤ (3 : ℚ) ^ n * x := by nlinarith
    have hxx : (3 : ℚ) ^ n * (x * x) ≤ (3 : ℚ) ^ n * x :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hstep : (1 + (3 : ℚ) ^ n * x) * (1 + x) ≤ 1 + (3 : ℚ) ^ n * 3 * x := by linarith
    exact le_trans hmul hstep

private lemma prod_ratio_gap :
    ∀ (K : ℕ) (q : ℚ), 0 < q →
      ∃ δ : ℚ, 0 < δ ∧ ∀ T : Finset ℕ, T.card ≤ K → (∀ p ∈ T, 0 < p) →
        (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) < q →
        (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) ≤ q - δ := by
  intro K
  induction K with
  | zero =>
    intro q hq
    by_cases h1 : 1 < q
    · refine ⟨q - 1, by linarith, ?_⟩
      intro T hT _ _
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      subst hTe
      simp
    · refine ⟨1, by norm_num, ?_⟩
      intro T hT _ hlt
      have hTe : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
      subst hTe
      simp at hlt
      linarith
  | succ K ih =>
    intro q hq
    by_cases h1 : 1 < q
    · -- Choose M so that 1 + 2^(K+1) / M ≤ (1 + q) / 2
      have hq1 : 0 < (q - 1) / 2 := by linarith
      obtain ⟨M, hM⟩ := exists_nat_gt ((3 : ℚ) ^ (K + 1) / ((q - 1) / 2))
      have hM1 : 1 ≤ M := by
        have hpos : (0 : ℚ) < (3 : ℚ) ^ (K + 1) / ((q - 1) / 2) := by positivity
        have : (0 : ℚ) < M := lt_trans hpos hM
        exact_mod_cast (show 0 < M by exact_mod_cast this)
      have hM_bound : (1 + (1 : ℚ) / (M : ℚ)) ^ (K + 1) ≤ (1 + q) / 2 := by
        have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
        have hx1 : (1 : ℚ) / (M : ℚ) ≤ 1 := by
          rw [div_le_one hMpos]; exact_mod_cast hM1
        have hstep := one_add_inv_pow_le (by positivity) hx1 (K + 1)
        have hdiv : (3 : ℚ) ^ (K + 1) * (1 / (M : ℚ)) ≤ (q - 1) / 2 := by
          have : (3 : ℚ) ^ (K + 1) < (M : ℚ) * ((q - 1) / 2) := by
            rwa [div_lt_iff₀ hq1] at hM
          rw [mul_one_div, div_le_iff₀ hMpos]
          linarith
        linarith
      -- For each m ∈ Finset.Ico 1 M, apply ih to q / (1 + 1 / m)
      have hrec : ∀ m ∈ Finset.Ico 1 M, ∃ δ : ℚ, 0 < δ ∧
          ∀ T' : Finset ℕ, T'.card ≤ K → (∀ p ∈ T', 0 < p) →
            (∏ p ∈ T', (1 + (1 : ℚ) / (p : ℚ))) < q / (1 + 1 / (m : ℚ)) →
            (∏ p ∈ T', (1 + (1 : ℚ) / (p : ℚ))) ≤ q / (1 + 1 / (m : ℚ)) - δ := by
        intro m hm
        have hmpos : (0 : ℚ) < m := by
          have := (Finset.mem_Ico.mp hm).1
          exact_mod_cast (show 0 < m by omega)
        exact ih (q / (1 + 1 / (m : ℚ))) (by positivity)
      choose f hf using hrec
      let S := (Finset.Ico 1 M).attach.image (fun m => f m.1 m.2)
      let δ₀ : ℚ := if hS : S.Nonempty then min ((q - 1) / 2) (S.min' hS) else (q - 1) / 2
      have hδ₀ : 0 < δ₀ := by
        dsimp only [δ₀]
        split_ifs with hS
        · apply lt_min hq1
          have hmem := Finset.min'_mem S hS
          rw [Finset.mem_image] at hmem
          obtain ⟨⟨m, hm⟩, _, heq⟩ := hmem
          rw [← heq]
          exact (hf m hm).1
        · exact hq1
      refine ⟨δ₀, hδ₀, ?_⟩
      intro T hT hTpos hlt
      by_cases hTe : T = ∅
      · subst hTe
        simp only [Finset.prod_empty]
        have hle : δ₀ ≤ (q - 1) / 2 := by
          dsimp only [δ₀]; split_ifs <;> [exact min_le_left _ _; exact le_refl _]
        linarith
      · have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
        set m := T.min' hTne
        have hmT : m ∈ T := Finset.min'_mem T hTne
        have hmpos : 0 < m := hTpos m hmT
        by_cases hmM : M ≤ m
        · have hle_each : ∀ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) ≤ 1 + 1 / (M : ℚ) := by
            intro p hp
            have hMp : M ≤ p := le_trans hmM (Finset.min'_le T p hp)
            have hMpos' : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
            have hMp' : (M : ℚ) ≤ p := by exact_mod_cast hMp
            have : (1 : ℚ) / (p : ℚ) ≤ 1 / (M : ℚ) := one_div_le_one_div_of_le hMpos' hMp'
            linarith
          have hprod_le : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) ≤
              (1 + (1 : ℚ) / (M : ℚ)) ^ T.card := by
            calc (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)))
                ≤ ∏ _p ∈ T, (1 + (1 : ℚ) / (M : ℚ)) :=
                  Finset.prod_le_prod (fun p _ => by positivity) hle_each
              _ = (1 + (1 : ℚ) / (M : ℚ)) ^ T.card := Finset.prod_const _
          have hpow_le : (1 + (1 : ℚ) / (M : ℚ)) ^ T.card ≤ (1 + (1 : ℚ) / (M : ℚ)) ^ (K + 1) :=
            pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hT
          have hδ_le : δ₀ ≤ (q - 1) / 2 := by
            dsimp only [δ₀]; split_ifs <;> [exact min_le_left _ _; exact le_refl _]
          linarith
        · have hmIco : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hmpos, by omega⟩
          have hmposq : (0 : ℚ) < m := by exact_mod_cast hmpos
          have h1m : (1 : ℚ) ≤ 1 + 1 / (m : ℚ) := by
            have : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
            linarith
          have h1mpos : (0 : ℚ) < 1 + 1 / (m : ℚ) := by positivity
          have hsplit : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) =
              (1 + 1 / (m : ℚ)) * (∏ p ∈ T.erase m, (1 + (1 : ℚ) / (p : ℚ))) :=
            (Finset.mul_prod_erase T (fun p => 1 + (1 : ℚ) / (p : ℚ)) hmT).symm
          have hcard' : (T.erase m).card ≤ K := by
            rw [Finset.card_erase_of_mem hmT]; omega
          have hpos' : ∀ p ∈ T.erase m, 0 < p := fun p hp => hTpos p (Finset.mem_of_mem_erase hp)
          have hlt' : (∏ p ∈ T.erase m, (1 + (1 : ℚ) / (p : ℚ))) < q / (1 + 1 / (m : ℚ)) := by
            rw [lt_div_iff₀ h1mpos]
            rw [hsplit] at hlt
            linarith
          have hgap := (hf m hmIco).2 (T.erase m) hcard' hpos' hlt'
          have hmul : (1 + 1 / (m : ℚ)) * (∏ p ∈ T.erase m, (1 + (1 : ℚ) / (p : ℚ))) ≤
              q - (1 + 1 / (m : ℚ)) * f m hmIco := by
            have := mul_le_mul_of_nonneg_left hgap h1mpos.le
            rw [mul_sub, mul_div_cancel₀ _ h1mpos.ne'] at this
            exact this
          have hfm_ge : δ₀ ≤ f m hmIco := by
            have hmemS : f m hmIco ∈ S :=
              Finset.mem_image.mpr ⟨⟨m, hmIco⟩, Finset.mem_attach _ _, rfl⟩
            have hSne : S.Nonempty := ⟨_, hmemS⟩
            dsimp only [δ₀]
            rw [dif_pos hSne]
            exact le_trans (min_le_right _ _) (Finset.min'_le S _ hmemS)
          have hmul_f : f m hmIco ≤ (1 + 1 / (m : ℚ)) * f m hmIco := by
            nlinarith [(hf m hmIco).1]
          rw [hsplit]
          linarith
    · -- q ≤ 1: impossible since every factor ≥ 1
      refine ⟨1, by norm_num, ?_⟩
      intro T _ _ hlt
      have hge1 : (1 : ℚ) ≤ ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) :=
        Finset.one_le_prod fun p _ => by
          have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
          linarith
      linarith

end BoundedRatioGap

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1.H3 := by
  intro A B K hA hB
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hBq : (0 : ℚ) < B := by exact_mod_cast hB
  obtain ⟨δ, hδ, hgap⟩ := BoundedRatioGap.prod_ratio_gap K ((B : ℚ) / (A : ℚ)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℚ) / (A : ℚ) / δ)
  refine (Set.finite_Iio N).subset ?_
  intro a ha
  obtain ⟨T, hTK, hTpos, heq⟩ := ha
  have hprod_pos : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hTpos p hp
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h12a_pos : (0 : ℚ) < 1 + (2 : ℚ) ^ a := by positivity
  have hrat : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) =
      ((B : ℚ) / (A : ℚ)) * ((2 : ℚ) ^ a / (1 + (2 : ℚ) ^ a)) := by
    have hprod_eq : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) =
        (∏ p ∈ T, ((1 + p : ℕ) : ℚ)) / (∏ p ∈ T, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hTpos p hp).ne'
      push_cast
      field_simp
      ring
    have heqq : (A : ℚ) * (1 + (2 : ℚ) ^ a) * (∏ p ∈ T, ((1 + p : ℕ) : ℚ)) =
        (B : ℚ) * (2 : ℚ) ^ a * (∏ p ∈ T, (p : ℚ)) := by
      have hcast : ((A * (1 + 2 ^ a) * ∏ p ∈ T, (1 + p) : ℕ) : ℚ) =
          ((B * 2 ^ a * ∏ p ∈ T, p : ℕ) : ℚ) := by exact_mod_cast heq
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod] using hcast
    rw [hprod_eq]
    field_simp [hAq.ne', h12a_pos.ne', hprod_pos.ne']
    linarith
  have hlt : (∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ))) < (B : ℚ) / (A : ℚ) := by
    rw [hrat]
    have hfrac : (2 : ℚ) ^ a / (1 + (2 : ℚ) ^ a) < 1 := by
      rw [div_lt_one h12a_pos]; linarith
    nlinarith [div_pos hBq hAq]
  have hle := hgap T hTK hTpos hlt
  rw [hrat] at hle
  have hbound : δ ≤ ((B : ℚ) / (A : ℚ)) / (1 + (2 : ℚ) ^ a) := by
    have hident : ((B : ℚ) / (A : ℚ)) * ((2 : ℚ) ^ a / (1 + (2 : ℚ) ^ a)) =
        (B : ℚ) / (A : ℚ) - ((B : ℚ) / (A : ℚ)) / (1 + (2 : ℚ) ^ a) := by
      field_simp [h12a_pos.ne']
      ring
    linarith
  have h2a_lt : (2 : ℚ) ^ a < N := by
    have h1 : 1 + (2 : ℚ) ^ a ≤ (B : ℚ) / (A : ℚ) / δ := by
      rw [le_div_iff₀ hδ]
      rw [le_div_iff₀ h12a_pos] at hbound
      linarith
    linarith
  have ha_lt_2a : (a : ℚ) < (2 : ℚ) ^ a := by
    exact_mod_cast Nat.lt_two_pow_self (n := a)
  exact_mod_cast lt_trans ha_lt_2a h2a_lt
