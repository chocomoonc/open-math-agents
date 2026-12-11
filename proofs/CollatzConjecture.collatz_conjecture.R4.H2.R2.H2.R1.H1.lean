import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1
-- Step CollatzConjecture.collatz_conjecture.R4.H2.R2.H2.R1.H1
-- The dyadic-shell weight of all S-numbers is at most twice the weight of the odd S-numbers.
-- Each even S-number 2m in shell (j+1) maps (n ↦ n/2) injectively to an S-number m in shell j,
-- since S is closed under halving.  Hence cS (j+1) ≤ cO (j+1) + cS j, which telescopes.

open Finset

namespace OMA.CollatzR4H2R2H2R1H1

/-- The `j`-th dyadic shell `[2^j, 2^(j+1))`. -/
noncomputable def shell (j : ℕ) : Finset ℕ := Finset.Ico (2 ^ j) (2 ^ (j + 1))

open Classical in
/-- Number of `S`-elements in shell `j`. -/
noncomputable def cS (S : ℕ → Prop) (j : ℕ) : ℕ :=
  (Finset.filter (fun n => S n) (shell j)).card

open Classical in
/-- Number of odd `S`-elements in shell `j`. -/
noncomputable def cO (S : ℕ → Prop) (j : ℕ) : ℕ :=
  (Finset.filter (fun m => Odd m ∧ S m) (shell j)).card

open Classical in
/-- Partition of the `S`-elements of a finset by parity. -/
theorem card_split (S : ℕ → Prop) (T : Finset ℕ) :
    (T.filter (fun n => S n)).card =
      (T.filter (fun n => Odd n ∧ S n)).card + (T.filter (fun n => ¬ Odd n ∧ S n)).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hT, hSn⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inr ⟨hT, Nat.not_odd_iff_even.mpr he, hSn⟩
      · exact Or.inl ⟨hT, ho, hSn⟩
    · rintro (⟨hT, _, hSn⟩ | ⟨hT, _, hSn⟩) <;> exact ⟨hT, hSn⟩
  · rw [Finset.disjoint_left]
    rintro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    exact hn2.2.1 hn1.2.1

open Classical in
theorem base (S : ℕ → Prop) : cS S 0 = cO S 0 := by
  unfold cS cO shell
  have h1 : (Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) : Finset ℕ) = {1} := by decide
  rw [h1]
  rcases Classical.em (S 1) with h | h
  · rw [Finset.filter_singleton, Finset.filter_singleton, if_pos h,
      if_pos (show Odd 1 ∧ S 1 from ⟨by decide, h⟩)]
  · rw [Finset.filter_singleton, Finset.filter_singleton, if_neg h,
      if_neg (show ¬(Odd 1 ∧ S 1) from fun hh => h hh.2)]

open Classical in
theorem recur (S : ℕ → Prop) (hS : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) (j : ℕ) :
    cS S (j + 1) ≤ cO S (j + 1) + cS S j := by
  -- split S-elements of shell (j+1) into odd and even
  have hsplit :
      cS S (j + 1) = cO S (j + 1) +
        (Finset.filter (fun n => ¬ Odd n ∧ S n) (shell (j + 1))).card := by
    unfold cS cO
    exact card_split S (shell (j + 1))
  rw [hsplit]
  apply Nat.add_le_add_left
  -- injection n ↦ n/2 from even S-elements of shell (j+1) into S-elements of shell j
  apply Finset.card_le_card_of_injOn (fun n => n / 2)
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, shell, Finset.mem_Ico] at hn ⊢
    obtain ⟨⟨hlo, hhi⟩, hodd, hSn⟩ := hn
    have heven : 2 ∣ n := by
      rcases Nat.even_or_odd n with he | ho
      · exact he.two_dvd
      · exact absurd ho hodd
    obtain ⟨m, rfl⟩ := heven
    have hd : 2 * m / 2 = m := Nat.mul_div_cancel_left m (by norm_num)
    rw [hd]
    have hm1 : 1 ≤ m := by
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      have : (1 : ℕ) ≤ 2 ^ j := Nat.one_le_two_pow
      omega
    refine ⟨⟨?_, ?_⟩, hS m hm1 hSn⟩
    · have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
      omega
    · have h2 : 2 ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
      omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have hea : 2 ∣ a := by
      rcases Nat.even_or_odd a with he | ho
      · exact he.two_dvd
      · exact absurd ho ha.2.1
    have heb : 2 ∣ b := by
      rcases Nat.even_or_odd b with he | ho
      · exact he.two_dvd
      · exact absurd ho hb.2.1
    obtain ⟨x, rfl⟩ := hea
    obtain ⟨y, rfl⟩ := heb
    simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at hab
    omega

open Classical in
theorem main_ineq (S : ℕ → Prop) (hS : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) (K : ℕ) :
    ∑ j ∈ Finset.range K, (cS S j : ℚ) / (2 ^ j : ℚ) ≤
      2 * ∑ j ∈ Finset.range K, (cO S j : ℚ) / (2 ^ j : ℚ) := by
  -- a, b as rationals
  set a : ℕ → ℚ := fun j => (cS S j : ℚ) / (2 ^ j : ℚ) with ha
  set b : ℕ → ℚ := fun j => (cO S j : ℚ) / (2 ^ j : ℚ) with hb
  have anonneg : ∀ j, 0 ≤ a j := by intro j; rw [ha]; positivity
  have bnonneg : ∀ j, 0 ≤ b j := by intro j; rw [hb]; positivity
  have base0 : a 0 ≤ b 0 := le_of_eq (by simp only [ha, hb]; rw [base S])
  have hrec : ∀ j, a (j + 1) ≤ b (j + 1) + a j / 2 := by
    intro j
    simp only [ha, hb]
    have hc : (cS S (j + 1) : ℚ) ≤ (cO S (j + 1) : ℚ) + (cS S j : ℚ) := by
      exact_mod_cast recur S hS j
    rw [← sub_nonneg]
    have e : (cO S (j + 1) : ℚ) / 2 ^ (j + 1) + (cS S j : ℚ) / 2 ^ j / 2 -
          (cS S (j + 1) : ℚ) / 2 ^ (j + 1) =
        ((cO S (j + 1) : ℚ) + (cS S j : ℚ) - (cS S (j + 1) : ℚ)) / 2 ^ (j + 1) := by
      field_simp
      ring
    rw [e]
    apply div_nonneg _ (by positivity)
    linarith [hc]
  -- invariant P K : ∑_{range (K+1)} a ≤ 2 ∑_{range (K+1)} b - a K
  have P : ∀ K, ∑ j ∈ Finset.range (K + 1), a j ≤
      2 * ∑ j ∈ Finset.range (K + 1), b j - a K := by
    intro K
    induction K with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linarith [base0]
    | succ K ih =>
      rw [Finset.sum_range_succ (f := a), Finset.sum_range_succ (f := b)]
      have hr := hrec K
      linarith [ih, hr]
  cases K with
  | zero => simp
  | succ K =>
    have := P K
    have := anonneg K
    linarith

end OMA.CollatzR4H2R2H2R1H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2_H2_R1.H1 := by
  intro S K hS
  have h := OMA.CollatzR4H2R2H2R1H1.main_ineq S hS K
  simp only [OMA.CollatzR4H2R2H2R1H1.cS, OMA.CollatzR4H2R2H2R1H1.cO,
    OMA.CollatzR4H2R2H2R1H1.shell] at h
  convert h using 2
  all_goals exact Finset.sum_congr rfl fun j _ => by congr
