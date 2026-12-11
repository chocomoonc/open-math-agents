import OMAReductions.R_oeis_a402173_R1

-- Step oeis-a402173.R1.H1: hypothesis H1 of reduction oeis-a402173.R1
-- Credit: @pankajarm (maha1).

open Filter Finset
open OMA.S_oeis_a402173

private lemma forbiddenCount_two : forbiddenCount 2 = 1 := by decide

private lemma forbiddenCount_three : forbiddenCount 3 = 2 := by decide

private lemma forbiddenCount_odd_ge_five {q : ℕ} (hq5 : 5 ≤ q) (hodd : q % 2 = 1) :
    forbiddenCount q = 4 := by
  unfold forbiddenCount
  let h := q / 2
  have hq : q = 2 * h + 1 := by omega
  have hS : ((Finset.range q).filter fun r =>
      r % q = 0 ∨ (r + 2) % q = 0 ∨ (2 * r + 1) % q = 0 ∨ (2 * r + 3) % q = 0) =
      ({0, h - 1, h, q - 2} : Finset ℕ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hc⟩
      rcases hc with h1 | h2 | h3 | h4
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
        have hc0 : c = 0 := by nlinarith
        subst hc0; simp at hc; omega
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h2
        have hc1 : c = 1 := by nlinarith
        subst hc1; simp at hc; omega
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
        have hc1 : c = 1 := by nlinarith
        subst hc1; simp at hc; omega
      · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h4
        have hclt : c < 3 := by nlinarith
        have hcpos : 0 < c := by nlinarith
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · simp at hc; omega
        · omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by omega, Or.inl (Nat.zero_mod q)⟩
      · refine ⟨by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        rw [show 2 * (h - 1) + 3 = q by omega, Nat.mod_self]
      · refine ⟨by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        rw [show 2 * h + 1 = q by omega, Nat.mod_self]
      · refine ⟨by omega, Or.inr (Or.inl ?_)⟩
        rw [show q - 2 + 2 = q by omega, Nat.mod_self]
  rw [hS]
  rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]

private noncomputable def localFactor (q : ℕ) : ℝ :=
  (1 - (forbiddenCount q : ℝ) / q) / (1 - 1 / (q : ℝ)) ^ 4

private lemma localFactor_pos_of_prime {q : ℕ} (hq : q.Prime) : 0 < localFactor q := by
  unfold localFactor
  have hq2 : 2 ≤ q := hq.two_le
  by_cases h2 : q = 2
  · subst h2; rw [forbiddenCount_two]; norm_num
  by_cases h3 : q = 3
  · subst h3; rw [forbiddenCount_three]; norm_num
  have hq5 : 5 ≤ q := by
    have h4 : q ≠ 4 := by intro h4; rw [h4] at hq; exact (by decide : ¬ Nat.Prime 4) hq
    omega
  have hodd : q % 2 = 1 := by
    have hd : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    omega
  rw [forbiddenCount_odd_ge_five hq5 hodd]
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have h1 : (0 : ℝ) < 1 - (4 : ℝ) / (q : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have h2' : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  exact div_pos h1 (pow_pos h2' 4)

private lemma localFactor_le_one_of_prime_ge_five {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    localFactor q ≤ 1 := by
  unfold localFactor
  have hodd : q % 2 = 1 := by
    have h2 : q ≠ 2 := by omega
    have hd : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    omega
  rw [forbiddenCount_odd_ge_five hq5 hodd]
  have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hqpos : (0 : ℝ) < q := by linarith
  have hden : (0 : ℝ) < (1 - 1 / (q : ℝ)) ^ 4 := by
    apply pow_pos
    rw [sub_pos, div_lt_one hqpos]
    linarith
  rw [div_le_one hden]
  have h1 : (1 - 1 / (q : ℝ)) ^ 4 - (1 - (4 : ℝ) / (q : ℝ)) =
      (6 * (q : ℝ) ^ 2 - 4 * (q : ℝ) + 1) / (q : ℝ) ^ 4 := by
    field_simp
    ring
  have hnum : (0 : ℝ) ≤ 6 * (q : ℝ) ^ 2 - 4 * (q : ℝ) + 1 := by nlinarith
  have hdiff : (0 : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ 4 - (1 - (4 : ℝ) / (q : ℝ)) := by
    rw [h1]
    exact div_nonneg hnum (by positivity)
  linarith

private lemma one_sub_localFactor_le {q : ℕ} (hq : q.Prime) (hq23 : 23 ≤ q) :
    1 - localFactor q ≤ 10 / ((q : ℝ) * ((q : ℝ) - 1)) := by
  unfold localFactor
  have hq5 : 5 ≤ q := by omega
  have hodd : q % 2 = 1 := by
    have h2 : q ≠ 2 := by omega
    have hd : ¬ 2 ∣ q := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm
    omega
  rw [forbiddenCount_odd_ge_five hq5 hodd]
  push_cast
  have hqR : (23 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq23
  have hqpos : (0 : ℝ) < q := by linarith
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hrew : 1 - (1 - (4 : ℝ) / (q : ℝ)) / (1 - 1 / (q : ℝ)) ^ 4 =
      (6 * (q : ℝ) ^ 2 - 4 * (q : ℝ) + 1) / ((q : ℝ) - 1) ^ 4 := by
    field_simp
    ring
  rw [hrew, div_le_div_iff₀ (pow_pos hqm1 4) (mul_pos hqpos hqm1)]
  nlinarith [sq_nonneg ((q : ℝ) - 23), sq_nonneg (q : ℝ)]

private lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hi0 : 0 ≤ a i := h0 i (Finset.mem_insert_self i s)
    have hi1 : a i ≤ 1 := h1 i (Finset.mem_insert_self i s)
    have hs0 : ∀ j ∈ s, 0 ≤ a j := fun j hj => h0 j (Finset.mem_insert_of_mem hj)
    have hs1 : ∀ j ∈ s, a j ≤ 1 := fun j hj => h1 j (Finset.mem_insert_of_mem hj)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg hs0
    have hih := ih hs0 hs1
    have hmul : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith [mul_nonneg hi0 hsum_nn]

private lemma telescope_bound (N : ℕ) :
    ∑ m ∈ Finset.Icc 23 N, (10 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 10 / 22 := by
  have htel : ∀ k : ℕ, ∑ m ∈ Finset.Icc 23 (22 + k),
      (10 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 10 / 22 - 10 / (22 + k : ℝ) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hsplit : Finset.Icc 23 (22 + (k + 1)) = insert (22 + (k + 1)) (Finset.Icc 23 (22 + k)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp), ih]
      have h3 : ((22 + (k + 1) : ℕ) : ℝ) - 1 = 22 + (k : ℝ) := by push_cast; ring
      have h4 : ((22 + (k + 1) : ℕ) : ℝ) = 22 + (k : ℝ) + 1 := by push_cast; ring
      rw [h3, h4]
      have h1 : (22 : ℝ) + (k : ℝ) ≠ 0 := by positivity
      have h2 : (22 : ℝ) + (k : ℝ) + 1 ≠ 0 := by positivity
      have h5 : (22 : ℝ) + ((k + 1 : ℕ) : ℝ) = 22 + (k : ℝ) + 1 := by push_cast; ring
      rw [h5]
      field_simp
      ring
  by_cases hN : N < 23
  · have hempty : Finset.Icc 23 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = 22 + k := ⟨N - 22, by omega⟩
    rw [htel k]
    have hpos : (0 : ℝ) ≤ 10 / (22 + k : ℝ) := by positivity
    linarith

private lemma partialConstant_eq_prod (N : ℕ) :
    partialConstant N = ∏ q ∈ (Finset.range (N + 1)).filter Nat.Prime, localFactor q := rfl

private lemma partialConstant_pos (N : ℕ) : 0 < partialConstant N := by
  rw [partialConstant_eq_prod]
  exact Finset.prod_pos fun q hq => localFactor_pos_of_prime (Finset.mem_filter.mp hq).2

private lemma partialConstant_step_le {N : ℕ} (hN : 4 ≤ N) :
    partialConstant (N + 1) ≤ partialConstant N := by
  rw [partialConstant_eq_prod, partialConstant_eq_prod]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.prod_insert (by simp)]
    have hpos : 0 < ∏ q ∈ (Finset.range (N + 1)).filter Nat.Prime, localFactor q :=
      partialConstant_pos N
    have hle : localFactor (N + 1) ≤ 1 := localFactor_le_one_of_prime_ge_five hp (by omega)
    nlinarith
  · exact le_rfl

private lemma partialConstant_ge_tail (N : ℕ) (hN : 22 ≤ N) :
    partialConstant 22 * (6 / 11 : ℝ) ≤ partialConstant N := by
  let S := (Finset.range (N + 1)).filter Nat.Prime
  let S1 := (Finset.range 23).filter Nat.Prime
  let S2 := S.filter (fun q => 23 ≤ q)
  have hS_eq : S = S1 ∪ S2 := by
    ext q
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases hp : q.Prime
    · simp [hp]; omega
    · simp [hp]
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_range] at hq1 hq2
    omega
  have hsplit : partialConstant N = partialConstant 22 * ∏ q ∈ S2, localFactor q := by
    rw [partialConstant_eq_prod, partialConstant_eq_prod]
    change ∏ q ∈ S, localFactor q = (∏ q ∈ S1, localFactor q) * ∏ q ∈ S2, localFactor q
    rw [hS_eq, Finset.prod_union hdisj]
  rw [hsplit]
  have htail : (6 / 11 : ℝ) ≤ ∏ q ∈ S2, localFactor q := by
    have heq : ∏ q ∈ S2, localFactor q = ∏ q ∈ S2, (1 - (1 - localFactor q)) :=
      Finset.prod_congr rfl fun q _ => by ring
    rw [heq]
    have h0 : ∀ q ∈ S2, 0 ≤ 1 - localFactor q := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp := (Finset.mem_filter.mp hq'.1).2
      linarith [localFactor_le_one_of_prime_ge_five hqp (by omega)]
    have h1 : ∀ q ∈ S2, 1 - localFactor q ≤ 1 := by
      intro q hq
      have hq' := Finset.mem_filter.mp hq
      have hqp := (Finset.mem_filter.mp hq'.1).2
      linarith [localFactor_pos_of_prime hqp]
    have hw := one_sub_sum_le_prod S2 (fun q => 1 - localFactor q) h0 h1
    have hsum1 : ∑ q ∈ S2, (1 - localFactor q) ≤
        ∑ q ∈ S2, (10 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hq' := Finset.mem_filter.mp hq
      have hqp := (Finset.mem_filter.mp hq'.1).2
      exact one_sub_localFactor_le hqp hq'.2
    have hsub : S2 ⊆ Finset.Icc 23 N := by
      intro q hq
      simp only [S2, S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hq ⊢
      omega
    have hsum2 : ∑ q ∈ S2, (10 : ℝ) / ((q : ℝ) * ((q : ℝ) - 1)) ≤
        ∑ m ∈ Finset.Icc 23 N, (10 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => ?_
      have hm23 : (23 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have h1' : (0 : ℝ) < (m : ℝ) := by linarith
      have h2' : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      exact div_nonneg (by norm_num) (mul_pos h1' h2').le
    have htel := telescope_bound N
    linarith
  exact mul_le_mul_of_nonneg_left htail (partialConstant_pos 22).le

theorem OMA.solution : OMA.R_oeis_a402173_R1.H1 := by
  let f : ℕ → ℝ := fun k => partialConstant (k + 22)
  have hanti : Antitone f := antitone_nat_of_succ_le fun k => by
    dsimp [f]
    rw [show k + 1 + 22 = (k + 22) + 1 by omega]
    exact partialConstant_step_le (by omega)
  let c : ℝ := partialConstant 22 * (6 / 11 : ℝ)
  have hc_pos : 0 < c := mul_pos (partialConstant_pos 22) (by norm_num)
  have hlb : ∀ k : ℕ, c ≤ f k := fun k => partialConstant_ge_tail (k + 22) (by omega)
  have hbdd : BddBelow (Set.range f) := ⟨c, by rintro _ ⟨k, rfl⟩; exact hlb k⟩
  have htend : Tendsto f atTop (nhds (⨅ k, f k)) := tendsto_atTop_ciInf hanti hbdd
  refine ⟨⨅ k, f k, lt_of_lt_of_le hc_pos (le_ciInf hlb), ?_⟩
  exact (tendsto_add_atTop_iff_nat 22).mp htend
