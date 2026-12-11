import OMAReductions.R_oeis_a208249_R1

-- Step oeis-a208249.R1.H1: hypothesis H1 of reduction oeis-a208249.R1
-- Credit: @edward

open OMA.S_oeis_a208249

private def chainOk (s : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (d ≤ s + 1) && chainOk (s + d) rest

private lemma chainOk_append (s : ℕ) (l1 : List ℕ) (d : ℕ) :
    chainOk s (l1 ++ [d]) = true ↔ chainOk s l1 = true ∧ d ≤ s + l1.sum + 1 := by
  induction l1 generalizing s with
  | nil => simp [chainOk]
  | cons a t ih =>
    simp only [List.cons_append, chainOk, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons]
    rw [ih (s + a)]
    simp only [and_assoc, Nat.add_assoc]

private lemma practical_of_ds (m : ℕ) (hm : 0 < m) (ds : List ℕ)
    (hdvd : ∀ d ∈ ds, d ∣ m) (hnd : ds.Nodup)
    (hchain : chainOk 0 ds = true) (hsum : m ≤ ds.sum) : IsPractical m := by
  have hsub : ∀ d ∈ ds, d ∈ m.divisors := fun d hd => Nat.mem_divisors.mpr ⟨hdvd d hd, hm.ne'⟩
  have hgen : ∀ l : List ℕ, chainOk 0 l = true → l.Nodup → (∀ d ∈ l, d ∈ m.divisors) →
      ∀ k ≤ l.sum, ∃ s ⊆ m.divisors, s ⊆ l.toFinset ∧ ∑ x ∈ s, x = k := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ _ _ k hk
      simp only [List.sum_nil, Nat.le_zero] at hk
      subst hk
      exact ⟨∅, Finset.empty_subset _, Finset.empty_subset _, by simp⟩
    | append_singleton l d ih =>
      intro hc hndl hsubl k hk
      rw [chainOk_append] at hc
      have hnd' : l.Nodup := hndl.of_append_left
      have hd_not : d ∉ l := fun h => (List.nodup_append.mp hndl).2.2 d h d (by simp) rfl
      have hsub' : ∀ x ∈ l, x ∈ m.divisors := fun x hx => hsubl x (by simp [hx])
      have hdm : d ∈ m.divisors := hsubl d (by simp)
      simp only [List.sum_append, List.sum_singleton] at hk
      by_cases hkle : k ≤ l.sum
      · obtain ⟨s, hs1, hs2, hs3⟩ := ih hc.1 hnd' hsub' k hkle
        refine ⟨s, hs1, hs2.trans ?_, hs3⟩
        intro x hx; simp [List.mem_toFinset.mp hx]
      · obtain ⟨s, hs1, hs2, hs3⟩ := ih hc.1 hnd' hsub' (k - d) (by omega)
        have hd_not_s : d ∉ s := fun h => hd_not (List.mem_toFinset.mp (hs2 h))
        refine ⟨insert d s, Finset.insert_subset_iff.mpr ⟨hdm, hs1⟩, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · simp
          · simp [List.mem_toFinset.mp (hs2 hx)]
        · rw [Finset.sum_insert hd_not_s, hs3]
          omega
  refine ⟨hm, fun k hk => ?_⟩
  obtain ⟨s, hs1, _, hs3⟩ := hgen ds hchain hnd hsub k (hk.trans hsum)
  exact ⟨s, hs1, hs3⟩

private lemma good_p (p : ℕ) (hp : p.Prime) (hp1 : IsPractical (p - 1)) (hp2 : IsPractical (p + 1))
    (n : ℕ) (hlo : n < p) (hhi : p < 2 * n) :
    ∃ p : ℕ, n < p ∧ p < 2 * n ∧ Nat.Prime p ∧ IsPractical (p - 1) ∧ IsPractical (p + 1) :=
  ⟨p, hlo, hhi, hp, hp1, hp2⟩

private lemma p17_ok : Nat.Prime 17 ∧ IsPractical (17 - 1) ∧ IsPractical (17 + 1) :=
  ⟨by norm_num, practical_of_ds (17 - 1) (by omega) [1, 2, 4, 8, 16] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (17 + 1) (by omega) [1, 2, 3, 6, 9, 18] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p31_ok : Nat.Prime 31 ∧ IsPractical (31 - 1) ∧ IsPractical (31 + 1) :=
  ⟨by norm_num, practical_of_ds (31 - 1) (by omega) [1, 2, 3, 5, 6, 10, 15, 30] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (31 + 1) (by omega) [1, 2, 4, 8, 16, 32] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p41_ok : Nat.Prime 41 ∧ IsPractical (41 - 1) ∧ IsPractical (41 + 1) :=
  ⟨by norm_num, practical_of_ds (41 - 1) (by omega) [1, 2, 4, 5, 8, 10, 20, 40] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (41 + 1) (by omega) [1, 2, 3, 6, 7, 14, 21, 42] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p79_ok : Nat.Prime 79 ∧ IsPractical (79 - 1) ∧ IsPractical (79 + 1) :=
  ⟨by norm_num, practical_of_ds (79 - 1) (by omega) [1, 2, 3, 6, 13, 26, 39, 78] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (79 + 1) (by omega) [1, 2, 4, 5, 8, 10, 16, 20, 40, 80] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p127_ok : Nat.Prime 127 ∧ IsPractical (127 - 1) ∧ IsPractical (127 + 1) :=
  ⟨by norm_num, practical_of_ds (127 - 1) (by omega) [1, 2, 3, 6, 7, 9, 14, 18, 21, 42, 63, 126] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (127 + 1) (by omega) [1, 2, 4, 8, 16, 32, 64, 128] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p199_ok : Nat.Prime 199 ∧ IsPractical (199 - 1) ∧ IsPractical (199 + 1) :=
  ⟨by norm_num, practical_of_ds (199 - 1) (by omega) [1, 2, 3, 6, 9, 11, 18, 22, 33, 66, 99, 198] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (199 + 1) (by omega) [1, 2, 4, 5, 8, 10, 20, 25, 40, 50, 100, 200] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p379_ok : Nat.Prime 379 ∧ IsPractical (379 - 1) ∧ IsPractical (379 + 1) :=
  ⟨by norm_num, practical_of_ds (379 - 1) (by omega) [1, 2, 3, 6, 7, 9, 14, 18, 21, 27, 42, 54, 63, 126, 189, 378] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (379 + 1) (by omega) [1, 2, 4, 5, 10, 19, 20, 38, 76, 95, 190, 380] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p727_ok : Nat.Prime 727 ∧ IsPractical (727 - 1) ∧ IsPractical (727 + 1) :=
  ⟨by norm_num, practical_of_ds (727 - 1) (by omega) [1, 2, 3, 6, 11, 22, 33, 66, 121, 242, 363, 726] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (727 + 1) (by omega) [1, 2, 4, 7, 8, 13, 14, 26, 28, 52, 56, 91, 104, 182, 364, 728] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p1409_ok : Nat.Prime 1409 ∧ IsPractical (1409 - 1) ∧ IsPractical (1409 + 1) :=
  ⟨by norm_num, practical_of_ds (1409 - 1) (by omega) [1, 2, 4, 8, 11, 16, 22, 32, 44, 64, 88, 128, 176, 352, 704, 1408] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (1409 + 1) (by omega) [1, 2, 3, 5, 6, 10, 15, 30, 47, 94, 141, 235, 282, 470, 705, 1410] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p2753_ok : Nat.Prime 2753 ∧ IsPractical (2753 - 1) ∧ IsPractical (2753 + 1) :=
  ⟨by norm_num, practical_of_ds (2753 - 1) (by omega) [1, 2, 4, 8, 16, 32, 43, 64, 86, 172, 344, 688, 1376, 2752] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (2753 + 1) (by omega) [1, 2, 3, 6, 9, 17, 18, 27, 34, 51, 54, 81, 102, 153, 162, 306, 459, 918, 1377, 2754] (by decide) (by decide) (by decide) (by decide)⟩
private lemma p3041_ok : Nat.Prime 3041 ∧ IsPractical (3041 - 1) ∧ IsPractical (3041 + 1) :=
  ⟨by norm_num, practical_of_ds (3041 - 1) (by omega) [1, 2, 4, 5, 8, 10, 16, 19, 20, 32, 38, 40, 76, 80, 95, 152, 160, 190, 304, 380, 608, 760, 1520, 3040] (by decide) (by decide) (by decide) (by decide),
    practical_of_ds (3041 + 1) (by omega) [1, 2, 3, 6, 9, 13, 18, 26, 39, 78, 117, 169, 234, 338, 507, 1014, 1521, 3042] (by decide) (by decide) (by decide) (by decide)⟩

theorem OMA.solution : OMA.R_oeis_a208249_R1.H1 := by
  intro n hn1 hn2
  by_cases h0 : n ≤ 16
  · exact good_p 17 p17_ok.1 p17_ok.2.1 p17_ok.2.2 n (by omega) (by omega)
  by_cases h1 : n ≤ 30
  · exact good_p 31 p31_ok.1 p31_ok.2.1 p31_ok.2.2 n (by omega) (by omega)
  by_cases h2 : n ≤ 40
  · exact good_p 41 p41_ok.1 p41_ok.2.1 p41_ok.2.2 n (by omega) (by omega)
  by_cases h3 : n ≤ 78
  · exact good_p 79 p79_ok.1 p79_ok.2.1 p79_ok.2.2 n (by omega) (by omega)
  by_cases h4 : n ≤ 126
  · exact good_p 127 p127_ok.1 p127_ok.2.1 p127_ok.2.2 n (by omega) (by omega)
  by_cases h5 : n ≤ 198
  · exact good_p 199 p199_ok.1 p199_ok.2.1 p199_ok.2.2 n (by omega) (by omega)
  by_cases h6 : n ≤ 378
  · exact good_p 379 p379_ok.1 p379_ok.2.1 p379_ok.2.2 n (by omega) (by omega)
  by_cases h7 : n ≤ 726
  · exact good_p 727 p727_ok.1 p727_ok.2.1 p727_ok.2.2 n (by omega) (by omega)
  by_cases h8 : n ≤ 1408
  · exact good_p 1409 p1409_ok.1 p1409_ok.2.1 p1409_ok.2.2 n (by omega) (by omega)
  by_cases h9 : n ≤ 2752
  · exact good_p 2753 p2753_ok.1 p2753_ok.2.1 p2753_ok.2.2 n (by omega) (by omega)
  · exact good_p 3041 p3041_ok.1 p3041_ok.2.1 p3041_ok.2.2 n (by omega) (by omega)
