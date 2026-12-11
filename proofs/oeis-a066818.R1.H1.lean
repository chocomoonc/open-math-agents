import OMAReductions.R_oeis_a066818_R1

/-! A finite certificate for the first 2000 positive inputs of A066818.
Released under the Apache-2.0 license.
The enumeration and all numerical certificates are checked by the Lean kernel. -/

namespace A066818Finite

open OMA.S_oeis_a066818

private def fastPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all
    (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem fastPrime_iff (n : ℕ) : fastPrime n = true ↔ n.Prime := by
  simp only [fastPrime, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hn, h⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, ?_⟩
    intro d hd hds hdvd
    rcases h d (by omega) with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    by_cases hsmall : d < 2
    · exact Or.inl hsmall
    · right
      intro hmod
      exact (Nat.prime_def_le_sqrt.mp hp).2 d (by omega) (by omega)
        (Nat.dvd_of_mod_eq_zero hmod)

private def primeDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private def primeDivisors_cover : ∀ j : Fin 191,
    fastPrime j.val = true → j.val ∈ primeDivisors := by
  decide +kernel

private theorem primeDivisors_ge_two :
    primeDivisors.all (fun d => decide (2 ≤ d)) = true := by
  decide

private def fixedPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && primeDivisors.all (fun d => decide (n < d * d ∨ n % d ≠ 0))

private theorem fixedPrime_iff (n : ℕ) (hn : n < 36481) :
    fixedPrime n = true ↔ n.Prime := by
  simp only [fixedPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hnp
    have hpos : 0 < n := by omega
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hs : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self hpos hnp
    have hlt : n.minFac < 191 := by
      by_contra hnot
      have hge : 191 ≤ n.minFac := by omega
      have hh := Nat.mul_le_mul hge hge
      omega
    have hmem : n.minFac ∈ primeDivisors :=
      primeDivisors_cover ⟨n.minFac, hlt⟩ ((fastPrime_iff _).mpr hp)
    rcases h n.minFac hmem with hsq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro d hd
    have hd2 : 2 ≤ d :=
      of_decide_eq_true ((List.all_eq_true.mp primeDivisors_ge_two) d hd)
    by_cases hs : n < d * d
    · exact Or.inl hs
    · right
      intro hmod
      have hdle : d ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      exact (Nat.prime_def_le_sqrt.mp hp).2 d hd2 hdle (Nat.dvd_of_mod_eq_zero hmod)

private def fastSG (n : ℕ) : Bool := fastPrime n && fastPrime (2 * n + 1)

private theorem fastSG_iff (n : ℕ) :
    fastSG n = true ↔ n.Prime ∧ (2 * n + 1).Prime := by
  simp only [fastSG, Bool.and_eq_true, fastPrime_iff]

private def sgTable : List ℕ :=
  [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491, 509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, 953, 1013, 1019, 1031, 1049, 1103, 1223, 1229, 1289, 1409, 1439, 1451, 1481, 1499, 1511]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def list_verified :
    (List.range 1512).filter fastSG = sgTable := by
  decide +kernel

private theorem filter_verified :
    (Finset.range 1512).filter (fun p => fastSG p = true) = sgTable.toFinset := by
  have hrange : (List.range 1512).toFinset = Finset.range 1512 := by
    ext p
    simp
  have h := congrArg List.toFinset list_verified
  simpa only [List.toFinset_filter, hrange] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def table_info : ∀ j : Fin 51,
    sgTable[j.val]! < 1512 ∧ sgTable[j.val]! ∈ sgTable.toFinset ∧
    (sgTable.toFinset.filter (fun p => p < sgTable[j.val]!)).card = j.val := by
  decide +kernel

private theorem table_prime (j : Fin 51) :
    (sgTable[j.val]!).Prime ∧ (2 * sgTable[j.val]! + 1).Prime := by
  have hm := (table_info j).2.1
  rw [← filter_verified] at hm
  exact (fastSG_iff _).mp (Finset.mem_filter.mp hm).2

private theorem table_count (j : Fin 51) :
    Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) sgTable[j.val]! = j.val := by
  rw [Nat.count_eq_card_filter_range]
  have hfilter :
      (Finset.range sgTable[j.val]!).filter (fun p => p.Prime ∧ (2 * p + 1).Prime) =
      sgTable.toFinset.filter (fun p => p < sgTable[j.val]!) := by
    rw [← filter_verified]
    ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hpx, hp⟩
      exact ⟨⟨lt_trans hpx (table_info j).1, (fastSG_iff p).mpr hp⟩, hpx⟩
    · rintro ⟨⟨_, hp⟩, hpx⟩
      exact ⟨hpx, (fastSG_iff p).mp hp⟩
  rw [hfilter]
  exact (table_info j).2.2

private theorem sg_eq_table (j : Fin 51) :
    Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime) j.val = sgTable[j.val]! := by
  calc
    Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime) j.val =
        Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime)
          (Nat.count (fun p => p.Prime ∧ (2 * p + 1).Prime) sgTable[j.val]!) :=
      congrArg (Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime)) (table_count j).symm
    _ = sgTable[j.val]! := Nat.nth_count (table_prime j)


private def sumTable : List ℕ :=
  [0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def sumTable_verified : ∀ k : Fin 52,
    (∑ i ∈ Finset.range k.val, sgTable[i]!) = sumTable[k.val]! := by
  decide +kernel

private theorem sum_eq_table (k : ℕ) (hk : k < 52) :
    (∑ i ∈ Finset.range k, sg i) = sumTable[k]! := by
  calc
    (∑ i ∈ Finset.range k, sg i) = ∑ i ∈ Finset.range k, sgTable[i]! := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < 51 := by
        have := Finset.mem_range.mp hi
        omega
      exact sg_eq_table ⟨i, hi'⟩
    _ = sumTable[k]! := sumTable_verified ⟨k, hk⟩

private def Block (offset : ℕ) : Prop :=
  ∀ j : Fin 64, ∃ k : Fin 52,
    0 < k.val ∧ (offset + j.val + sumTable[k.val]!).Prime

private theorem certified_block (offset : ℕ) (ks : List ℕ)
    (h : ∀ j : Fin 64, ks[j.val]! < 52 ∧ 0 < ks[j.val]! ∧
      offset + j.val + sumTable[ks[j.val]!]! < 36481 ∧
      fixedPrime (offset + j.val + sumTable[ks[j.val]!]!) = true) : Block offset := by
  intro j
  exact ⟨⟨ks[j.val]!, (h j).1⟩, (h j).2.1,
    (fixedPrime_iff _ (h j).2.2.1).mp (h j).2.2.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block0 : Block 1 := by
  exact certified_block 1
    [1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block1 : Block 65 := by
  exact certified_block 65
    [1, 2, 7, 2, 1, 10, 1, 8, 3, 2, 15, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 4, 1, 2, 7, 4, 1, 16, 5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block2 : Block 129 := by
  exact certified_block 129
    [1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2, 21, 2, 1, 10, 1, 6, 9, 2, 3, 6, 1, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2, 1, 4, 1, 8, 3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block3 : Block 193 := by
  exact certified_block 193
    [7, 2, 1, 6, 1, 6, 7, 8, 3, 4, 7, 6, 43, 2, 5, 4, 1, 6, 9, 4, 3, 12, 13, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6, 3, 4, 33, 6, 7, 2, 3, 4, 1, 4, 19, 2, 3, 8, 1, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block4 : Block 257 := by
  exact certified_block 257
    [11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2, 3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2, 43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block5 : Block 321 := by
  exact certified_block 321
    [3, 10, 5, 6, 7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6, 3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16, 1, 4, 5, 2, 15, 8, 1, 4, 11, 6, 13, 2, 3, 12, 1, 6, 9, 2, 3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block6 : Block 385 := by
  exact certified_block 385
    [7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2, 9, 4, 1, 4, 11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8, 3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block7 : Block 449 := by
  exact certified_block 449
    [7, 6, 3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8, 1, 4, 11, 6, 3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8, 3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6, 1, 2, 3, 4, 1, 4, 5, 2, 7, 8, 1, 12, 37, 8, 3, 14]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block8 : Block 513 := by
  exact certified_block 513
    [3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6, 7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6, 13, 2, 5, 6, 1, 6, 3, 4, 5, 4, 13, 2, 3, 14, 1, 4, 5, 2, 3, 8, 1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block9 : Block 577 := by
  exact certified_block 577
    [3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4, 43, 2, 7, 2, 1, 4, 1, 6, 19, 2, 3, 6, 1, 8, 3, 2, 3, 4, 1, 2, 7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14, 7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block10 : Block 641 := by
  exact certified_block 641
    [1, 2, 3, 8, 1, 6, 5, 2, 3, 22, 1, 4, 13, 2, 7, 2, 1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2, 3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6, 15, 2, 9, 4, 1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6, 11, 14, 9, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block11 : Block 705 := by
  exact certified_block 705
    [15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8, 9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4, 1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6, 3, 2, 5, 6, 1, 2, 19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block12 : Block 769 := by
  exact certified_block 769
    [7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6, 1, 6, 3, 4, 9, 4, 17, 2, 7, 16, 1, 24, 7, 12, 3, 4, 3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18, 3, 8, 11, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block13 : Block 833 := by
  exact certified_block 833
    [5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2, 3, 12, 1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6, 13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block14 : Block 897 := by
  exact certified_block 897
    [3, 4, 7, 12, 3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14, 9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12, 11, 8, 3, 2, 5, 16, 1, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 4, 5, 2, 7, 4, 1, 10, 5, 14, 7, 4, 3, 6, 17, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block15 : Block 961 := by
  exact certified_block 961
    [3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2, 3, 16, 1, 4, 5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2, 17, 18, 1, 6, 13, 4, 3, 4, 11, 18, 3, 2, 5, 24, 1, 2, 3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block16 : Block 1025 := by
  exact certified_block 1025
    [5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 6, 3, 14, 3, 12, 13, 2, 7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4, 5, 12, 13, 4, 3, 6, 5, 6, 3, 2, 3, 10, 1, 2, 3, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block17 : Block 1089 := by
  exact certified_block 1089
    [1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10, 1, 4, 7, 2, 13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8, 7, 2, 3, 6, 1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8, 5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4, 1, 8]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block18 : Block 1153 := by
  exact certified_block 1153
    [3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28, 1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10, 1, 6, 5, 2, 7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8, 9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block19 : Block 1217 := by
  exact certified_block 1217
    [11, 2, 3, 10, 1, 22, 13, 2, 15, 2, 1, 4, 1, 6, 9, 2, 5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6, 3, 16, 15, 28, 5, 2, 13, 4, 1, 4, 5, 8, 9, 4, 5, 12, 35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block20 : Block 1281 := by
  exact certified_block 1281
    [1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16, 7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10, 5, 10, 11, 8, 7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block21 : Block 1345 := by
  exact certified_block 1345
    [7, 4, 9, 12, 11, 6, 3, 4, 33, 6, 5, 2, 3, 10, 1, 4, 19, 2, 3, 8, 1, 6, 7, 2, 7, 10, 1, 16, 7, 6, 7, 2, 9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8, 31, 2, 5, 12, 1, 6, 3, 8, 17, 4, 5, 2, 13, 4, 1, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block22 : Block 1409 := by
  exact certified_block 1409
    [5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8, 3, 2, 3, 10, 1, 2, 9, 2, 1, 4, 1, 8, 7, 2, 5, 12, 1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block23 : Block 1473 := by
  exact certified_block 1473
    [3, 16, 23, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8, 3, 4, 9, 12, 5, 2, 7, 10, 1, 4, 13, 14, 3, 28, 5, 12, 13, 2, 27, 16, 1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block24 : Block 1537 := by
  exact certified_block 1537
    [9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2, 3, 4, 1, 30, 5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10, 1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6, 7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block25 : Block 1601 := by
  exact certified_block 1601
    [11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2, 1, 18, 1, 6, 9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2, 7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4, 5, 6, 9, 2, 3, 10, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block26 : Block 1665 := by
  exact certified_block 1665
    [1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6, 9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 15, 2, 1, 40, 1, 12, 3, 4, 9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4, 3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block27 : Block 1729 := by
  exact certified_block 1729
    [9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10, 1, 8, 7, 2, 3, 6, 1, 14, 7, 2, 11, 4, 1, 6, 7, 10, 9, 4, 7, 8, 7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14, 3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block28 : Block 1793 := by
  exact certified_block 1793
    [7, 6, 13, 2, 39, 6, 1, 6, 3, 4, 5, 6, 23, 2, 25, 16, 1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18, 45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8, 3, 20, 9, 4, 11, 2, 15, 8, 1, 4, 23, 18, 9, 4, 3, 4, 13, 12, 21, 2]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block29 : Block 1857 := by
  exact certified_block 1857
    [3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46, 5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 6, 5, 2, 21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block30 : Block 1921 := by
  exact certified_block 1921
    [3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24, 11, 6, 3, 16, 3, 10, 5, 2, 49, 2, 1, 10, 1, 20, 13, 4, 5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2, 3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6, 19, 2, 3, 16]
    (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private def block31 : Block 1985 := by
  exact certified_block 1985
    [1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10, 1, 10, 19, 14, 21, 2, 3, 4, 1, 6, 13, 2, 27, 6, 1, 6, 3, 4, 3, 28, 11, 2, 7, 2, 1, 6, 1, 14, 3, 16, 9, 4, 13, 2, 13, 8, 1, 6, 5, 6, 13, 4, 3, 10, 5, 8, 7, 2]
    (by decide +kernel)

private theorem bounded_certificate (n : ℕ) (hlo : 0 < n) (hhi : n ≤ 2000) :
    ∃ k : Fin 52, 0 < k.val ∧ (n + sumTable[k.val]!).Prime := by
  let q := (n - 1) / 64
  let j : Fin 64 := ⟨(n - 1) % 64, Nat.mod_lt _ (by decide)⟩
  have hq : q < 32 := by dsimp [q]; omega
  have hn : n = 1 + 64 * q + j.val := by dsimp [q, j]; omega
  revert hn
  interval_cases q
  · intro hn
    exact hn.symm ▸ block0 j
  · intro hn
    exact hn.symm ▸ block1 j
  · intro hn
    exact hn.symm ▸ block2 j
  · intro hn
    exact hn.symm ▸ block3 j
  · intro hn
    exact hn.symm ▸ block4 j
  · intro hn
    exact hn.symm ▸ block5 j
  · intro hn
    exact hn.symm ▸ block6 j
  · intro hn
    exact hn.symm ▸ block7 j
  · intro hn
    exact hn.symm ▸ block8 j
  · intro hn
    exact hn.symm ▸ block9 j
  · intro hn
    exact hn.symm ▸ block10 j
  · intro hn
    exact hn.symm ▸ block11 j
  · intro hn
    exact hn.symm ▸ block12 j
  · intro hn
    exact hn.symm ▸ block13 j
  · intro hn
    exact hn.symm ▸ block14 j
  · intro hn
    exact hn.symm ▸ block15 j
  · intro hn
    exact hn.symm ▸ block16 j
  · intro hn
    exact hn.symm ▸ block17 j
  · intro hn
    exact hn.symm ▸ block18 j
  · intro hn
    exact hn.symm ▸ block19 j
  · intro hn
    exact hn.symm ▸ block20 j
  · intro hn
    exact hn.symm ▸ block21 j
  · intro hn
    exact hn.symm ▸ block22 j
  · intro hn
    exact hn.symm ▸ block23 j
  · intro hn
    exact hn.symm ▸ block24 j
  · intro hn
    exact hn.symm ▸ block25 j
  · intro hn
    exact hn.symm ▸ block26 j
  · intro hn
    exact hn.symm ▸ block27 j
  · intro hn
    exact hn.symm ▸ block28 j
  · intro hn
    exact hn.symm ▸ block29 j
  · intro hn
    exact hn.symm ▸ block30 j
  · intro hn
    exact hn.symm ▸ block31 j

end A066818Finite

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := by
  intro n hn hmax
  obtain ⟨k, hk, hp⟩ := A066818Finite.bounded_certificate n hn hmax
  refine ⟨k.val, hk, ?_⟩
  rw [A066818Finite.sum_eq_table k.val k.isLt]
  exact hp
