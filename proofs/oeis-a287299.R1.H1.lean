import OMAReductions.R_oeis_a287299_R1

/-!
Finite certificates for the positivity of A287299.
The certificate search uses fourteen proper prime powers
and elementary divisibility tests.
-/

open OMA.S_oeis_a287299

private def a287299Shifts : List ℕ :=
  [4, 25, 27, 49, 343, 9, 32, 121, 169, 8, 16, 81, 125, 289]

private def a287299Small : List ℕ :=
  (List.range 30).map (fun i => i + 2)

private theorem a287299SmallBounds {d : ℕ}
    (hd : d ∈ a287299Small) :
    2 ≤ d ∧ d < 32 := by
  unfold a287299Small at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
  have hi' := List.mem_range.mp hi
  omega

private theorem a287299SmallMem {d : ℕ}
    (hl : 2 ≤ d) (hu : d < 32) :
    d ∈ a287299Small := by
  unfold a287299Small
  apply List.mem_map.mpr
  refine ⟨d - 2, List.mem_range.mpr ?_, ?_⟩
  · omega
  · omega

private theorem a287299PowerCert
    (p k u : ℕ)
    (hp : Nat.Prime p)
    (hk : 0 < k)
    (he : p ^ k = u)
    (hd : p ∣ u)
    (hlt : p < u) :
    IsProperPrimePow u := by
  unfold IsProperPrimePow
  constructor
  · exact (isPrimePow_nat_iff u).mpr
      ⟨p, k, hp, hk, he⟩
  · intro hu
    have hh := (Nat.dvd_prime hu).mp hd
    have hp2 := hp.two_le
    omega

private theorem a287299ShiftProper {u : ℕ}
    (hu : u ∈ a287299Shifts) :
    IsProperPrimePow u := by
  simp [a287299Shifts] at hu
  rcases hu with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a287299PowerCert 2 2 4
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 5 2 25
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 3 3 27
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 7 2 49
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 7 3 343
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 3 2 9
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 2 5 32
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 11 2 121
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 13 2 169
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 2 3 8
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 2 4 16
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 3 4 81
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 5 3 125
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact a287299PowerCert 17 2 289
      (by norm_num) (by decide) (by decide)
      (by decide) (by decide)

private def a287299Test (n u : ℕ) : Bool :=
  decide (u < n) &&
    ((a287299Small.any
        (fun d =>
          decide (d < n - u ∧ (n - u) % d = 0))) &&
     (a287299Small.all
        (fun d =>
          decide ((n - u) % (d * d) ≠ 0))))

private theorem a287299TestSound {n u : ℕ}
    (hn : n ≤ 1008)
    (h : a287299Test n u = true) :
    u < n ∧ IsNonprimeSquarefree (n - u) := by
  unfold a287299Test at h
  obtain ⟨hU, hBoth⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hD, hS⟩ := Bool.and_eq_true_iff.mp hBoth
  have hu : u < n := of_decide_eq_true hU
  obtain ⟨d, hd, hdc⟩ := List.any_eq_true.mp hD
  have hdp : d < n - u ∧ (n - u) % d = 0 :=
    of_decide_eq_true hdc
  have hdBounds := a287299SmallBounds hd
  have hvpos : 0 < n - u := by omega
  refine ⟨hu, ?_⟩
  unfold IsNonprimeSquarefree
  refine ⟨hvpos, ?_, ?_⟩
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hdiv
    have hp2 : 2 ≤ p := hp.two_le
    have hle : p * p ≤ n - u :=
      Nat.le_of_dvd hvpos hdiv
    have hp32 : p < 32 := by
      by_contra hh
      have hh' : 32 ≤ p := by omega
      have hm : 32 * 32 ≤ p * p :=
        Nat.mul_le_mul hh' hh'
      omega
    have hmem : p ∈ a287299Small :=
      a287299SmallMem hp2 hp32
    have hmod : (n - u) % (p * p) ≠ 0 :=
      of_decide_eq_true
        ((List.all_eq_true.mp hS) p hmem)
    exact hmod (Nat.mod_eq_zero_of_dvd hdiv)
  · intro hprime
    have hdvd : d ∣ n - u :=
      Nat.dvd_of_mod_eq_zero hdp.2
    have hh := (Nat.dvd_prime hprime).mp hdvd
    omega

private def a287299Block (b : ℕ) : Bool :=
  (List.range 20).all
    (fun i =>
      a287299Shifts.any
        (a287299Test (109 + 20 * b + i)))

set_option maxHeartbeats 2000000 in
private theorem a287299Blocks0 (b : ℕ)
    (hb : b < 9) :
    a287299Block b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a287299Blocks1 (b : ℕ)
    (hl : 9 ≤ b) (hu : b < 18) :
    a287299Block b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a287299Blocks2 (b : ℕ)
    (hl : 18 ≤ b) (hu : b < 27) :
    a287299Block b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a287299Blocks3 (b : ℕ)
    (hl : 27 ≤ b) (hu : b < 36) :
    a287299Block b = true := by
  interval_cases b <;> decide +kernel

set_option maxHeartbeats 2000000 in
private theorem a287299Blocks4 (b : ℕ)
    (hl : 36 ≤ b) (hu : b < 45) :
    a287299Block b = true := by
  interval_cases b <;> decide +kernel

private theorem a287299BlocksAll (b : ℕ)
    (hb : b < 45) :
    a287299Block b = true := by
  by_cases h0 : b < 9
  · exact a287299Blocks0 b h0
  by_cases h1 : b < 18
  · exact a287299Blocks1 b (by omega) h1
  by_cases h2 : b < 27
  · exact a287299Blocks2 b (by omega) h2
  by_cases h3 : b < 36
  · exact a287299Blocks3 b (by omega) h3
  exact a287299Blocks4 b (by omega) hb

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := by
  intro n hnLower hnUpper
  let b : ℕ := (n - 109) / 20
  let i : ℕ := (n - 109) % 20
  have hb : b < 45 := by
    dsimp [b]
    omega
  have hi : i < 20 := by
    dsimp [i]
    omega
  have hBlock := a287299BlocksAll b hb
  change
    (List.range 20).all
      (fun j =>
        a287299Shifts.any
          (a287299Test (109 + 20 * b + j))) = true
    at hBlock
  have hSearch :
      a287299Shifts.any
        (a287299Test (109 + 20 * b + i)) = true :=
    (List.all_eq_true.mp hBlock) i
      (List.mem_range.mpr hi)
  have he : 109 + 20 * b + i = n := by
    dsimp [b, i]
    omega
  rw [he] at hSearch
  obtain ⟨u, hu, ht⟩ := List.any_eq_true.mp hSearch
  obtain ⟨hun, hv⟩ :=
    a287299TestSound (by omega) ht
  have hp : IsProperPrimePow u :=
    a287299ShiftProper hu
  unfold a
  apply Finset.card_pos.mpr
  refine ⟨u, Finset.mem_filter.mpr ?_⟩
  exact ⟨Finset.mem_range.mpr (by omega), hp, hv⟩
