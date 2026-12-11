import OMAReductions.R_oeis_a237168_R1

/-!
Finite witness certificate for A237168.
Every arithmetic assertion is checked inside Lean.
Finiteness is established by an explicit finite product bound,
without simplifying the product membership expression.
-/

open OMA.S_oeis_a237168

private def candidates237168 : List (ℕ × ℕ) :=
  [(7, 4), (11, 4), (13, 6), (17, 6),
   (37, 18), (41, 12), (53, 18), (61, 30),
   (97, 42), (151, 72), (181, 72), (197, 60),
   (227, 72), (233, 72), (251, 72), (269, 72),
   (277, 138), (397, 198), (433, 180),
   (457, 228), (487, 240), (541, 270),
   (557, 180), (593, 180), (743, 240)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 4096 in
private theorem candidates_valid237168
    (x : ℕ × ℕ) (hx : x ∈ candidates237168) :
    Nat.Prime x.1 ∧
      Nat.totient (x.1 + 1) = x.2 ∧
      Nat.Prime (x.2 - 1) ∧
      Nat.Prime (x.2 + 1) := by
  simp only [candidates237168, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  rcases hx with
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num
    · decide
    · norm_num
    · norm_num

private def trialDivisors237168 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

set_option maxHeartbeats 4000000 in
private theorem small_prime_mem237168
    (d : ℕ) (hd : d.Prime) (hb : d < 78) :
    d ∈ trialDivisors237168 := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d <;>
    norm_num [trialDivisors237168] at *

private def primeTest237168 (m : ℕ) : Bool :=
  if 2 ≤ m then
    trialDivisors237168.all
      (fun d => decide (m = d ∨ m % d ≠ 0))
  else false

private theorem primeTest_sound237168
    (m : ℕ) (hm : m < 6000)
    (h : primeTest237168 m = true) :
    m.Prime := by
  have hm2 : 2 ≤ m := by
    by_contra hn
    simp [primeTest237168, hn] at h
  have hall :
      trialDivisors237168.all
        (fun d => decide (m = d ∨ m % d ≠ 0)) =
          true := by
    simpa only [primeTest237168, if_pos hm2] using h
  by_contra hnp
  have hdprime : m.minFac.Prime :=
    Nat.minFac_prime (by omega)
  have hdsq : m.minFac ^ 2 ≤ m :=
    Nat.minFac_sq_le_self (by omega : 0 < m) hnp
  have hdsqrt : m.minFac ≤ m.sqrt :=
    Nat.le_sqrt'.mpr hdsq
  have hsqrt : m.sqrt < 78 :=
    Nat.sqrt_lt.mpr (by omega)
  have hdsmall : m.minFac < 78 :=
    lt_of_le_of_lt hdsqrt hsqrt
  have hdmem : m.minFac ∈ trialDivisors237168 :=
    small_prime_mem237168 m.minFac hdprime hdsmall
  have hdlt : m.minFac < m :=
    (Nat.not_prime_iff_minFac_lt hm2).mp hnp
  have hdvd : m.minFac ∣ m :=
    Nat.minFac_dvd m
  have hmod : m % m.minFac = 0 :=
    Nat.mod_eq_zero_of_dvd hdvd
  have htest :
      decide (m = m.minFac ∨ m % m.minFac ≠ 0) =
        true :=
    (List.all_eq_true.mp hall) _ hdmem
  have hor : m = m.minFac ∨ m % m.minFac ≠ 0 :=
    of_decide_eq_true htest
  rcases hor with he | he
  · omega
  · exact he hmod

private def hit237168 (n : ℕ) : Bool :=
  candidates237168.any
    (fun x =>
      if x.1 < n then
        primeTest237168 (2 * n - 1 - 2 * x.1)
      else false)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 4096 in
private theorem blocks237168
    (b : ℕ) (hb : b < 120) :
    ∀ i : Fin 25,
      3000 < 13 + 25 * b + i.val ∨
      hit237168 (13 + 25 * b + i.val) = true := by
  interval_cases b <;> decide

private theorem coverage237168
    (n : ℕ) (hn : 12 < n) (hN : n ≤ 3000) :
    hit237168 n = true := by
  have hb : (n - 13) / 25 < 120 := by omega
  have hi : (n - 13) % 25 < 25 :=
    Nat.mod_lt _ (by decide)
  have h :=
    blocks237168 ((n - 13) / 25) hb
      ⟨(n - 13) % 25, hi⟩
  change
    3000 < 13 + 25 * ((n - 13) / 25) +
      (n - 13) % 25 ∨
    hit237168
      (13 + 25 * ((n - 13) / 25) +
        (n - 13) % 25) = true at h
  have he :
      13 + 25 * ((n - 13) / 25) +
        (n - 13) % 25 = n := by omega
  rw [he] at h
  exact h.resolve_left (by omega)

private theorem witness237168
    (n : ℕ) (hn : 12 < n) (hN : n ≤ 3000) :
    ∃ p q : ℕ,
      p < n ∧
      Nat.Prime p ∧
      Nat.Prime q ∧
      Nat.Prime (Nat.totient (p + 1) - 1) ∧
      Nat.Prime (Nat.totient (p + 1) + 1) ∧
      2 * n - 1 = 2 * p + q := by
  have h := coverage237168 n hn hN
  unfold hit237168 at h
  obtain ⟨x, hx, ht⟩ := List.any_eq_true.mp h
  have hpn : x.1 < n := by
    by_contra hh
    simp [hh] at ht
  rw [if_pos hpn] at ht
  obtain ⟨hp, hphi, hm, hplus⟩ :=
    candidates_valid237168 x hx
  rw [← hphi] at hm hplus
  have hq :
      Nat.Prime (2 * n - 1 - 2 * x.1) :=
    primeTest_sound237168 _ (by omega) ht
  refine
    ⟨x.1, 2 * n - 1 - 2 * x.1,
      hpn, hp, hq, hm, hplus, ?_⟩
  omega

private theorem solution_set_finite237168
    (n : ℕ) :
    ({t : ℕ × ℕ | P n t.1 t.2} :
      Set (ℕ × ℕ)).Finite := by
  classical
  let F : Finset (ℕ × ℕ) :=
    (Finset.range (2 * n + 1)).product
      (Finset.range (2 * n + 1))
  refine F.finite_toSet.subset ?_
  intro t ht
  rcases t with ⟨u, v⟩
  change P n u v at ht
  unfold P at ht
  have hu : u < 2 * n + 1 := by omega
  have hv : v < 2 * n + 1 := by omega
  have hu_mem : u ∈ Finset.range (2 * n + 1) :=
    Finset.mem_range.mpr hu
  have hv_mem : v ∈ Finset.range (2 * n + 1) :=
    Finset.mem_range.mpr hv
  change (u, v) ∈
    (Finset.range (2 * n + 1)).product
      (Finset.range (2 * n + 1))
  exact Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩

set_option maxHeartbeats 4000000 in
private theorem witness_positive237168
    (n p q : ℕ)
    (hpn : p < n)
    (hp : Nat.Prime p)
    (hq : Nat.Prime q)
    (hm : Nat.Prime (Nat.totient (p + 1) - 1))
    (hplus : Nat.Prime (Nat.totient (p + 1) + 1))
    (he : 2 * n - 1 = 2 * p + q) :
    0 < a n := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hp0 : 0 < p := hp.pos
  have hq0 : 0 < q := hq.pos
  have hqq : q = 2 * n - 1 - 2 * p := by omega
  have hqq1 : q = 2 * n - 2 * p - 1 := by omega
  have hqq2 : q = 2 * (n - p) - 1 := by omega
  have hqq3 : q = 2 * n - (2 * p + 1) := by omega
  have hq' : Nat.Prime (2 * n - 1 - 2 * p) :=
    hqq ▸ hq
  have hq'1 : Nat.Prime (2 * n - 2 * p - 1) :=
    hqq1 ▸ hq
  have hq'2 : Nat.Prime (2 * (n - p) - 1) :=
    hqq2 ▸ hq
  have hq'3 : Nat.Prime (2 * n - (2 * p + 1)) :=
    hqq3 ▸ hq
  have hfinite := solution_set_finite237168 n
  have hnonempty :
      ({t : ℕ × ℕ | P n t.1 t.2} :
        Set (ℕ × ℕ)).Nonempty := by
    refine ⟨(p, q), ?_⟩
    change P n p q
    unfold P
    repeat' apply And.intro
    all_goals first | assumption | omega
  unfold a
  exact (Set.ncard_pos hfinite).mpr hnonempty

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := by
  intro n hn hN
  obtain ⟨p, q, hpn, hp, hq, hm, hplus, he⟩ :=
    witness237168 n hn hN
  exact witness_positive237168
    n p q hpn hp hq hm hplus he
