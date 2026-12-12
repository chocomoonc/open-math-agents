import OMAStatements.S_oeis_a177356
import Mathlib

-- Reduction oeis-a177356.R2 of A177356: a(n) is the index of the first 0 term in the rumor sequence with initial 0th term 1 and parameters b = 2 and n.
-- Credit: @chocomoonc
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction R2 for A177356 (the rumor sequence conjecture), valid for all bases `b > 1`.

Any orbit that never hits `0` passes through infinitely many power-of-`b` moduli `b ^ r`,
where its state is automatically a positive multiple `b * u < b ^ r`.

We split the conjecture into two independent hypotheses:

* `H1` (purely arithmetic, no mention of `rumorSeq`): for every base `b > 1` and threshold `R`,
  there exists an exponent `r >= R + 1` such that every positive multiple `b * u < b ^ r` admits
  a (not necessarily greedy) finite weighted base-`b` expansion
  `b ^ r * A + ∑ i ∈ Finset.range k, A % b ^ (i + 1) = b ^ k * (b * u)` with `k > 0`, `A < b ^ k`.
* `H2` (dynamical non-recurrence, strictly weaker than termination): for every `b > 1` and `n > 0`,
  the seed-`1` orbit `rumorSeq b n 1` visits `1` only finitely many times.

Key lemma (`hit_zero_or_one_of_weighted_eq`): at the first step `m + 1` where a finite weighted
expansion diverges from the greedy quotient sequence, the tail bound forces the remainder
`y (m + 1) <= N + m + 2`, which in turn forces `rumorSeq b N x (m + 1) <= 1`.
Stepping any surviving orbit to `N = b ^ r` via `H1` therefore produces a hit at `1`, and
re-applying `H1` beyond the cutoff given by `H2` yields a contradiction.
-/

namespace OMA.R_oeis_a177356_R2

open OMA.S_oeis_a177356

private lemma rumorSeq_add (b n z0 k m : ℕ) :
    rumorSeq b n z0 (k + m) = rumorSeq b (n + k) (rumorSeq b n z0 k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change b * rumorSeq b n z0 (k + m) % (k + m + 1 + n) =
      b * rumorSeq b (n + k) (rumorSeq b n z0 k) m % (m + 1 + (n + k))
    rw [ih, show k + m + 1 + n = m + 1 + (n + k) by omega]

private lemma tails_append (b k A d : ℕ) (hd : d < b) :
    ∑ i ∈ Finset.range (k + 1), (b * A + d) % b ^ (i + 1) =
      b * (∑ i ∈ Finset.range k, A % b ^ (i + 1)) + (k + 1) * d := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le d) hd
  rw [Finset.sum_range_succ']
  have h0 : (b * A + d) % b ^ (0 + 1) = d := by
    rw [pow_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  have hmod (i : ℕ) : (b * A + d) % b ^ (i + 2) = b * (A % b ^ (i + 1)) + d := by
    have hpow : b ^ (i + 2) = b * b ^ (i + 1) := by rw [pow_succ']
    have hlt : b * (A % b ^ (i + 1)) + d < b ^ (i + 2) := by
      have h1 : A % b ^ (i + 1) + 1 ≤ b ^ (i + 1) := Nat.mod_lt A (pow_pos hb _)
      rw [hpow]
      nlinarith
    have hdiv : b * A + d =
        b ^ (i + 2) * (A / b ^ (i + 1)) + (b * (A % b ^ (i + 1)) + d) := by
      have h2 := Nat.div_add_mod A (b ^ (i + 1))
      calc
        b * A + d = b * (b ^ (i + 1) * (A / b ^ (i + 1)) + A % b ^ (i + 1)) + d := by rw [h2]
        _ = b * b ^ (i + 1) * (A / b ^ (i + 1)) + (b * (A % b ^ (i + 1)) + d) := by ring
        _ = b ^ (i + 2) * (A / b ^ (i + 1)) + (b * (A % b ^ (i + 1)) + d) := by rw [hpow]
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [h0]
  have hsum : ∑ i ∈ Finset.range k, (b * A + d) % b ^ (i + 1 + 1) =
      ∑ i ∈ Finset.range k, (b * (A % b ^ (i + 1)) + d) :=
    Finset.sum_congr rfl fun i _ => hmod i
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul]
  ring

private lemma price_append (b N k A d : ℕ) (hd : d < b) :
    N * (b * A + d) + ∑ i ∈ Finset.range (k + 1), (b * A + d) % b ^ (i + 1) =
      b * (N * A + ∑ i ∈ Finset.range k, A % b ^ (i + 1)) + (N + k + 1) * d := by
  rw [tails_append b k A d hd]
  ring

private lemma price_split_bounds {b : ℕ} (hb : 1 < b) (N m L A R : ℕ) (hR : R < b ^ L) :
    b ^ L * (N * A + ∑ i ∈ Finset.range m, A % b ^ (i + 1)) ≤
        N * (b ^ L * A + R) + ∑ i ∈ Finset.range (m + L), (b ^ L * A + R) % b ^ (i + 1) ∧
      (b - 1) * (N * (b ^ L * A + R) +
          ∑ i ∈ Finset.range (m + L), (b ^ L * A + R) % b ^ (i + 1)) +
        (b - 1) * (N + m + L) + b ≤
      (b - 1) * (b ^ L * (N * A + ∑ i ∈ Finset.range m, A % b ^ (i + 1))) +
        ((b - 1) * (N + m + 1) + 1) * b ^ L := by
  induction L generalizing R with
  | zero =>
    have hR0 : R = 0 := by simpa using hR
    subst hR0
    simp only [pow_zero, one_mul, add_zero]
    constructor
    · exact le_rfl
    · have h1 : (b - 1) * (N + m) + b = (b - 1) * (N + m + 1) + 1 := by
        have : b = (b - 1) + 1 := by omega
        calc
          (b - 1) * (N + m) + b = (b - 1) * (N + m) + ((b - 1) + 1) := by rw [← this]
          _ = (b - 1) * (N + m + 1) + 1 := by ring
      omega
  | succ L ih =>
    have hb0 : 0 < b := by omega
    let R' := R / b
    let d := R % b
    have hd : d < b := Nat.mod_lt R hb0
    have hR_eq : R = b * R' + d := (Nat.div_add_mod R b).symm
    have hR' : R' < b ^ L := by
      rw [pow_succ'] at hR
      exact (Nat.div_lt_iff_lt_mul hb0).mpr (by rw [mul_comm]; exact hR)
    have harg : b ^ (L + 1) * A + R = b * (b ^ L * A + R') + d := by
      rw [hR_eq, pow_succ']
      ring
    obtain ⟨hlo, hhi⟩ := ih R' hR'
    have happ := price_append b N (m + L) (b ^ L * A + R') d hd
    rw [← harg, Nat.add_assoc m L 1] at happ
    constructor
    · rw [happ, pow_succ', mul_assoc]
      exact (Nat.mul_le_mul_left b hlo).trans (Nat.le_add_right _ _)
    · rw [happ]
      set Wf := N * (b ^ L * A + R') +
        ∑ i ∈ Finset.range (m + L), (b ^ L * A + R') % b ^ (i + 1)
      set Wp := N * A + ∑ i ∈ Finset.range m, A % b ^ (i + 1)
      have hd_le : d ≤ b - 1 := by omega
      have hstep :
          (b - 1) * (b * Wf + (N + (m + L) + 1) * d) + (b - 1) * (N + m + (L + 1)) + b ≤
          b * ((b - 1) * Wf + (b - 1) * (N + m + L) + b) := by
        have h1 : (b - 1) * ((N + (m + L) + 1) * d) ≤ (b - 1) * ((N + (m + L) + 1) * (b - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd_le)
        have hb_eq : b - 1 + 1 = b := by omega
        have h2 : (b - 1) * ((N + (m + L) + 1) * (b - 1)) + (b - 1) * (N + m + (L + 1)) + b =
            b * ((b - 1) * (N + m + L) + b) := by
          zify [show 1 ≤ b by omega]
          ring
        calc
          (b - 1) * (b * Wf + (N + (m + L) + 1) * d) + (b - 1) * (N + m + (L + 1)) + b
              = b * ((b - 1) * Wf) +
                ((b - 1) * ((N + (m + L) + 1) * d) + (b - 1) * (N + m + (L + 1)) + b) := by ring
          _ ≤ b * ((b - 1) * Wf) +
                ((b - 1) * ((N + (m + L) + 1) * (b - 1)) + (b - 1) * (N + m + (L + 1)) + b) := by
                omega
          _ = b * ((b - 1) * Wf) + b * ((b - 1) * (N + m + L) + b) := by rw [h2]
          _ = b * ((b - 1) * Wf + (b - 1) * (N + m + L) + b) := by ring
      calc
        (b - 1) * (b * Wf + (N + (m + L) + 1) * d) + (b - 1) * (N + m + (L + 1)) + b
            ≤ b * ((b - 1) * Wf + (b - 1) * (N + m + L) + b) := hstep
        _ ≤ b * ((b - 1) * (b ^ L * Wp) + ((b - 1) * (N + m + 1) + 1) * b ^ L) :=
              Nat.mul_le_mul_left b hhi
        _ = (b - 1) * (b ^ (L + 1) * Wp) + ((b - 1) * (N + m + 1) + 1) * b ^ (L + 1) := by
              rw [pow_succ']
              ring

private lemma hit_zero_or_one_of_weighted_eq {b N x k A : ℕ} (hb : 1 < b) (hk : 0 < k)
    (hA : A < b ^ k)
    (heq : N * A + ∑ i ∈ Finset.range k, A % b ^ (i + 1) = b ^ k * x) :
    ∃ m, 0 < m ∧ m ≤ k ∧ (rumorSeq b N x m = 0 ∨ rumorSeq b N x m = 1) := by
  have hb0 : 0 < b := by omega
  let W (m : ℕ) :=
    N * (A / b ^ (k - m)) + ∑ i ∈ Finset.range m, (A / b ^ (k - m)) % b ^ (i + 1)
  have hbound (m : ℕ) (hm : m ≤ k) :
      W m ≤ b ^ m * x ∧ b ^ m * x - W m ≤ N + m + 1 := by
    set L := k - m
    have hmL : m + L = k := Nat.add_sub_of_le hm
    have hR : A % b ^ L < b ^ L := Nat.mod_lt A (pow_pos hb0 L)
    have hA_eq : b ^ L * (A / b ^ L) + A % b ^ L = A := Nat.div_add_mod A (b ^ L)
    obtain ⟨hlo, hhi⟩ := price_split_bounds hb N m L (A / b ^ L) (A % b ^ L) hR
    rw [hA_eq, hmL, heq] at hlo hhi
    have hpow : b ^ k * x = b ^ L * (b ^ m * x) := by
      rw [← hmL, pow_add, mul_comm (b ^ m) (b ^ L), mul_assoc]
    rw [hpow] at hlo hhi
    have hWle : W m ≤ b ^ m * x := le_of_mul_le_mul_left hlo (pow_pos hb0 L)
    refine ⟨hWle, ?_⟩
    set y := b ^ m * x - W m
    have hy_eq : b ^ m * x = W m + y := (Nat.add_sub_of_le hWle).symm
    rw [hy_eq] at hhi
    change (b - 1) * (b ^ L * (W m + y)) + (b - 1) * (N + m + L) + b ≤
      (b - 1) * (b ^ L * W m) + ((b - 1) * (N + m + 1) + 1) * b ^ L at hhi
    have hstrict : (b - 1) * (b ^ L * y) < ((b - 1) * (N + m + 1) + 1) * b ^ L := by
      have hpos : 0 < (b - 1) * (N + m + L) + b := by omega
      have hrew : (b - 1) * (b ^ L * (W m + y)) =
          (b - 1) * (b ^ L * W m) + (b - 1) * (b ^ L * y) := by ring
      rw [hrew] at hhi
      omega
    have hstrict2 : (b - 1) * y < (b - 1) * (N + m + 1) + 1 := by
      have hmul : (b - 1) * y * b ^ L < ((b - 1) * (N + m + 1) + 1) * b ^ L := by
        linarith
      exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
    have hle2 : (b - 1) * y ≤ (b - 1) * (N + m + 1) := by omega
    exact le_of_mul_le_mul_left hle2 (by omega : 0 < b - 1)
  by_contra hnone
  push Not at hnone
  have hmatch (m : ℕ) (hm : m ≤ k) : b ^ m * x - W m = rumorSeq b N x m := by
    induction m with
    | zero =>
      have hA0 : A / b ^ k = 0 := Nat.div_eq_of_lt hA
      simp [W, hA0, rumorSeq]
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have hy_m : b ^ m * x - W m = rumorSeq b N x m := ih hm_lt.le
      have hW_m_le : W m ≤ b ^ m * x := (hbound m hm_lt.le).1
      have hW_s_le : W (m + 1) ≤ b ^ (m + 1) * x := (hbound (m + 1) hm).1
      have hy_s_le : b ^ (m + 1) * x - W (m + 1) ≤ N + (m + 1) + 1 := (hbound (m + 1) hm).2
      have hdiv_step : A / b ^ (k - (m + 1)) / b = A / b ^ (k - m) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, show k - (m + 1) + 1 = k - m by omega]
      set Am := A / b ^ (k - m)
      set d := A / b ^ (k - (m + 1)) % b
      have hd : d < b := Nat.mod_lt _ hb0
      have hAs : A / b ^ (k - (m + 1)) = b * Am + d := by
        rw [← hdiv_step]
        exact (Nat.div_add_mod (A / b ^ (k - (m + 1))) b).symm
      have hW_step : W (m + 1) = b * W m + (N + m + 1) * d := by
        dsimp only [W]
        rw [hAs]
        exact price_append b N m Am d hd
      set M := N + m + 1
      set zm := rumorSeq b N x m
      set zs := rumorSeq b N x (m + 1)
      set q := b * zm / M
      have hM_eq : m + 1 + N = M := by omega
      have hzs_eq : zs = b * zm % M := by
        dsimp only [zs, zm]
        rw [rumorSeq, hM_eq]
      have hzs_lt : zs < M := by
        rw [hzs_eq]
        exact Nat.mod_lt _ (by omega)
      have hdiv_zm : zs + M * q = b * zm := by
        rw [hzs_eq]
        exact Nat.mod_add_div (b * zm) M
      set ys := b ^ (m + 1) * x - W (m + 1)
      have hbal : ys + M * d = b * zm := by
        have h1 : W (m + 1) + ys = b ^ (m + 1) * x := Nat.add_sub_of_le hW_s_le
        have h2 : W m + zm = b ^ m * x := by
          rw [← hy_m]
          exact Nat.add_sub_of_le hW_m_le
        have h3 : b ^ (m + 1) * x = b * (b ^ m * x) := by rw [pow_succ', mul_assoc]
        rw [hW_step, h3, ← h2] at h1
        have h4 : b * W m + (M * d + ys) = b * W m + b * zm := by
          calc
            b * W m + (M * d + ys) = b * W m + M * d + ys := by ring
            _ = b * (W m + zm) := h1
            _ = b * W m + b * zm := by ring
        have h5 : M * d + ys = b * zm := Nat.add_left_cancel h4
        omega
      rcases lt_trichotomy d q with hlt | heq_dq | hgt
      · have hdiff : M + zs ≤ ys := by
          have hle : d + 1 ≤ q := hlt
          have hmul : M * (d + 1) ≤ M * q := Nat.mul_le_mul_left M hle
          rw [mul_add, mul_one] at hmul
          omega
        have hzs_le1 : zs ≤ 1 := by omega
        have hbad := hnone (m + 1) (Nat.succ_pos m) hm
        omega
      · rw [heq_dq] at hbal
        omega
      · have hle : q + 1 ≤ d := hgt
        have hmul : M * (q + 1) ≤ M * d := Nat.mul_le_mul_left M hle
        rw [mul_add, mul_one] at hmul
        omega
  have hfinal := hmatch k le_rfl
  have hWk : W k = b ^ k * x := by
    dsimp only [W]
    simpa using heq
  rw [hWk, Nat.sub_self] at hfinal
  exact (hnone k hk le_rfl).1 hfinal.symm

/-- Purely arithmetic hypothesis: for every base `b > 1`, there are arbitrarily large exponents
`r` such that every positive multiple `b * u < b ^ r` has a finite weighted base-`b` expansion. -/
def H1 : Prop :=
  ∀ (b R : ℕ), 1 < b →
    ∃ r ≥ R + 1, ∀ u : ℕ, 0 < u → b * u < b ^ r →
      ∃ k > 0, ∃ A < b ^ k,
        b ^ r * A + ∑ i ∈ Finset.range k, A % b ^ (i + 1) = b ^ k * (b * u)

/-- Dynamical non-recurrence hypothesis: every seed-`1` rumor sequence visits `1` only
finitely many times. -/
def H2 : Prop :=
  ∀ (b n : ℕ), 1 < b → 0 < n →
    ∃ M : ℕ, ∀ m ≥ M, rumorSeq b n 1 m ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z0 hb hn
  by_contra halive
  push Not at halive
  have hit_one_beyond (B : ℕ) : ∃ t > B, rumorSeq b n z0 t = 1 := by
    obtain ⟨r, hr, hpow⟩ := h1 b (n + B + 1) hb
    have hbr_gt : n + B < b ^ r := by
      have h2 : r < 2 ^ r := Nat.lt_two_pow_self
      have h3 : 2 ^ r ≤ b ^ r := Nat.pow_le_pow_left (by omega) r
      omega
    set s := b ^ r - n
    have hs_gt : B < s := by omega
    have hs_pos : 0 < s := by omega
    have hns : n + s = b ^ r := Nat.add_sub_of_le (by omega)
    set x := rumorSeq b n z0 s
    have hx_ne0 : x ≠ 0 := halive s
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
    have hx_lt : x < b ^ r := by
      dsimp only [x]
      rw [hj, rumorSeq, show j + 1 + n = b ^ r by omega]
      exact Nat.mod_lt _ (by omega)
    have hb_dvd_x : b ∣ x := by
      dsimp only [x]
      rw [hj, rumorSeq, show j + 1 + n = b ^ r by omega]
      have hbr_dvd : b ∣ b ^ r := dvd_pow_self b (by omega)
      have hmul_dvd : b ∣ b * rumorSeq b n z0 j := dvd_mul_right b _
      exact (Nat.dvd_mod_iff hbr_dvd).mpr hmul_dvd
    obtain ⟨u, hu_eq⟩ := hb_dvd_x
    have hu_pos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with rfl | hp
      · simp at hu_eq
        exact absurd hu_eq hx_ne0
      · exact hp
    have hbu_lt : b * u < b ^ r := hu_eq ▸ hx_lt
    obtain ⟨k, hk, A, hA, hWeq⟩ := hpow u hu_pos hbu_lt
    rw [← hu_eq] at hWeq
    obtain ⟨m, hm_pos, _, hhit⟩ := hit_zero_or_one_of_weighted_eq hb hk hA hWeq
    have hshift : rumorSeq b n z0 (s + m) = rumorSeq b (b ^ r) x m := by
      rw [rumorSeq_add, hns]
    refine ⟨s + m, by omega, ?_⟩
    rw [hshift]
    rcases hhit with h0 | h1'
    · exact absurd (hshift.trans h0) (halive (s + m))
    · exact h1'
  obtain ⟨t1, _, ht1⟩ := hit_one_beyond 0
  obtain ⟨M, hM⟩ := h2 b (n + t1) hb (by omega)
  obtain ⟨t2, ht2_gt, ht2⟩ := hit_one_beyond (t1 + M)
  have hshift : rumorSeq b (n + t1) 1 (t2 - t1) = rumorSeq b n z0 t2 := by
    rw [← ht1, ← rumorSeq_add, Nat.add_sub_of_le (by omega)]
  exact hM (t2 - t1) (by omega) (hshift.trans ht2)

end OMA.R_oeis_a177356_R2
