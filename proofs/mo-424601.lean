import OMAStatements.S_mo_424601
import Mathlib

namespace OMA.P_mo_424601

open Polynomial Finset

/-! ### Section 1: q-integers, q-factorials, and q-binomial coefficients -/

noncomputable def qC : ℕ → ℕ → Polynomial ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => qC n (k + 1) + X ^ (n - k) * qC n k

noncomputable def qI (m : ℕ) : Polynomial ℂ := ∑ j ∈ range m, X ^ j

noncomputable def qF (n : ℕ) : Polynomial ℂ := ∏ i ∈ range n, qI (i + 1)

lemma qC_zero_zero : qC 0 0 = 1 := rfl
lemma qC_zero_succ (k : ℕ) : qC 0 (k + 1) = 0 := rfl
lemma qC_succ_zero (n : ℕ) : qC (n + 1) 0 = 1 := rfl
lemma qC_zero (n : ℕ) : qC n 0 = 1 := by cases n <;> rfl
lemma qC_succ_succ (n k : ℕ) :
    qC (n + 1) (k + 1) = qC n (k + 1) + X ^ (n - k) * qC n k := rfl

lemma qI_zero : qI 0 = 0 := by simp [qI]
lemma qI_succ (m : ℕ) : qI (m + 1) = qI m + X ^ m := by simp [qI, Finset.sum_range_succ]
lemma qI_one : qI 1 = 1 := by simp [qI]

lemma qF_zero : qF 0 = 1 := by simp [qF]
lemma qF_succ (n : ℕ) : qF (n + 1) = qF n * qI (n + 1) := by
  simp [qF, Finset.prod_range_succ]

lemma geom (m : ℕ) : (X - 1) * qI m = X ^ m - 1 := by
  induction m with
  | zero => simp [qI]
  | succ m ih => rw [qI_succ, mul_add, ih]; ring

lemma qI_coeff_zero {m : ℕ} (hm : 0 < m) : (qI m).coeff 0 = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [qI_succ, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    cases m with
    | zero => simp [qI]
    | succ m =>
      have hm' : 0 < m + 1 := Nat.succ_pos m
      simp [ih hm']

lemma qI_ne_zero {m : ℕ} (hm : 0 < m) : qI m ≠ 0 := by
  intro h
  have := congrArg (Polynomial.coeff · 0) h
  rw [qI_coeff_zero hm, Polynomial.coeff_zero] at this
  exact one_ne_zero this

lemma qF_ne_zero (n : ℕ) : qF n ≠ 0 := by
  induction n with
  | zero => simp [qF_zero]
  | succ n ih => rw [qF_succ]; exact mul_ne_zero ih (qI_ne_zero (Nat.succ_pos n))

lemma qC_eq_zero {n k : ℕ} (hk : n < k) : qC n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact qC_zero_succ k
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [qC_succ_succ, ih (by omega : n < k + 1), ih (by omega : n < k)]
      simp

lemma qC_diag (n : ℕ) : qC n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qC_succ_succ]
    simp [qC_eq_zero (Nat.lt_succ_self n), ih]

lemma qC_one (n : ℕ) : qC n 1 = qI n := by
  induction n with
  | zero => simp [qC_zero_succ, qI_zero]
  | succ n ih =>
    have : qC (n + 1) 1 = qC (n + 1) (0 + 1) := rfl
    rw [this, qC_succ_succ, qC_zero, ih, qI_succ]
    simp

lemma qI_add (a b : ℕ) : qI (a + b) = qI a + X ^ a * qI b := by
  induction b with
  | zero => simp [qI_zero]
  | succ b ih => rw [Nat.add_succ, qI_succ, ih, qI_succ]; ring

lemma qC_qF (n k : ℕ) (hk : k ≤ n) : qC n k * qF k * qF (n - k) = qF n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qC_zero_zero, qF_zero]
  | succ n ih =>
    cases k with
    | zero =>
      simp [qC_succ_zero, qF_zero, qF_succ]
    | succ k =>
      have hk' : k ≤ n := by omega
      by_cases hlt : n < k + 1
      · have hkEq : k = n := by omega
        simp [hkEq, qC_succ_succ, qC_eq_zero (Nat.lt_succ_self n), qC_diag, qF_zero]
      · have hk1 : k + 1 ≤ n := by omega
        rw [qC_succ_succ]
        have hsub : n + 1 - (k + 1) = n - k := by omega
        rw [hsub, qF_succ, qF_succ]
        have hF : qF (n - k) = qF (n - (k + 1)) * qI (n - k) := by
          have hstep : n - k = n - (k + 1) + 1 := by omega
          rw [hstep, qF_succ]
        rw [hF]
        have hA := ih (k + 1) hk1
        have hB := ih k hk'
        have hsum : qI (n - k) + X ^ (n - k) * qI (k + 1) = qI (n + 1) := by
          have hadd : n - k + (k + 1) = n + 1 := by omega
          rw [← hadd]
          exact (qI_add (n - k) (k + 1)).symm
        calc
          (qC n (k + 1) + X ^ (n - k) * qC n k) * (qF k * qI (k + 1)) * (qF (n - (k + 1)) * qI (n - k)) =
              qC n (k + 1) * (qF k * qI (k + 1)) * qF (n - (k + 1)) * qI (n - k) +
              X ^ (n - k) * qC n k * (qF k * qI (k + 1)) * qF (n - (k + 1)) * qI (n - k) := by ring
          _ = (qC n (k + 1) * qF (k + 1) * qF (n - (k + 1))) * qI (n - k) +
              X ^ (n - k) * (qC n k * qF k * qF (n - k)) * qI (k + 1) := by
                rw [qF_succ, hF]
                ring
          _ = qF n * qI (n - k) + X ^ (n - k) * qF n * qI (k + 1) := by
                rw [hA, hB]
          _ = qF n * (qI (n - k) + X ^ (n - k) * qI (k + 1)) := by ring
          _ = qF n * qI (n + 1) := by rw [hsum]

lemma cancel_qF {a b : Polynomial ℂ} {m : ℕ} (h : a * qF m = b * qF m) : a = b :=
  mul_right_cancel₀ (qF_ne_zero m) h

lemma absorb_top (n k : ℕ) (hk : k ≤ n) (hkn : k < n) :
    qI (n - k) * qC n k = qI n * qC (n - 1) k := by
  have h1 := qC_qF n k hk
  have h2 := qC_qF (n - 1) k (by omega)
  have hF : qF (n - k) = qI (n - k) * qF (n - k - 1) := by
    have hstep : n - k = (n - k - 1) + 1 := by omega
    conv_lhs => rw [hstep]
    rw [qF_succ, mul_comm, ← hstep]
  have hFn : qF n = qI n * qF (n - 1) := by
    have hstep : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hstep]
    rw [qF_succ, mul_comm, ← hstep]
  have hidx : n - 1 - k = n - k - 1 := by omega
  have h3 : qI (n - k) * qC n k * qF k * qF (n - k - 1) =
      qI n * qC (n - 1) k * qF k * qF (n - k - 1) := by
    calc
      qI (n - k) * qC n k * qF k * qF (n - k - 1) =
          qC n k * qF k * (qI (n - k) * qF (n - k - 1)) := by ring
      _ = qF n := by rw [← hF, h1]
      _ = qI n * qF (n - 1) := hFn
      _ = qI n * (qC (n - 1) k * qF k * qF (n - 1 - k)) := by rw [h2]
      _ = qI n * qC (n - 1) k * qF k * qF (n - k - 1) := by rw [hidx]; ring
  exact cancel_qF (cancel_qF h3)

lemma qC_adj_rel (n k : ℕ) (hk0 : 0 < k) (hkn : k ≤ n) :
    qI k * qC n k = qI (n - k + 1) * qC n (k - 1) := by
  have h1 := qC_qF n k hkn
  have h2 := qC_qF n (k - 1) (by omega)
  have hFk : qF k = qI k * qF (k - 1) := by
    have hstep : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hstep]
    rw [qF_succ, mul_comm, ← hstep]
  have hFnk : qF (n - (k - 1)) = qI (n - k + 1) * qF (n - k) := by
    have hstep : n - (k - 1) = (n - k) + 1 := by omega
    rw [hstep, qF_succ, mul_comm]
  have h3 : qI k * qC n k * qF (k - 1) * qF (n - k) =
      qI (n - k + 1) * qC n (k - 1) * qF (k - 1) * qF (n - k) := by
    calc
      qI k * qC n k * qF (k - 1) * qF (n - k) =
          qC n k * (qI k * qF (k - 1)) * qF (n - k) := by ring
      _ = qF n := by rw [← hFk, h1]
      _ = qC n (k - 1) * qF (k - 1) * qF (n - (k - 1)) := h2.symm
      _ = qI (n - k + 1) * qC n (k - 1) * qF (k - 1) * qF (n - k) := by rw [hFnk]; ring
  exact cancel_qF (cancel_qF h3)

lemma qC_symm (n k : ℕ) (hk : k ≤ n) : qC n (n - k) = qC n k := by
  have h1 := qC_qF n (n - k) (Nat.sub_le n k)
  have h2 := qC_qF n k hk
  have hsub : n - (n - k) = k := Nat.sub_sub_self hk
  rw [hsub] at h1
  have h3 : qC n (n - k) * qF k * qF (n - k) = qC n k * qF k * qF (n - k) := by
    calc
      qC n (n - k) * qF k * qF (n - k) = qC n (n - k) * qF (n - k) * qF k := by ring
      _ = qF n := h1
      _ = qC n k * qF k * qF (n - k) := h2.symm
  exact cancel_qF (cancel_qF h3)

lemma qC_succ_succ_alt (n k : ℕ) :
    qC (n + 1) (k + 1) = qC n k + X ^ (k + 1) * qC n (k + 1) := by
  by_cases hgt : n < k
  · rw [qC_eq_zero (by omega : n + 1 < k + 1), qC_eq_zero hgt,
        qC_eq_zero (by omega : n < k + 1)]
    simp
  · by_cases heq : k = n
    · subst heq
      rw [qC_diag, qC_diag, qC_eq_zero (Nat.lt_succ_self k)]
      simp
    · have hlt : k < n := by omega
      set j := n - k - 1
      have hj1 : j + 1 = n - k := by omega
      have hnj : n - j = k + 1 := by omega
      have hsym1 : qC (n + 1) (k + 1) = qC (n + 1) (j + 1) := by
        have := qC_symm (n + 1) (k + 1) (by omega)
        rw [show n + 1 - (k + 1) = j + 1 by omega] at this
        exact this.symm
      have hsym2 : qC n (j + 1) = qC n k := by
        have := qC_symm n k (by omega)
        rw [hj1]
        exact this
      have hsym3 : qC n j = qC n (k + 1) := by
        have := qC_symm n (k + 1) (by omega)
        rw [show n - (k + 1) = j by omega] at this
        exact this
      rw [hsym1, qC_succ_succ, hnj, hsym2, hsym3]

noncomputable def qCZ (n : ℕ) (k : ℤ) : Polynomial ℂ :=
  if 0 ≤ k then qC n k.toNat else 0

lemma qCZ_ofNat (n k : ℕ) : qCZ n (k : ℤ) = qC n k := by
  simp [qCZ]

lemma qCZ_neg (n : ℕ) {k : ℤ} (hk : k < 0) : qCZ n k = 0 := by
  simp [qCZ, not_le.mpr hk]

lemma qCZ_succ_left (n : ℕ) (k : ℤ) (hk : k ≤ (n : ℤ) + 1) :
    qCZ (n + 1) k = qCZ n k + X ^ ((n : ℤ) + 1 - k).toNat * qCZ n (k - 1) := by
  by_cases hneg : k < 0
  · rw [qCZ_neg (n + 1) hneg, qCZ_neg n hneg, qCZ_neg n (by omega)]
    simp
  · by_cases hzero : k = 0
    · subst hzero
      rw [qCZ_neg n (by omega : (0 : ℤ) - 1 < 0)]
      simp only [qCZ, le_refl, ↓reduceIte, Int.toNat_zero, mul_zero, add_zero, qC_zero]
    · have hpos : 0 < k := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      have h1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
      have h2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
      have h3 : ((n : ℤ) + 1 - ((m : ℤ) + 1)).toNat = n - m := by omega
      simp only [qCZ, show (0 : ℤ) ≤ (m : ℤ) + 1 by omega, ↓reduceIte,
        show (0 : ℤ) ≤ (m : ℤ) + 1 - 1 by omega, h1, h2, h3]
      exact qC_succ_succ n m

lemma qCZ_succ_right (n : ℕ) (k : ℤ) :
    qCZ (n + 1) k = qCZ n (k - 1) + X ^ k.toNat * qCZ n k := by
  by_cases hneg : k < 0
  · rw [qCZ_neg (n + 1) hneg, qCZ_neg n (by omega), qCZ_neg n hneg]
    simp
  · by_cases hzero : k = 0
    · subst hzero
      rw [qCZ_neg n (by omega : (0 : ℤ) - 1 < 0)]
      simp only [qCZ, le_refl, ↓reduceIte, Int.toNat_zero, pow_zero, one_mul, zero_add, qC_zero]
    · have hpos : 0 < k := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      have h1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
      have h2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
      simp only [qCZ, show (0 : ℤ) ≤ (m : ℤ) + 1 by omega, ↓reduceIte,
        show (0 : ℤ) ≤ (m : ℤ) + 1 - 1 by omega, h1, h2]
      exact qC_succ_succ_alt n m

/-! ### Section 2: Explicit forest polynomial and root-of-unity agreement -/

noncomputable def forestPoly (n : ℕ) : Polynomial ℂ :=
  qC (3 * n + 1) n - X ^ (n + 2) * qC (3 * n + 1) (n - 1)

lemma qI_mul_forest (n : ℕ) (hn : 0 < n) :
    qI (2 * n + 2) * forestPoly n = qI (n + 2) * qC (3 * n + 1) n := by
  have hadj := qC_adj_rel (3 * n + 1) n hn (by omega)
  have hsub : 3 * n + 1 - n + 1 = 2 * n + 2 := by omega
  rw [hsub] at hadj
  have hadd : qI (2 * n + 2) = qI (n + 2) + X ^ (n + 2) * qI n := by
    have : 2 * n + 2 = (n + 2) + n := by omega
    rw [this, qI_add]
  unfold forestPoly
  calc
    qI (2 * n + 2) * (qC (3 * n + 1) n - X ^ (n + 2) * qC (3 * n + 1) (n - 1)) =
        qI (2 * n + 2) * qC (3 * n + 1) n -
        X ^ (n + 2) * (qI (2 * n + 2) * qC (3 * n + 1) (n - 1)) := by ring
    _ = qI (2 * n + 2) * qC (3 * n + 1) n -
        X ^ (n + 2) * (qI n * qC (3 * n + 1) n) := by rw [← hadj]
    _ = (qI (2 * n + 2) - X ^ (n + 2) * qI n) * qC (3 * n + 1) n := by ring
    _ = qI (n + 2) * qC (3 * n + 1) n := by rw [hadd]; ring

lemma forest_sub_target (n : ℕ) (hn : 0 < n) :
    forestPoly n - (qCZ (3 * n) n - qCZ (3 * n) ((n : ℤ) - 2)) =
      (1 - X ^ (n + 2)) * qCZ (3 * n) ((n : ℤ) - 2) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [qCZ_ofNat, qCZ_neg (3 * 1) (by omega : ((1 : ℕ) : ℤ) - 2 < 0)]
    unfold forestPoly
    simp only [Nat.sub_self, qC_succ_zero, qC_one, mul_one, sub_zero, mul_zero]
    rw [show 3 * 1 + 1 = 3 + 1 by rfl, qI_succ]
    ring
  · have hn2 : 2 ≤ n := by omega
    have hcz1 : qCZ (3 * n) n = qC (3 * n) n := qCZ_ofNat (3 * n) n
    have hcz2 : qCZ (3 * n) ((n : ℤ) - 2) = qC (3 * n) (n - 2) := by
      rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, qCZ_ofNat]
    rw [hcz1, hcz2]
    have hrec1 : qC (3 * n + 1) n =
        qC (3 * n) n + X ^ (2 * n + 1) * qC (3 * n) (n - 1) := by
      have h1 : n = (n - 1) + 1 := by omega
      have h2 : 3 * n - (n - 1) = 2 * n + 1 := by omega
      conv_lhs => arg 2; rw [h1]
      rw [qC_succ_succ, h2, ← h1]
    have hrec2 : qC (3 * n + 1) (n - 1) =
        qC (3 * n) (n - 1) + X ^ (2 * n + 2) * qC (3 * n) (n - 2) := by
      have h1 : n - 1 = (n - 2) + 1 := by omega
      have h2 : 3 * n - (n - 2) = 2 * n + 2 := by omega
      conv_lhs => arg 2; rw [h1]
      rw [qC_succ_succ, h2, ← h1]
    have hadj := qC_adj_rel (3 * n) (n - 1) (by omega) (by omega)
    rw [show 3 * n - (n - 1) + 1 = 2 * n + 2 by omega,
        show n - 1 - 1 = n - 2 by omega] at hadj
    have hpow1 : (X : Polynomial ℂ) ^ (2 * n + 1) - X ^ (n + 2) =
        X ^ (n + 2) * ((X - 1) * qI (n - 1)) := by
      rw [geom (n - 1)]
      have hexp : n + 2 + (n - 1) = 2 * n + 1 := by omega
      rw [mul_sub, ← pow_add, hexp, mul_one]
    have hpow2 : (X : Polynomial ℂ) ^ (n + 2) * ((X - 1) * qI (2 * n + 2)) =
        X ^ (3 * n + 4) - X ^ (n + 2) := by
      rw [geom (2 * n + 2)]
      have hexp : n + 2 + (2 * n + 2) = 3 * n + 4 := by omega
      rw [mul_sub, ← pow_add, hexp, mul_one]
    have hpow3 : (X : Polynomial ℂ) ^ (n + 2) * X ^ (2 * n + 2) = X ^ (3 * n + 4) := by
      rw [← pow_add]
      congr 1
      omega
    unfold forestPoly
    rw [hrec1, hrec2]
    calc
      qC (3 * n) n + X ^ (2 * n + 1) * qC (3 * n) (n - 1) -
          X ^ (n + 2) * (qC (3 * n) (n - 1) + X ^ (2 * n + 2) * qC (3 * n) (n - 2)) -
          (qC (3 * n) n - qC (3 * n) (n - 2))
        = (X ^ (2 * n + 1) - X ^ (n + 2)) * qC (3 * n) (n - 1) +
          (1 - X ^ (n + 2) * X ^ (2 * n + 2)) * qC (3 * n) (n - 2) := by ring
      _ = X ^ (n + 2) * (X - 1) * (qI (n - 1) * qC (3 * n) (n - 1)) +
          (1 - X ^ (3 * n + 4)) * qC (3 * n) (n - 2) := by
            rw [hpow1, hpow3]; ring
      _ = X ^ (n + 2) * ((X - 1) * qI (2 * n + 2)) * qC (3 * n) (n - 2) +
          (1 - X ^ (3 * n + 4)) * qC (3 * n) (n - 2) := by
            rw [hadj]; ring
      _ = (X ^ (3 * n + 4) - X ^ (n + 2)) * qC (3 * n) (n - 2) +
          (1 - X ^ (3 * n + 4)) * qC (3 * n) (n - 2) := by
            rw [hpow2]
      _ = (1 - X ^ (n + 2)) * qC (3 * n) (n - 2) := by ring

lemma eval_target_eq_forest (n : ℕ) (hn : 0 < n) (z : ℂ)
    (hz : z ^ n = 1 ∨ z ^ (n + 2) = 1) :
    (qCZ (3 * n) n - qCZ (3 * n) ((n : ℤ) - 2)).eval z = (forestPoly n).eval z := by
  have hdiff := congrArg (Polynomial.eval z) (forest_sub_target n hn)
  rw [Polynomial.eval_sub, Polynomial.eval_mul] at hdiff
  suffices hzero :
      (1 - (X : Polynomial ℂ) ^ (n + 2)).eval z *
        (qCZ (3 * n) ((n : ℤ) - 2)).eval z = 0 by
    rw [hzero] at hdiff
    exact (sub_eq_zero.mp hdiff).symm
  by_cases hn1 : n = 1
  · subst hn1
    rw [qCZ_neg (3 * 1) (by omega : ((1 : ℕ) : ℤ) - 2 < 0), Polynomial.eval_zero, mul_zero]
  · have hn2 : 2 ≤ n := by omega
    have hcz2 : qCZ (3 * n) ((n : ℤ) - 2) = qC (3 * n) (n - 2) := by
      rw [show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega, qCZ_ofNat]
    rw [hcz2]
    rcases hz with hzn | hzn2
    · have habs := absorb_top (3 * n) (n - 2) (by omega) (by omega)
      rw [show 3 * n - (n - 2) = 2 * n + 2 by omega] at habs
      have hmul : (X ^ (2 * n + 2) - 1) * qC (3 * n) (n - 2) =
          (X ^ (3 * n) - 1) * qC (3 * n - 1) (n - 2) := by
        calc
          (X ^ (2 * n + 2) - 1) * qC (3 * n) (n - 2) =
              (X - 1) * (qI (2 * n + 2) * qC (3 * n) (n - 2)) := by rw [← geom]; ring
          _ = (X - 1) * (qI (3 * n) * qC (3 * n - 1) (n - 2)) := by rw [habs]
          _ = (X ^ (3 * n) - 1) * qC (3 * n - 1) (n - 2) := by rw [← geom]; ring
      have hev := congrArg (Polynomial.eval z) hmul
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hev ⊢
      have hz3n : z ^ (3 * n) = 1 := by
        rw [mul_comm, pow_mul, hzn, one_pow]
      have hz2n2 : z ^ (2 * n + 2) = z ^ (n + 2) := by
        calc
          z ^ (2 * n + 2) = (z ^ n) ^ 2 * z ^ 2 := by rw [pow_add, mul_comm 2 n, pow_mul]
          _ = 1 ^ 2 * z ^ 2 := by rw [hzn]
          _ = z ^ n * z ^ 2 := by rw [hzn]; ring
          _ = z ^ (n + 2) := by rw [← pow_add]
      rw [hz3n, sub_self, zero_mul, hz2n2] at hev
      linear_combination -hev
    · simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, hzn2, sub_self, zero_mul]

/-! ### Section 3: Shifted ballot words and major-index recursion -/

def snocB {m : ℕ} (u : Fin m → Bool) (c : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) u c

lemma snocB_castSucc {m : ℕ} (u : Fin m → Bool) (c : Bool) (i : Fin m) :
    snocB u c i.castSucc = u i := by
  simp [snocB]

lemma snocB_last {m : ℕ} (u : Fin m → Bool) (c : Bool) :
    snocB u c (Fin.last m) = c := by
  simp [snocB]

lemma init_snocB {m : ℕ} (u : Fin m → Bool) (c : Bool) :
    Fin.init (snocB u c) = u := by
  simp [snocB]

lemma snocB_init_self {m : ℕ} (w : Fin (m + 1) → Bool) :
    snocB (Fin.init w) (w (Fin.last m)) = w := by
  simp [snocB]

def countTrue {m : ℕ} (w : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => w i = true)).card

def isBallot {m : ℕ} (w : Fin m → Bool) : Prop :=
  ∀ k : ℕ, k ≤ m →
    2 * (Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = true)).card ≤ k + 1

def wordMaj {m : ℕ} (w : Fin m → Bool) : ℕ :=
  ∑ i : Fin m,
    if 0 < i.val then
      if w ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ = false ∧ w i = true
      then i.val else 0
    else 0

open Classical in
noncomputable def ballotSet (m b : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun w => countTrue w = b ∧ isBallot w)

open Classical in
noncomputable def ballotSetEnd (m b : ℕ) (c : Bool) (hm : 0 < m) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun w => countTrue w = b ∧ isBallot w ∧ w ⟨m - 1, by omega⟩ = c)

noncomputable def ballotPoly (m b : ℕ) : Polynomial ℂ :=
  ∑ w ∈ ballotSet m b, X ^ wordMaj w

noncomputable def ballotPolyEnd (m b : ℕ) (c : Bool) (hm : 0 < m) : Polynomial ℂ :=
  ∑ w ∈ ballotSetEnd m b c hm, X ^ wordMaj w

lemma countTrue_snocB {m : ℕ} (u : Fin m → Bool) (c : Bool) :
    countTrue (snocB u c) = countTrue u + if c = true then 1 else 0 := by
  unfold countTrue
  have hcard := Finset.card_filter (fun i : Fin (m + 1) => snocB u c i = true) Finset.univ
  have hcard' := Finset.card_filter (fun i : Fin m => u i = true) Finset.univ
  rw [hcard, hcard', Fin.sum_univ_castSucc]
  simp only [snocB_castSucc, snocB_last]

lemma initial_count_snocB {m : ℕ} (u : Fin m → Bool) (c : Bool) {k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin (m + 1) => i.val < k ∧ snocB u c i = true)).card =
      (Finset.univ.filter (fun i : Fin m => i.val < k ∧ u i = true)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last m).val < k ∧ snocB u c (Fin.last m) = true) := by
    intro h; exact absurd h.1 (by simp; omega)
  simp only [Fin.val_castSucc, snocB_castSucc, hlast, ↓reduceIte, add_zero]

lemma initial_count_full {m : ℕ} (w : Fin m → Bool) :
    (Finset.univ.filter (fun i : Fin m => i.val < m ∧ w i = true)).card = countTrue w := by
  unfold countTrue
  congr 1
  ext i
  simp

lemma isBallot_snocB_iff {m : ℕ} (u : Fin m → Bool) (c : Bool)
    (htop : 2 * countTrue (snocB u c) ≤ m + 2) :
    isBallot (snocB u c) ↔ isBallot u := by
  constructor
  · intro h k hk
    have hk' := h k (by omega)
    rwa [initial_count_snocB u c hk] at hk'
  · intro h k hk
    by_cases hkm : k ≤ m
    · rw [initial_count_snocB u c hkm]
      exact h k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      rw [initial_count_full]
      exact htop

lemma wordMaj_snocB_false {m : ℕ} (u : Fin m → Bool) :
    wordMaj (snocB u false) = wordMaj u := by
  unfold wordMaj
  rw [Fin.sum_univ_castSucc]
  have hlast : (if 0 < (Fin.last m).val then
      if snocB u false ⟨(Fin.last m).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last m).isLt⟩ = false ∧
         snocB u false (Fin.last m) = true
      then (Fin.last m).val else 0 else 0) = 0 := by
    simp [snocB_last]
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : 0 < i.val
  · simp only [Fin.val_castSucc, hi, ↓reduceIte, snocB_castSucc]
    have hidx : (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.castSucc.isLt⟩ : Fin (m + 1)) =
        Fin.castSucc ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := rfl
    rw [hidx, snocB_castSucc]
  · simp only [Fin.val_castSucc, hi, ↓reduceIte]

lemma wordMaj_snocB_true {m : ℕ} (u : Fin (m + 1) → Bool) :
    wordMaj (snocB u true) =
      wordMaj u + if u ⟨m, Nat.lt_succ_self m⟩ = false then m + 1 else 0 := by
  unfold wordMaj
  rw [Fin.sum_univ_castSucc]
  have hhead :
      (∑ i : Fin (m + 1),
        if 0 < (Fin.castSucc i).val then
          if snocB u true ⟨(Fin.castSucc i).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Fin.castSucc i).isLt⟩ = false ∧
             snocB u true (Fin.castSucc i) = true
          then (Fin.castSucc i).val else 0
        else 0) =
      ∑ i : Fin (m + 1),
        if 0 < i.val then
          if u ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ = false ∧ u i = true
          then i.val else 0
        else 0 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : 0 < i.val
    · simp only [Fin.val_castSucc, hi, ↓reduceIte, snocB_castSucc]
      have hidx : (⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.castSucc.isLt⟩ : Fin (m + 2)) =
          Fin.castSucc ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ := rfl
      rw [hidx, snocB_castSucc]
    · simp only [Fin.val_castSucc, hi, ↓reduceIte]
  rw [hhead]
  congr 1
  have hprev :
      (⟨(Fin.last (m + 1)).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (Fin.last (m + 1)).isLt⟩ : Fin (m + 2)) =
      Fin.castSucc ⟨m, Nat.lt_succ_self m⟩ := by
    ext; simp
  rw [hprev, snocB_castSucc, snocB_last]
  simp

lemma ballotPoly_split (m b : ℕ) (hm : 0 < m) :
    ballotPoly m b = ballotPolyEnd m b false hm + ballotPolyEnd m b true hm := by
  unfold ballotPoly ballotPolyEnd ballotSet ballotSetEnd
  rw [← Finset.sum_union]
  · congr 1
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w ⟨m - 1, by omega⟩ <;> tauto
  · rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    rw [hw1.2.2] at hw2
    exact Bool.false_ne_true hw2.2.2

lemma ballotPolyEnd_succ_false (m b : ℕ) (hbal : 2 * b ≤ m + 2) :
    ballotPolyEnd (m + 1) b false (Nat.succ_pos m) = ballotPoly m b := by
  unfold ballotPolyEnd ballotPoly
  symm
  refine Finset.sum_bij (fun u _ => snocB u false) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [ballotSet, ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hcnt : countTrue (snocB u false) = b := by
      rw [countTrue_snocB]; simp [hu.1]
    refine ⟨hcnt, (isBallot_snocB_iff u false (by omega)).mpr hu.2, ?_⟩
    have hlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp
    rw [hlast, snocB_last]
  · intro u₁ _ u₂ _ h
    have := congrArg Fin.init h
    simpa [init_snocB] using this
  · intro w hw
    simp only [ballotSet, ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hlast : w (Fin.last m) = false := by
      convert hw.2.2 using 2; ext; simp
    have hsnoc : snocB (Fin.init w) false = w := by
      rw [← hlast, snocB_init_self]
    refine ⟨Fin.init w, ?_, hsnoc⟩
    have hcnt : countTrue (Fin.init w) = b := by
      have := countTrue_snocB (Fin.init w) false
      rw [hsnoc] at this
      simp at this
      omega
    have hbal' : isBallot (Fin.init w) := by
      have := (isBallot_snocB_iff (Fin.init w) false (by rw [hsnoc, hw.1]; omega)).mp
      rw [hsnoc] at this
      exact this hw.2.1
    exact ⟨hcnt, hbal'⟩
  · intro u _
    rw [wordMaj_snocB_false]

lemma ballotPolyEnd_succ_true (m b : ℕ) (hbal : 2 * (b + 1) ≤ m + 3) :
    ballotPolyEnd (m + 2) (b + 1) true (Nat.succ_pos (m + 1)) =
      X ^ (m + 1) * ballotPolyEnd (m + 1) b false (Nat.succ_pos m) +
      ballotPolyEnd (m + 1) b true (Nat.succ_pos m) := by
  have hbij :
      ballotPolyEnd (m + 2) (b + 1) true (Nat.succ_pos (m + 1)) =
        ∑ u ∈ ballotSet (m + 1) b,
          X ^ (wordMaj u + if u ⟨m, Nat.lt_succ_self m⟩ = false then m + 1 else 0) := by
    unfold ballotPolyEnd
    symm
    refine Finset.sum_bij (fun u _ => snocB u true) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [ballotSet, ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hcnt : countTrue (snocB u true) = b + 1 := by
        rw [countTrue_snocB]; simp [hu.1]
      refine ⟨hcnt, (isBallot_snocB_iff u true (by omega)).mpr hu.2, ?_⟩
      have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by ext; simp
      rw [hlast, snocB_last]
    · intro u₁ _ u₂ _ h
      have := congrArg Fin.init h
      simpa [init_snocB] using this
    · intro w hw
      simp only [ballotSet, ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hlast : w (Fin.last (m + 1)) = true := by
        convert hw.2.2 using 2; ext; simp
      have hsnoc : snocB (Fin.init w) true = w := by
        rw [← hlast, snocB_init_self]
      refine ⟨Fin.init w, ?_, hsnoc⟩
      have hcnt : countTrue (Fin.init w) = b := by
        have := countTrue_snocB (Fin.init w) true
        rw [hsnoc] at this
        simp at this
        omega
      have hbal' : isBallot (Fin.init w) := by
        have := (isBallot_snocB_iff (Fin.init w) true (by rw [hsnoc, hw.1]; omega)).mp
        rw [hsnoc] at this
        exact this hw.2.1
      exact ⟨hcnt, hbal'⟩
    · intro u _
      rw [wordMaj_snocB_true]
  rw [hbij]
  have hunion :
      ballotSet (m + 1) b =
        ballotSetEnd (m + 1) b false (Nat.succ_pos m) ∪
        ballotSetEnd (m + 1) b true (Nat.succ_pos m) := by
    ext u
    simp only [ballotSet, ballotSetEnd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases u ⟨m + 1 - 1, by omega⟩ <;> tauto
  have hdisj :
      Disjoint (ballotSetEnd (m + 1) b false (Nat.succ_pos m))
        (ballotSetEnd (m + 1) b true (Nat.succ_pos m)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    rw [hu1.2.2] at hu2
    exact Bool.false_ne_true hu2.2.2
  rw [hunion, Finset.sum_union hdisj]
  unfold ballotPolyEnd
  rw [Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hlast : u ⟨m, Nat.lt_succ_self m⟩ = false := hu.2.2
    simp only [hlast, ↓reduceIte, pow_add, mul_comm]
  · refine Finset.sum_congr rfl (fun u hu => ?_)
    simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hlast : u ⟨m, Nat.lt_succ_self m⟩ = true := hu.2.2
    simp only [hlast, Bool.true_eq_false, ↓reduceIte, add_zero]

lemma ballotPolyEnd_closed (m : ℕ) :
    ∀ b : ℕ, 2 * b ≤ m + 2 →
      ballotPolyEnd (m + 1) b false (Nat.succ_pos m) =
        qCZ m b - qCZ m ((b : ℤ) - 2) ∧
      ballotPolyEnd (m + 1) b true (Nat.succ_pos m) =
        X ^ (m + 1 - b) * qCZ m ((b : ℤ) - 1) -
        X ^ (m + 1 - b + 2) * qCZ m ((b : ℤ) - 3) := by
  induction m with
  | zero =>
    intro b hb
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases hb01 with rfl | rfl
    · constructor
      · have hset : ballotSetEnd 1 0 false (Nat.succ_pos 0) = {fun _ => false} := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hw; ext i; fin_cases i; exact hw.2.2
          · rintro rfl
            refine ⟨by simp [countTrue], ?_, rfl⟩
            intro k hk
            simp only [Bool.false_eq_true, and_false, Finset.filter_false, Finset.card_empty,
              mul_zero]
            omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_singleton]
        have hmaj : wordMaj (fun _ : Fin 1 => false) = 0 := by
          simp [wordMaj]
        rw [hmaj, pow_zero, qCZ_ofNat, qCZ_neg 0 (by omega), qC_zero_zero, sub_zero]
      · have hset : ballotSetEnd 1 0 true (Nat.succ_pos 0) = ∅ := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hw
          have hmem : (⟨0, Nat.succ_pos 0⟩ : Fin 1) ∈
              Finset.univ.filter (fun i : Fin 1 => w i = true) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hw.2.2⟩
          have hpos : 0 < countTrue w := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_empty, qCZ_neg 0 (by omega), qCZ_neg 0 (by omega)]
        simp
    · constructor
      · have hset : ballotSetEnd 1 1 false (Nat.succ_pos 0) = ∅ := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hw
          have hzero : countTrue w = 0 := by
            unfold countTrue
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _
            fin_cases i
            have hf : w ⟨0, Nat.succ_pos 0⟩ = false := hw.2.2
            exact fun ht => Bool.false_ne_true (hf.symm.trans ht)
          omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_empty, qCZ_ofNat, qCZ_neg 0 (by omega), qC_zero_succ, sub_zero]
      · have hset : ballotSetEnd 1 1 true (Nat.succ_pos 0) = {fun _ => true} := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · intro hw; ext i; fin_cases i; exact hw.2.2
          · rintro rfl
            refine ⟨by simp [countTrue], ?_, rfl⟩
            intro k hk
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
            · simp
            · have hle : (Finset.univ.filter (fun i : Fin 1 => i.val < 1 ∧ true = true)).card ≤ 1 := by
                simp
              dsimp only
              omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_singleton]
        have hmaj : wordMaj (fun _ : Fin 1 => true) = 0 := by
          simp [wordMaj]
        rw [hmaj, pow_zero]
        have h1 : qCZ 0 (((1 : ℕ) : ℤ) - 1) = 1 := by
          rw [show (((1 : ℕ) : ℤ) - 1) = ((0 : ℕ) : ℤ) by rfl, qCZ_ofNat, qC_zero_zero]
        have h2 : qCZ 0 (((1 : ℕ) : ℤ) - 3) = 0 := qCZ_neg 0 (by omega)
        rw [h1, h2]
        simp
  | succ m ih =>
    have ihB : ∀ b' : ℕ, 2 * b' ≤ m + 2 →
        ballotPoly (m + 1) b' = qCZ (m + 1) b' - qCZ (m + 1) ((b' : ℤ) - 2) := by
      intro b' hb'
      rw [ballotPoly_split (m + 1) b' (Nat.succ_pos m), (ih b' hb').1, (ih b' hb').2]
      have hL1 := qCZ_succ_left m (b' : ℤ) (by omega)
      have hL2 := qCZ_succ_left m ((b' : ℤ) - 2) (by omega)
      rw [show ((m : ℤ) + 1 - (b' : ℤ)).toNat = m + 1 - b' by omega] at hL1
      rw [show ((m : ℤ) + 1 - ((b' : ℤ) - 2)).toNat = m + 1 - b' + 2 by omega,
          show ((b' : ℤ) - 2 - 1) = (b' : ℤ) - 3 by omega] at hL2
      rw [hL1, hL2]
      ring
    intro b hb
    constructor
    · by_cases htop : 2 * b ≤ m + 2
      · rw [ballotPolyEnd_succ_false (m + 1) b (by omega), ihB b htop]
      · have hbeq : 2 * b = m + 3 := by omega
        have hset : ballotSetEnd (m + 2) b false (Nat.succ_pos (m + 1)) = ∅ := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hw
          have hlast : w (Fin.last (m + 1)) = false := by
            convert hw.2.2 using 2; ext; simp
          have hsnoc : snocB (Fin.init w) false = w := by
            rw [← hlast, snocB_init_self]
          have hcnt : countTrue (Fin.init w) = b := by
            have := countTrue_snocB (Fin.init w) false
            rw [hsnoc] at this
            simp at this
            omega
          have hbal1 := hw.2.1 (m + 1) (by omega)
          rw [← hsnoc, initial_count_snocB (Fin.init w) false (le_refl _),
              initial_count_full, hcnt] at hbal1
          omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_empty]
        have hb2 : 2 ≤ b := by omega
        have hbm : b ≤ m + 1 := by omega
        rw [qCZ_ofNat, show ((b : ℤ) - 2) = ((b - 2 : ℕ) : ℤ) by omega, qCZ_ofNat]
        have hsym := qC_symm (m + 1) b hbm
        rw [show m + 1 - b = b - 2 by omega] at hsym
        rw [hsym, sub_self]
    · cases b with
      | zero =>
        have hset : ballotSetEnd (m + 2) 0 true (Nat.succ_pos (m + 1)) = ∅ := by
          ext w
          simp only [ballotSetEnd, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          intro hw
          have hmem : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) ∈
              Finset.univ.filter (fun i : Fin (m + 2) => w i = true) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hw.2.2⟩
          have hpos : 0 < countTrue w := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
        unfold ballotPolyEnd
        rw [hset, Finset.sum_empty, qCZ_neg (m + 1) (by omega), qCZ_neg (m + 1) (by omega)]
        simp
      | succ b' =>
        rw [ballotPolyEnd_succ_true m b' hb]
        have hb' : 2 * b' ≤ m + 2 := by omega
        rw [(ih b' hb').1, (ih b' hb').2]
        have ha : m + 2 - (b' + 1) = m + 1 - b' := by omega
        have hbm : b' ≤ m + 1 := by omega
        have hR1 := qCZ_succ_right m (b' : ℤ)
        rw [Int.toNat_natCast] at hR1
        have hexp1 : (X : Polynomial ℂ) ^ (m + 1) = X ^ (m + 1 - b') * X ^ b' := by
          rw [← pow_add]; congr 1; omega
        have hz1 : ((b' + 1 : ℕ) : ℤ) - 1 = (b' : ℤ) := by omega
        have hz3 : ((b' + 1 : ℕ) : ℤ) - 3 = (b' : ℤ) - 2 := by omega
        rw [ha, hz1, hz3]
        by_cases hb2 : b' < 2
        · have hn1 : qCZ m ((b' : ℤ) - 2) = 0 := qCZ_neg m (by omega)
          have hn2 : qCZ m ((b' : ℤ) - 3) = 0 := qCZ_neg m (by omega)
          have hn3 : qCZ (m + 1) ((b' : ℤ) - 2) = 0 := qCZ_neg (m + 1) (by omega)
          rw [hn1, hn2, hn3, hR1, hexp1]
          ring
        · have hR2 := qCZ_succ_right m ((b' : ℤ) - 2)
          have htn : ((b' : ℤ) - 2).toNat = b' - 2 := by omega
          rw [htn, show ((b' : ℤ) - 2 - 1) = (b' : ℤ) - 3 by omega] at hR2
          have hexp2 : (X : Polynomial ℂ) ^ (m + 1) =
              X ^ (m + 1 - b' + 2) * X ^ (b' - 2) := by
            rw [← pow_add]; congr 1; omega
          calc
            X ^ (m + 1) * (qCZ m b' - qCZ m ((b' : ℤ) - 2)) +
                (X ^ (m + 1 - b') * qCZ m ((b' : ℤ) - 1) -
                 X ^ (m + 1 - b' + 2) * qCZ m ((b' : ℤ) - 3))
              = X ^ (m + 1 - b') * (qCZ m ((b' : ℤ) - 1) + X ^ b' * qCZ m b') -
                (X ^ (m + 1 - b' + 2) * qCZ m ((b' : ℤ) - 3) +
                 X ^ (m + 1) * qCZ m ((b' : ℤ) - 2)) := by
                  rw [mul_sub, hexp1]; ring
            _ = X ^ (m + 1 - b') * qCZ (m + 1) b' -
                X ^ (m + 1 - b' + 2) * (qCZ m ((b' : ℤ) - 3) +
                  X ^ (b' - 2) * qCZ m ((b' : ℤ) - 2)) := by
                  rw [← hR1, hexp2]; ring
            _ = X ^ (m + 1 - b') * qCZ (m + 1) b' -
                X ^ (m + 1 - b' + 2) * qCZ (m + 1) ((b' : ℤ) - 2) := by
                  rw [← hR2]

lemma ballotPoly_closed (m b : ℕ) (hm : 0 < m) (hbal : 2 * b ≤ m + 1) :
    ballotPoly m b = qCZ m b - qCZ m ((b : ℤ) - 2) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have h := ballotPolyEnd_closed m' b (by omega)
  rw [ballotPoly_split (m' + 1) b (Nat.succ_pos m'), h.1, h.2]
  have hL1 := qCZ_succ_left m' (b : ℤ) (by omega)
  have hL2 := qCZ_succ_left m' ((b : ℤ) - 2) (by omega)
  rw [show ((m' : ℤ) + 1 - (b : ℤ)).toNat = m' + 1 - b by omega] at hL1
  rw [show ((m' : ℤ) + 1 - ((b : ℤ) - 2)).toNat = m' + 1 - b + 2 by omega,
      show ((b : ℤ) - 2 - 1) = (b : ℤ) - 3 by omega] at hL2
  rw [hL1, hL2]
  ring

/-! ### Section 4: Bijection between standard tableaux and shifted ballot words -/

abbrev MyCells (n : ℕ) :=
  {p : Fin 2 × Fin (2 * n + 1) //
    (p.1.val = 0 ∧ 0 < p.2.val) ∨ (p.1.val = 1 ∧ p.2.val < n)}

def myIsStandard {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) : Prop :=
  ∀ a b : MyCells n,
    ((a.val.1 = b.val.1 ∧ a.val.2 < b.val.2) ∨
      (a.val.2 = b.val.2 ∧ a.val.1 < b.val.1)) → T a < T b

def myMajorIndex {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) : ℕ :=
  ∑ i : Fin (3 * n),
    if 0 < i.val ∧
      (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
        (T.symm i).val.1 then i.val else 0

open Classical in
noncomputable def myTabPoly (n : ℕ) : Polynomial ℂ :=
  ∑ T ∈ Finset.univ.filter myIsStandard, X ^ myMajorIndex (n := n) T

def row0Cell (n : ℕ) (j : Fin (2 * n)) : MyCells n :=
  ⟨(⟨0, by decide⟩, ⟨j.val + 1, by omega⟩), Or.inl ⟨rfl, Nat.succ_pos _⟩⟩

def row1Cell (n : ℕ) (j : Fin n) : MyCells n :=
  ⟨(⟨1, by decide⟩, ⟨j.val, by omega⟩), Or.inr ⟨rfl, j.isLt⟩⟩

def toWord {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) : Fin (3 * n) → Bool :=
  fun i => decide ((T.symm i).val.1.val = 1)

lemma toWord_eq_true {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) (i : Fin (3 * n)) :
    toWord T i = true ↔ (T.symm i).val.1.val = 1 := by
  simp [toWord]

lemma toWord_eq_false {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) (i : Fin (3 * n)) :
    toWord T i = false ↔ (T.symm i).val.1.val = 0 := by
  simp only [toWord, decide_eq_false_iff_not]
  have hlt := (T.symm i).val.1.isLt
  omega

lemma myMajorIndex_eq_wordMaj {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) :
    myMajorIndex T = wordMaj (toWord T) := by
  unfold myMajorIndex wordMaj
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : 0 < i.val
  · simp only [hi, true_and, ↓reduceIte]
    have hiff :
        (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
          (T.symm i).val.1 ↔
        toWord T ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ = false ∧
          toWord T i = true := by
      rw [Fin.lt_def, toWord_eq_false, toWord_eq_true]
      have h1 := (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1.isLt
      have h2 := (T.symm i).val.1.isLt
      omega
    by_cases h :
        (T.symm ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩).val.1 <
          (T.symm i).val.1
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  · simp only [hi, false_and, ↓reduceIte]

lemma countTrue_toWord {n : ℕ} (T : MyCells n ≃ Fin (3 * n)) :
    countTrue (toWord T) = n := by
  unfold countTrue
  have heq :
      Finset.univ.filter (fun i : Fin (3 * n) => toWord T i = true) =
        Finset.univ.image (fun j : Fin n => T (row1Cell n j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, toWord_eq_true]
    constructor
    · intro hi
      have hprop := (T.symm i).property
      rcases hprop with ⟨h0, _⟩ | ⟨_, hlt⟩
      · omega
      · refine ⟨⟨(T.symm i).val.2.val, hlt⟩, ?_⟩
        have hcell : row1Cell n ⟨(T.symm i).val.2.val, hlt⟩ = T.symm i := by
          apply Subtype.ext
          apply Prod.ext
          · apply Fin.ext; exact hi.symm
          · apply Fin.ext; rfl
        rw [hcell, T.apply_symm_apply]
    · rintro ⟨j, rfl⟩
      simp [row1Cell]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hc := T.injective h
    have hv := congrArg (fun c : MyCells n => c.val.2.val) hc
    exact Fin.ext hv

lemma card_lt_split {m : ℕ} (w : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = true)).card +
      (Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = false)).card = k := by
  have hunion :
      Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = true) ∪
      Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = false) =
      Finset.univ.filter (fun i : Fin m => i.val < k) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases w i <;> tauto
  have hdisj :
      Disjoint (Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = true))
        (Finset.univ.filter (fun i : Fin m => i.val < k ∧ w i = false)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Bool.false_ne_true (h2.2.symm.trans h1.2)
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have himg :
      Finset.univ.filter (fun i : Fin m => i.val < k) =
        Finset.univ.image (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)

lemma isBallot_toWord {n : ℕ} (hn : 0 < n) (T : MyCells n ≃ Fin (3 * n))
    (hT : myIsStandard T) : isBallot (toWord T) := by
  intro k hk
  set S₁ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ toWord T i = true)
  set S₀ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ toWord T i = false)
  have hsum : S₁.card + S₀.card = k := card_lt_split (toWord T) hk
  set i₀ : Fin (3 * n) := T (row1Cell n ⟨0, hn⟩)
  suffices hle : (S₁.erase i₀).card ≤ S₀.card by
    have her : S₁.card ≤ (S₁.erase i₀).card + 1 := by
      by_cases hmem : i₀ ∈ S₁
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega
  let f : Fin (3 * n) → Fin (3 * n) := fun i =>
    if h : 0 < (T.symm i).val.2.val then
      T ⟨(⟨0, by decide⟩, (T.symm i).val.2), Or.inl ⟨rfl, h⟩⟩
    else i
  have hmaps : ∀ i ∈ S₁.erase i₀, f i ∈ S₀ := by
    intro i hi
    rw [Finset.mem_erase] at hi
    have hne : i ≠ i₀ := hi.1
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, toWord_eq_true] at hi
    have hcolpos : 0 < (T.symm i).val.2.val := by
      by_contra h0
      have hz : (T.symm i).val.2.val = 0 := by omega
      have hc : T.symm i = row1Cell n ⟨0, hn⟩ := by
        apply Subtype.ext
        apply Prod.ext
        · apply Fin.ext; exact hi.2.2
        · apply Fin.ext; exact hz
      exact hne (by rw [← T.apply_symm_apply i, hc])
    have hfi : f i = T ⟨(⟨0, by decide⟩, (T.symm i).val.2), Or.inl ⟨rfl, hcolpos⟩⟩ :=
      dif_pos hcolpos
    rw [hfi]
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, toWord_eq_false]
    constructor
    · have hlt : T ⟨(⟨0, by decide⟩, (T.symm i).val.2), Or.inl ⟨rfl, hcolpos⟩⟩ <
          T (T.symm i) := by
        apply hT
        right
        refine ⟨rfl, ?_⟩
        rw [Fin.lt_def]
        show (0 : ℕ) < (T.symm i).val.1.val
        omega
      rw [T.apply_symm_apply] at hlt
      exact lt_trans hlt hi.2.1
    · simp
  have hinj : Set.InjOn f (S₁.erase i₀ : Set (Fin (3 * n))) := by
    intro i₁ hi₁ i₂ hi₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_erase, S₁, Finset.mem_filter, Finset.mem_univ,
      true_and, toWord_eq_true] at hi₁ hi₂
    have hpos1 : 0 < (T.symm i₁).val.2.val := by
      by_contra h0
      have hz : (T.symm i₁).val.2.val = 0 := by omega
      have hc : T.symm i₁ = row1Cell n ⟨0, hn⟩ := by
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; exact hi₁.2.2
        · apply Fin.ext; exact hz
      exact hi₁.1 (by rw [← T.apply_symm_apply i₁, hc])
    have hpos2 : 0 < (T.symm i₂).val.2.val := by
      by_contra h0
      have hz : (T.symm i₂).val.2.val = 0 := by omega
      have hc : T.symm i₂ = row1Cell n ⟨0, hn⟩ := by
        apply Subtype.ext; apply Prod.ext
        · apply Fin.ext; exact hi₂.2.2
        · apply Fin.ext; exact hz
      exact hi₂.1 (by rw [← T.apply_symm_apply i₂, hc])
    simp only [f, dif_pos hpos1, dif_pos hpos2] at hfeq
    have hceq := T.injective hfeq
    have hcol : (T.symm i₁).val.2 = (T.symm i₂).val.2 := by
      simpa using congrArg (fun c : MyCells n => c.val.2) hceq
    have hrow : (T.symm i₁).val.1 = (T.symm i₂).val.1 := by
      apply Fin.ext; rw [hi₁.2.2, hi₂.2.2]
    have hcell : T.symm i₁ = T.symm i₂ := Subtype.ext (Prod.ext hrow hcol)
    exact T.symm.injective hcell
  exact Finset.card_le_card_of_injOn f hmaps hinj

lemma strictMono_eq_of_image_eq {k m : ℕ} {f g : Fin k → Fin m}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have hcardf : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have h1 : f = (Finset.univ.image f).orderEmbOfFin hcardf := by
    refine Finset.orderEmbOfFin_unique hcardf (fun j => ?_) hf
    exact Finset.mem_image_of_mem f (Finset.mem_univ j)
  have h2 : g = (Finset.univ.image f).orderEmbOfFin hcardf := by
    refine Finset.orderEmbOfFin_unique hcardf (fun j => ?_) hg
    rw [him]
    exact Finset.mem_image_of_mem g (Finset.mem_univ j)
  exact h1.trans h2.symm

lemma toWord_inj {n : ℕ} {T₁ T₂ : MyCells n ≃ Fin (3 * n)}
    (h1 : myIsStandard T₁) (h2 : myIsStandard T₂)
    (hw : toWord T₁ = toWord T₂) : T₁ = T₂ := by
  have hmono0 : ∀ (T : MyCells n ≃ Fin (3 * n)), myIsStandard T →
      StrictMono (fun j : Fin (2 * n) => T (row0Cell n j)) := by
    intro T hT j₁ j₂ hj
    apply hT; left
    refine ⟨rfl, ?_⟩
    rw [Fin.lt_def] at hj ⊢
    dsimp [row0Cell]
    omega
  have hmono1 : ∀ (T : MyCells n ≃ Fin (3 * n)), myIsStandard T →
      StrictMono (fun j : Fin n => T (row1Cell n j)) := by
    intro T hT j₁ j₂ hj
    apply hT; left
    refine ⟨rfl, ?_⟩
    rw [Fin.lt_def] at hj ⊢
    exact hj
  have him0 : ∀ (T : MyCells n ≃ Fin (3 * n)),
      Finset.univ.image (fun j : Fin (2 * n) => T (row0Cell n j)) =
        Finset.univ.filter (fun i : Fin (3 * n) => toWord T i = false) := by
    intro T; ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, toWord_eq_false]
    constructor
    · rintro ⟨j, rfl⟩; simp [row0Cell]
    · intro hi
      rcases (T.symm i).property with ⟨_, hpos⟩ | ⟨h1, _⟩
      · refine ⟨⟨(T.symm i).val.2.val - 1, by have := (T.symm i).val.2.isLt; omega⟩, ?_⟩
        have hcell : row0Cell n ⟨(T.symm i).val.2.val - 1, by have := (T.symm i).val.2.isLt; omega⟩ =
            T.symm i := by
          apply Subtype.ext; apply Prod.ext
          · apply Fin.ext; exact hi.symm
          · apply Fin.ext; simp [row0Cell]; omega
        rw [hcell, T.apply_symm_apply]
      · omega
  have him1 : ∀ (T : MyCells n ≃ Fin (3 * n)),
      Finset.univ.image (fun j : Fin n => T (row1Cell n j)) =
        Finset.univ.filter (fun i : Fin (3 * n) => toWord T i = true) := by
    intro T; ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, toWord_eq_true]
    constructor
    · rintro ⟨j, rfl⟩; simp [row1Cell]
    · intro hi
      rcases (T.symm i).property with ⟨h0, _⟩ | ⟨_, hlt⟩
      · omega
      · refine ⟨⟨(T.symm i).val.2.val, hlt⟩, ?_⟩
        have hcell : row1Cell n ⟨(T.symm i).val.2.val, hlt⟩ = T.symm i := by
          apply Subtype.ext; apply Prod.ext
          · apply Fin.ext; exact hi.symm
          · apply Fin.ext; rfl
        rw [hcell, T.apply_symm_apply]
  have heq0 := strictMono_eq_of_image_eq (hmono0 T₁ h1) (hmono0 T₂ h2) (by rw [him0, him0, hw])
  have heq1 := strictMono_eq_of_image_eq (hmono1 T₁ h1) (hmono1 T₂ h2) (by rw [him1, him1, hw])
  refine Equiv.ext (fun c => ?_)
  rcases c.property with ⟨h0, hpos⟩ | ⟨h1', hlt⟩
  · have hc : c = row0Cell n ⟨c.val.2.val - 1, by have := c.val.2.isLt; omega⟩ := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; exact h0
      · apply Fin.ext; simp [row0Cell]; omega
    rw [hc]
    exact congrFun heq0 ⟨c.val.2.val - 1, by have := c.val.2.isLt; omega⟩
  · have hc : c = row1Cell n ⟨c.val.2.val, hlt⟩ := by
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; exact h1'
      · apply Fin.ext; rfl
    rw [hc]
    exact congrFun heq1 ⟨c.val.2.val, hlt⟩

lemma toWord_surj {n : ℕ} (w : Fin (3 * n) → Bool)
    (hcnt : countTrue w = n) (hbal : isBallot w) :
    ∃ T : MyCells n ≃ Fin (3 * n), myIsStandard T ∧ toWord T = w := by
  set S₁ := Finset.univ.filter (fun i : Fin (3 * n) => w i = true)
  set S₀ := Finset.univ.filter (fun i : Fin (3 * n) => w i = false)
  have hcard1 : S₁.card = n := hcnt
  have hcard0 : S₀.card = 2 * n := by
    have hsplit := card_lt_split w (le_refl (3 * n))
    have h1 : Finset.univ.filter (fun i : Fin (3 * n) => i.val < 3 * n ∧ w i = true) = S₁ := by
      ext i; simp [S₁]
    have h0 : Finset.univ.filter (fun i : Fin (3 * n) => i.val < 3 * n ∧ w i = false) = S₀ := by
      ext i; simp [S₀]
    rw [h1, h0, hcard1] at hsplit
    omega
  let e₀ : Fin (2 * n) ↪o Fin (3 * n) := S₀.orderEmbOfFin hcard0
  let e₁ : Fin n ↪o Fin (3 * n) := S₁.orderEmbOfFin hcard1
  have he0_mem : ∀ j : Fin (2 * n), w (e₀ j) = false := by
    intro j
    have hm := S₀.orderEmbOfFin_mem hcard0 j
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  have he1_mem : ∀ j : Fin n, w (e₁ j) = true := by
    intro j
    have hm := S₁.orderEmbOfFin_mem hcard1 j
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  let f : MyCells n → Fin (3 * n) := fun c =>
    if h0 : c.val.1.val = 0 then
      e₀ ⟨c.val.2.val - 1, by
        rcases c.property with ⟨_, hpos⟩ | ⟨h1, _⟩
        · have := c.val.2.isLt; omega
        · omega⟩
    else
      e₁ ⟨c.val.2.val, by
        rcases c.property with ⟨h0', _⟩ | ⟨_, hlt⟩
        · exact absurd h0' h0
        · exact hlt⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    by_cases h1 : c₁.val.1.val = 0 <;> by_cases h2 : c₂.val.1.val = 0
    · simp only [f, dif_pos h1, dif_pos h2] at heq
      have hidx := congrArg Fin.val (e₀.injective heq)
      rcases c₁.property with ⟨_, hp1⟩ | ⟨h1', _⟩
      · rcases c₂.property with ⟨_, hp2⟩ | ⟨h2', _⟩
        · apply Subtype.ext; apply Prod.ext
          · apply Fin.ext; omega
          · apply Fin.ext; dsimp at hidx; omega
        · omega
      · omega
    · simp only [f, dif_pos h1, dif_neg h2] at heq
      have hfalse := he0_mem ⟨c₁.val.2.val - 1, by
        rcases c₁.property with ⟨_, hp1⟩ | ⟨h1', _⟩
        · have := c₁.val.2.isLt; omega
        · omega⟩
      have htrue := he1_mem ⟨c₂.val.2.val, by
        rcases c₂.property with ⟨h2', _⟩ | ⟨_, hlt2⟩
        · exact absurd h2' h2
        · exact hlt2⟩
      rw [heq, htrue] at hfalse
      exact absurd hfalse.symm Bool.false_ne_true
    · simp only [f, dif_neg h1, dif_pos h2] at heq
      have htrue := he1_mem ⟨c₁.val.2.val, by
        rcases c₁.property with ⟨h1', _⟩ | ⟨_, hlt1⟩
        · exact absurd h1' h1
        · exact hlt1⟩
      have hfalse := he0_mem ⟨c₂.val.2.val - 1, by
        rcases c₂.property with ⟨_, hp2⟩ | ⟨h2', _⟩
        · have := c₂.val.2.isLt; omega
        · omega⟩
      rw [heq, hfalse] at htrue
      exact absurd htrue Bool.false_ne_true
    · simp only [f, dif_neg h1, dif_neg h2] at heq
      have hidx := congrArg Fin.val (e₁.injective heq)
      have hr1 : c₁.val.1.val = 1 := by have := c₁.val.1.isLt; omega
      have hr2 : c₂.val.1.val = 1 := by have := c₂.val.1.isLt; omega
      apply Subtype.ext; apply Prod.ext
      · apply Fin.ext; omega
      · apply Fin.ext; exact hidx
  have hf_surj : Function.Surjective f := by
    intro i
    cases hwi : w i with
    | false =>
      have hi : i ∈ (S₀ : Set (Fin (3 * n))) := by
        simp [S₀, hwi]
      rw [← Finset.range_orderEmbOfFin S₀ hcard0] at hi
      rcases hi with ⟨j, hj⟩
      refine ⟨row0Cell n j, ?_⟩
      simp only [f, row0Cell, ↓reduceDIte, Nat.add_sub_cancel]
      exact hj
    | true =>
      have hi : i ∈ (S₁ : Set (Fin (3 * n))) := by
        simp [S₁, hwi]
      rw [← Finset.range_orderEmbOfFin S₁ hcard1] at hi
      rcases hi with ⟨j, hj⟩
      refine ⟨row1Cell n j, ?_⟩
      simp only [f, row1Cell, Nat.one_ne_zero, ↓reduceDIte]
      exact hj
  let T : MyCells n ≃ Fin (3 * n) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hT_row0 : ∀ j : Fin (2 * n), T (row0Cell n j) = e₀ j := by
    intro j
    show f (row0Cell n j) = e₀ j
    simp [f, row0Cell]
  have hT_row1 : ∀ j : Fin n, T (row1Cell n j) = e₁ j := by
    intro j
    show f (row1Cell n j) = e₁ j
    simp [f, row1Cell]
  refine ⟨T, ?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨hr, hc⟩ | ⟨hc, hr⟩
    · by_cases ha0 : a.val.1.val = 0
      · have hb0 : b.val.1.val = 0 := by rw [← hr]; exact ha0
        show f a < f b
        simp only [f, dif_pos ha0, dif_pos hb0]
        apply e₀.strictMono
        rcases a.property with ⟨_, hpa⟩ | ⟨ha1, _⟩
        · rcases b.property with ⟨_, hpb⟩ | ⟨hb1, _⟩
          · rw [Fin.lt_def] at hc ⊢; dsimp; omega
          · omega
        · omega
      · have hb0 : b.val.1.val ≠ 0 := by rw [← hr]; exact ha0
        show f a < f b
        simp only [f, dif_neg ha0, dif_neg hb0]
        apply e₁.strictMono
        rw [Fin.lt_def] at hc ⊢
        exact hc
    · have ha0 : a.val.1.val = 0 := by
        rw [Fin.lt_def] at hr; have := b.val.1.isLt; omega
      have hb1 : b.val.1.val = 1 := by
        rw [Fin.lt_def] at hr; have := b.val.1.isLt; omega
      have hb0 : b.val.1.val ≠ 0 := by omega
      show f a < f b
      simp only [f, dif_pos ha0, dif_neg hb0]
      set col := a.val.2.val
      have hcol_b : b.val.2.val = col := congrArg Fin.val hc.symm
      have hcol_pos : 0 < col := by
        rcases a.property with ⟨_, hp⟩ | ⟨h1, _⟩
        · exact hp
        · omega
      have hcol_lt : col < n := by
        rcases b.property with ⟨h0, _⟩ | ⟨_, hlt⟩
        · omega
        · omega
      set j₀ : Fin (2 * n) := ⟨col - 1, by omega⟩
      set j₁ : Fin n := ⟨col, hcol_lt⟩
      have hjeq : (⟨b.val.2.val, by
          rcases b.property with ⟨h0', _⟩ | ⟨_, hlt⟩
          · exact absurd h0' hb0
          · exact hlt⟩ : Fin n) = j₁ := Fin.ext hcol_b
      rw [hjeq]
      change e₀ j₀ < e₁ j₁
      by_contra hle
      have hge : e₁ j₁ ≤ e₀ j₀ := not_lt.mp hle
      set k := (e₁ j₁).val + 1
      have hk : k ≤ 3 * n := (e₁ j₁).isLt
      set P₁ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ w i = true)
      set P₀ := Finset.univ.filter (fun i : Fin (3 * n) => i.val < k ∧ w i = false)
      have hsum : P₁.card + P₀.card = k := card_lt_split w hk
      have hP1 : col + 1 ≤ P₁.card := by
        have hsub : Finset.univ.image (fun t : Fin (col + 1) =>
            e₁ ⟨t.val, by omega⟩) ⊆ P₁ := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
          simp only [P₁, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, he1_mem _⟩
          have hmon : e₁ ⟨t.val, by omega⟩ ≤ e₁ j₁ :=
            e₁.monotone (by rw [Fin.le_def]; dsimp [j₁]; omega)
          exact Nat.lt_succ_of_le hmon
        have hcard_img :
            (Finset.univ.image (fun t : Fin (col + 1) => e₁ ⟨t.val, by omega⟩)).card =
              col + 1 := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro t₁ t₂ h
            exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) (e₁.injective h))
        calc
          col + 1 = (Finset.univ.image (fun t : Fin (col + 1) => e₁ ⟨t.val, by omega⟩)).card :=
            hcard_img.symm
          _ ≤ P₁.card := Finset.card_le_card hsub
      have hP0 : P₀.card ≤ col - 1 := by
        have hsub : P₀ ⊆ Finset.univ.image (fun t : Fin (col - 1) =>
            e₀ ⟨t.val, by omega⟩) := by
          intro x hx
          simp only [P₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxS0 : x ∈ (S₀ : Set (Fin (3 * n))) := by simp [S₀, hx.2]
          rw [← Finset.range_orderEmbOfFin S₀ hcard0] at hxS0
          rcases hxS0 with ⟨j, rfl⟩
          have hjlt : j.val < col - 1 := by
            by_contra hnot
            have hjge : j₀ ≤ j := by rw [Fin.le_def]; dsimp [j₀]; omega
            have hege : e₁ j₁ ≤ e₀ j := le_trans hge (e₀.monotone hjge)
            have hne : e₁ j₁ ≠ e₀ j := by
              intro heq
              have ht := he1_mem j₁
              rw [heq, he0_mem j] at ht
              exact Bool.false_ne_true ht
            have helt : e₁ j₁ < e₀ j := lt_of_le_of_ne hege hne
            have hkle : k ≤ (e₀ j).val := helt
            have hxlt : (e₀ j).val < k := hx.1
            omega
          exact Finset.mem_image.mpr ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, by congr⟩
        calc
          P₀.card ≤ (Finset.univ.image (fun t : Fin (col - 1) => e₀ ⟨t.val, by omega⟩)).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin (col - 1))).card := Finset.card_image_le
          _ = col - 1 := Finset.card_fin _
      have hbal_k := hbal k hk
      change 2 * P₁.card ≤ k + 1 at hbal_k
      omega
  · funext i
    cases hwi : w i with
    | false =>
      have hi : i ∈ (S₀ : Set (Fin (3 * n))) := by simp [S₀, hwi]
      rw [← Finset.range_orderEmbOfFin S₀ hcard0] at hi
      rcases hi with ⟨j, rfl⟩
      rw [toWord_eq_false, ← hT_row0 j, T.symm_apply_apply]
      rfl
    | true =>
      have hi : i ∈ (S₁ : Set (Fin (3 * n))) := by simp [S₁, hwi]
      rw [← Finset.range_orderEmbOfFin S₁ hcard1] at hi
      rcases hi with ⟨j, rfl⟩
      rw [toWord_eq_true, ← hT_row1 j, T.symm_apply_apply]
      rfl

lemma myTabPoly_eq_ballotPoly (n : ℕ) (hn : 0 < n) :
    myTabPoly n = ballotPoly (3 * n) n := by
  unfold myTabPoly ballotPoly
  refine Finset.sum_bij (fun T _ => toWord T) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ballotSet] at hT ⊢
    exact ⟨countTrue_toWord T, isBallot_toWord hn T hT⟩
  · intro T₁ h1 T₂ h2 hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact toWord_inj h1 h2 hw
  · intro w hw
    simp only [ballotSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases toWord_surj w hw.1 hw.2 with ⟨T, hT, rfl⟩
    exact ⟨T, hT, rfl⟩
  · intro T _
    rw [myMajorIndex_eq_wordMaj]

/-! ### Section 5: Bridge to the statement in `OMA.S_mo_424601` -/

lemma main_bridge
    (qI' : ℕ → Polynomial ℂ)
    (qC' : ℕ → ℕ → Polynomial ℂ)
    (T' : ℕ → Polynomial ℂ)
    (hqI : ∀ m, qI' m = qI m)
    (hqC00 : qC' 0 0 = 1)
    (hqC0s : ∀ k, qC' 0 (k + 1) = 0)
    (hqCs0 : ∀ n, qC' (n + 1) 0 = 1)
    (hqCss : ∀ n k, qC' (n + 1) (k + 1) = qC' n (k + 1) + X ^ (n - k) * qC' n k)
    (hT : ∀ n, T' n = myTabPoly n) :
    ∀ n : ℕ, 0 < n →
      ∃ forest : Polynomial ℂ,
        qI' (2 * n + 2) * forest = qI' (n + 2) * qC' (3 * n + 1) n ∧
        ∀ z : ℂ, (z ^ n = 1 ∨ z ^ (n + 2) = 1) →
          (T' n).eval z = forest.eval z := by
  have hqC : ∀ n k, qC' n k = qC n k := by
    intro n
    induction n with
    | zero =>
      intro k; cases k with
      | zero => exact hqC00
      | succ k => exact hqC0s k
    | succ n ih =>
      intro k; cases k with
      | zero => exact hqCs0 n
      | succ k => rw [hqCss, ih, ih]; rfl
  intro n hn
  refine ⟨forestPoly n, ?_, ?_⟩
  · rw [hqI, hqI, hqC]
    exact qI_mul_forest n hn
  · intro z hz
    rw [hT, myTabPoly_eq_ballotPoly n hn, ballotPoly_closed (3 * n) n (by omega) (by omega)]
    exact eval_target_eq_forest n hn z hz

end OMA.P_mo_424601

theorem OMA.solution : type_of% @OMA.S_mo_424601.main :=
  OMA.P_mo_424601.main_bridge _ _ _
    (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
