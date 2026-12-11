import OMAStatements.S_arxiv_2303_04446
import Mathlib

-- Credit: @Oceanswave
/-! Refutation of `arxiv-2303.04446`: the unstable reaction-diffusion system `z_t = z_{xx} + 20 z`
on `[0, 1]` with `z(0) = z(1) = 0` and decoupled stable ODE `x_t = -x` has the growing eigenmode
`z(t) = sin (π t)` with growth rate `20 - π² > 0`, yet `Feasible S n` holds for every polynomial
truncation order `n` via an explicit symmetric positive-definite bilinear form built from boundary
evaluations of even derivatives with concave power-of-2 weights. -/

namespace OMA.P_arxiv_2303_04446

open Polynomial OMA.S_arxiv_2303_04446

def S0 : System where
  diffusion := 1
  reaction := 20
  length := 1
  sensor := 0
  a := -1
  b := 0
  c := 0

theorem growingMode_S0 : GrowingMode S0 := by
  let z : ℝ → ℝ := fun t => Real.sin (Real.pi * t)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hz1 : deriv z = fun t => Real.pi * Real.cos (Real.pi * t) := by
    funext t
    have h1 : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt z (Real.cos (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sin (Real.pi * t)).comp t h1
    rw [h2.deriv]
    ring
  have hz2 : deriv (deriv z) = fun t => -(Real.pi ^ 2) * Real.sin (Real.pi * t) := by
    rw [hz1]
    funext t
    have h1 : HasDerivAt (fun u : ℝ => Real.pi * u) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have h2 : HasDerivAt (fun u : ℝ => Real.cos (Real.pi * u))
        (-Real.sin (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cos (Real.pi * t)).comp t h1
    have h3 : HasDerivAt (fun u : ℝ => Real.pi * Real.cos (Real.pi * u))
        (Real.pi * (-Real.sin (Real.pi * t) * Real.pi)) t := h2.const_mul Real.pi
    rw [h3.deriv]
    ring
  refine ⟨20 - Real.pi ^ 2, 0, z, by nlinarith,
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), ?_, ?_, ?_, ?_, ?_⟩
  · right
    refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by dsimp [S0]; norm_num⟩, ?_⟩
    show Real.sin (Real.pi * (1 / 2)) ≠ 0
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · simp [z, S0]
  · simp [z, S0]
  · simp [S0]
  · intro t _
    rw [hz2]
    simp only [z, S0]
    ring

noncomputable def L0 (j : ℕ) (p : Polynomial ℝ) : ℝ := (derivative^[2 * j] p).eval 0
noncomputable def L1 (j : ℕ) (p : Polynomial ℝ) : ℝ := (derivative^[2 * j] p).eval 1

theorem iterDeriv_add (k : ℕ) (p q : Polynomial ℝ) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, derivative_add]
    exact ih _ _

theorem iterDeriv_smul (k : ℕ) (r : ℝ) (p : Polynomial ℝ) :
    derivative^[k] (r • p) = r • derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, derivative_smul]
    exact ih _

theorem L0_add (j : ℕ) (p q : Polynomial ℝ) : L0 j (p + q) = L0 j p + L0 j q := by
  simp only [L0, iterDeriv_add, eval_add]

theorem L0_smul (j : ℕ) (r : ℝ) (p : Polynomial ℝ) : L0 j (r • p) = r * L0 j p := by
  simp only [L0, iterDeriv_smul, eval_smul, smul_eq_mul]

theorem L1_add (j : ℕ) (p q : Polynomial ℝ) : L1 j (p + q) = L1 j p + L1 j q := by
  simp only [L1, iterDeriv_add, eval_add]

theorem L1_smul (j : ℕ) (r : ℝ) (p : Polynomial ℝ) : L1 j (r • p) = r * L1 j p := by
  simp only [L1, iterDeriv_smul, eval_smul, smul_eq_mul]

theorem L0_deriv2 (j : ℕ) (p : Polynomial ℝ) :
    L0 j (derivative (derivative p)) = L0 (j + 1) p := by
  simp only [L0, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Function.iterate_succ_apply]

theorem L1_deriv2 (j : ℕ) (p : Polynomial ℝ) :
    L1 j (derivative (derivative p)) = L1 (j + 1) p := by
  simp only [L1, show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Function.iterate_succ_apply]

theorem poly_eq_zero_of_natDegree_le_one {p : Polynomial ℝ} (hdeg : p.natDegree ≤ 1)
    (h0 : p.eval 0 = 0) (h1 : p.eval 1 = 0) : p = 0 := by
  have hp := eq_X_add_C_of_natDegree_le_one hdeg
  rw [hp] at h0 h1 ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add, mul_one] at h0 h1
  rw [h0, add_zero] at h1
  rw [h0, h1]
  simp

theorem natDegree_le_one_of_deriv2_eq_zero {p : Polynomial ℝ}
    (h : derivative (derivative p) = 0) : p.natDegree ≤ 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  let m : ℕ := N - 2
  have hm : m + 1 + 1 = N := by omega
  have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff m) h
  rw [coeff_zero, coeff_derivative, coeff_derivative] at hcoeff
  have hne1 : ((m : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have hne2 : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  rcases mul_eq_zero.mp hcoeff with h1 | h2
  · rcases mul_eq_zero.mp h1 with hc | hn
    · rwa [hm] at hc
    · exact absurd hn hne2
  · exact absurd h2 hne1

theorem poly_eq_zero_of_L_zero :
    ∀ (d : ℕ) (p : Polynomial ℝ), p.natDegree ≤ d →
      (∀ j : ℕ, L0 j p = 0 ∧ L1 j p = 0) → p = 0
  | 0, p, hdeg, h => poly_eq_zero_of_natDegree_le_one (by omega) (h 0).1 (h 0).2
  | 1, p, hdeg, h => poly_eq_zero_of_natDegree_le_one hdeg (h 0).1 (h 0).2
  | d + 2, p, hdeg, h => by
      have hd2 : (derivative (derivative p)).natDegree ≤ d := by
        have h1 := natDegree_derivative_le p
        have h2 := natDegree_derivative_le (derivative p)
        omega
      have hz2 : derivative (derivative p) = 0 :=
        poly_eq_zero_of_L_zero d (derivative (derivative p)) hd2 fun j =>
          ⟨by rw [L0_deriv2]; exact (h (j + 1)).1, by rw [L1_deriv2]; exact (h (j + 1)).2⟩
      exact poly_eq_zero_of_natDegree_le_one (natDegree_le_one_of_deriv2_eq_zero hz2)
        (h 0).1 (h 0).2

theorem L_zero_of_ge {n j : ℕ} {p : degreeLT ℝ n} (hj : n ≤ j) :
    L0 j (p : Polynomial ℝ) = 0 ∧ L1 j (p : Polynomial ℝ) = 0 := by
  have hlt : (p : Polynomial ℝ).degree < ((2 * j : ℕ) : WithBot ℕ) :=
    (mem_degreeLT.mp p.property).trans_le (by exact_mod_cast (show n ≤ 2 * j by omega))
  have hz : derivative^[2 * j] (p : Polynomial ℝ) = 0 :=
    iterate_derivative_eq_zero_of_degree_lt hlt
  exact ⟨by simp [L0, hz], by simp [L1, hz]⟩

def expK (n : ℕ) : ℤ := 32 * (n : ℤ) + 100
def expC (n j : ℕ) : ℤ := 16 * (j : ℤ) ^ 2 - 2 * expK n * (j : ℤ)
def expD (n j : ℕ) : ℤ :=
  16 * (j : ℤ) ^ 2 + 16 * (j : ℤ) + 4 - 2 * expK n * (j : ℤ) - expK n

noncomputable def wtC (n j : ℕ) : ℝ := (2 : ℝ) ^ expC n j
noncomputable def wtD (n j : ℕ) : ℝ := (2 : ℝ) ^ expD n j

theorem wtC_pos (n j : ℕ) : 0 < wtC n j := zpow_pos (by norm_num) _
theorem wtD_pos (n j : ℕ) : 0 < wtD n j := zpow_pos (by norm_num) _

theorem wtD_sq_le_wtC (n j : ℕ) :
    (2 * wtD n j) ^ 2 ≤ 4 * ((1 / 4) * wtC n j) * ((1 / 4) * wtC n (j + 1)) := by
  have h16 : (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) := by norm_num
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : expD n j + expD n j ≤ -4 + expC n j + expC n (j + 1) := by
    have hdiff : (-4 + expC n j + expC n (j + 1)) - (expD n j + expD n j) = 4 := by
      simp only [expC, expD, Nat.cast_add, Nat.cast_one]
      ring
    omega
  have hle : (2 : ℝ) ^ (expD n j + expD n j) ≤
      (2 : ℝ) ^ (-4 + expC n j + expC n (j + 1)) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  rw [zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2, ← h16] at hle
  have hle' : wtD n j * wtD n j ≤ (1 / 16 : ℝ) * wtC n j * wtC n (j + 1) := hle
  rw [show (2 * wtD n j) ^ 2 = 4 * (wtD n j * wtD n j) by ring,
    show 4 * ((1 / 4) * wtC n j) * ((1 / 4) * wtC n (j + 1)) =
      4 * ((1 / 16 : ℝ) * wtC n j * wtC n (j + 1)) by ring]
  linarith

theorem twenty_wtC_le_wtD {n k : ℕ} (hk : k < n - 1) :
    20 * wtC n (k + 1) ≤ (1 / 8) * wtD n k := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : (8 : ℤ) + expC n (k + 1) ≤ expD n k := by
    have hdiff : expD n k - ((8 : ℤ) + expC n (k + 1)) = 32 * (n : ℤ) - 16 * (k : ℤ) + 80 := by
      simp only [expC, expD, expK, Nat.cast_add, Nat.cast_one]
      ring
    omega
  have hle : (2 : ℝ) ^ ((8 : ℤ) + expC n (k + 1)) ≤ (2 : ℝ) ^ expD n k :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  rw [zpow_add₀ h2] at hle
  have h256 : (2 : ℝ) ^ (8 : ℤ) = 256 := by norm_num
  rw [h256] at hle
  have hc : 0 < wtC n (k + 1) := wtC_pos n (k + 1)
  have hle' : 256 * wtC n (k + 1) ≤ wtD n k := hle
  linarith

theorem wtC_sq_le_wtD (n k : ℕ) :
    wtC n (k + 1) ^ 2 ≤ 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 1)) := by
  have h64 : (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℤ) := by norm_num
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : expC n (k + 1) + expC n (k + 1) ≤ -6 + expD n k + expD n (k + 1) := by
    have hdiff : (-6 + expD n k + expD n (k + 1)) - (expC n (k + 1) + expC n (k + 1)) = 2 := by
      simp only [expC, expD, Nat.cast_add, Nat.cast_one]
      ring
    omega
  have hle : (2 : ℝ) ^ (expC n (k + 1) + expC n (k + 1)) ≤
      (2 : ℝ) ^ (-6 + expD n k + expD n (k + 1)) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  rw [zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2, ← h64] at hle
  have hle' : wtC n (k + 1) * wtC n (k + 1) ≤ (1 / 64 : ℝ) * wtD n k * wtD n (k + 1) := hle
  rw [sq, show 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 1)) =
      (1 / 64 : ℝ) * wtD n k * wtD n (k + 1) by ring]
  exact hle'

theorem forty_wtD_sq_le_wtD {n k : ℕ} (hk : k < n - 2) :
    (-40 * wtD n (k + 1)) ^ 2 ≤ 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 1)) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : (17 : ℤ) + expD n (k + 1) ≤ expD n k := by
    have hdiff : expD n k - ((17 : ℤ) + expD n (k + 1)) = 64 * (n : ℤ) - 32 * (k : ℤ) + 151 := by
      simp only [expD, expK, Nat.cast_add, Nat.cast_one]
      ring
    omega
  have hle : (2 : ℝ) ^ ((17 : ℤ) + expD n (k + 1)) ≤ (2 : ℝ) ^ expD n k :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  rw [zpow_add₀ h2] at hle
  have hpow : (2 : ℝ) ^ (17 : ℤ) = 131072 := by norm_num
  rw [hpow] at hle
  have hd1 : 0 < wtD n (k + 1) := wtD_pos n (k + 1)
  have hle' : 131072 * wtD n (k + 1) ≤ wtD n k := hle
  have hmul : 102400 * wtD n (k + 1) ≤ wtD n k := by linarith
  have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hd1)
  rw [show (-40 * wtD n (k + 1)) ^ 2 = (1 / 64 : ℝ) * (102400 * wtD n (k + 1) * wtD n (k + 1)) by
      ring,
    show 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 1)) =
      (1 / 64 : ℝ) * (wtD n k * wtD n (k + 1)) by ring]
  linarith

theorem wtD_step2_sq_le_wtD (n k : ℕ) :
    (-wtD n (k + 1)) ^ 2 ≤ 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 2)) := by
  have h64 : (1 / 64 : ℝ) = (2 : ℝ) ^ (-6 : ℤ) := by norm_num
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : expD n (k + 1) + expD n (k + 1) ≤ -6 + expD n k + expD n (k + 2) := by
    have hdiff : (-6 + expD n k + expD n (k + 2)) - (expD n (k + 1) + expD n (k + 1)) = 26 := by
      simp only [expD, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    omega
  have hle : (2 : ℝ) ^ (expD n (k + 1) + expD n (k + 1)) ≤
      (2 : ℝ) ^ (-6 + expD n k + expD n (k + 2)) :=
    zpow_le_zpow_right₀ (by norm_num) hexp
  rw [zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2, ← h64] at hle
  have hle' : wtD n (k + 1) * wtD n (k + 1) ≤ (1 / 64 : ℝ) * wtD n k * wtD n (k + 2) := hle
  rw [show (-wtD n (k + 1)) ^ 2 = wtD n (k + 1) * wtD n (k + 1) by ring,
    show 4 * ((1 / 16) * wtD n k) * ((1 / 16) * wtD n (k + 2)) =
      (1 / 64 : ℝ) * wtD n k * wtD n (k + 2) by ring]
  exact hle'

theorem amgm_bound {a b c x y : ℝ} (ha : 0 < a) (h : c ^ 2 ≤ 4 * a * b) :
    c * x * y ≤ a * x ^ 2 + b * y ^ 2 := by
  have h1 : 0 ≤ (2 * a * x - c * y) ^ 2 + (4 * a * b - c ^ 2) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  have h2 : 0 ≤ 4 * a * (a * x ^ 2 + b * y ^ 2 - c * x * y) := by
    rw [show 4 * a * (a * x ^ 2 + b * y ^ 2 - c * x * y) =
      (2 * a * x - c * y) ^ 2 + (4 * a * b - c ^ 2) * y ^ 2 by ring]
    exact h1
  have h3 : 0 ≤ a * x ^ 2 + b * y ^ 2 - c * x * y :=
    nonneg_of_mul_nonneg_right h2 (by linarith)
  linarith

theorem sum_range_shift_le {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) {m d n : ℕ}
    (h : ∀ k < m, k + d < n) :
    ∑ k ∈ Finset.range m, f (k + d) ≤ ∑ k ∈ Finset.range n, f k := by
  have hinj : Set.InjOn (· + d) (Finset.range m : Set ℕ) :=
    fun _ _ _ _ hab => Nat.add_right_cancel hab
  have hsub : (Finset.range m).image (· + d) ⊆ Finset.range n := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (h k (Finset.mem_range.mp hk))
  calc ∑ k ∈ Finset.range m, f (k + d)
      = ∑ x ∈ (Finset.range m).image (· + d), f x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ Finset.range n, f x := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf x

theorem sum_range_shift_zero {f : ℕ → ℝ} (h0 : f 0 = 0) (m : ℕ) :
    ∑ j ∈ Finset.range m, f j = ∑ k ∈ Finset.range (m - 1), f (k + 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ', h0, add_zero]
    rfl

theorem sum_range_drop_last {f : ℕ → ℝ} {m : ℕ} (h : ∀ k, m - 1 ≤ k → f k = 0) :
    ∑ j ∈ Finset.range m, f j = ∑ j ∈ Finset.range (m - 1), f j := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, h m (by omega), add_zero]
    rfl

noncomputable def B1 (n : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, wtC n j * (u j * v j)) -
  (∑ j ∈ Finset.range (n - 1), wtD n j * (u j * v (j + 1) + u (j + 1) * v j))

theorem B1_pos_bound (n : ℕ) (u : ℕ → ℝ) :
    (1 / 2) * ∑ j ∈ Finset.range n, wtC n j * u j ^ 2 ≤ B1 n u u := by
  unfold B1
  have hterm : ∀ j ∈ Finset.range (n - 1),
      wtD n j * (u j * u (j + 1) + u (j + 1) * u j) ≤
        (1 / 4) * (wtC n j * u j ^ 2) + (1 / 4) * (wtC n (j + 1) * u (j + 1) ^ 2) := by
    intro j _
    have hb := amgm_bound (x := u j) (y := u (j + 1))
      (mul_pos (by norm_num) (wtC_pos n j)) (wtD_sq_le_wtC n j)
    rw [show wtD n j * (u j * u (j + 1) + u (j + 1) * u j) = (2 * wtD n j) * u j * u (j + 1) by
        ring,
      show (1 / 4) * (wtC n j * u j ^ 2) + (1 / 4) * (wtC n (j + 1) * u (j + 1) ^ 2) =
        (1 / 4) * wtC n j * u j ^ 2 + (1 / 4) * wtC n (j + 1) * u (j + 1) ^ 2 by ring]
    exact hb
  have hnn : ∀ j, 0 ≤ wtC n j * u j ^ 2 := fun j =>
    mul_nonneg (le_of_lt (wtC_pos n j)) (sq_nonneg _)
  have hs0 := sum_range_shift_le hnn (m := n - 1) (d := 0) (n := n) (fun k hk => by omega)
  have hs1 := sum_range_shift_le hnn (m := n - 1) (d := 1) (n := n) (fun k hk => by omega)
  have hsum : ∑ j ∈ Finset.range (n - 1), wtD n j * (u j * u (j + 1) + u (j + 1) * u j) ≤
      (1 / 2) * ∑ j ∈ Finset.range n, wtC n j * u j ^ 2 := by
    calc ∑ j ∈ Finset.range (n - 1), wtD n j * (u j * u (j + 1) + u (j + 1) * u j)
        ≤ ∑ j ∈ Finset.range (n - 1),
            ((1 / 4) * (wtC n j * u j ^ 2) + (1 / 4) * (wtC n (j + 1) * u (j + 1) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (1 / 4) * (∑ j ∈ Finset.range (n - 1), wtC n j * u j ^ 2) +
          (1 / 4) * (∑ j ∈ Finset.range (n - 1), wtC n (j + 1) * u (j + 1) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 4) * (∑ j ∈ Finset.range n, wtC n j * u j ^ 2) +
          (1 / 4) * (∑ j ∈ Finset.range n, wtC n j * u j ^ 2) := by
          simp only [add_zero] at hs0
          linarith
      _ = (1 / 2) * ∑ j ∈ Finset.range n, wtC n j * u j ^ 2 := by ring
  have hsq : ∑ j ∈ Finset.range n, wtC n j * (u j * u j) =
      ∑ j ∈ Finset.range n, wtC n j * u j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

theorem B1_deriv_bound (n : ℕ) (u : ℕ → ℝ) (h0 : u 0 = 0) (htop : ∀ j, n ≤ j → u j = 0) :
    B1 n (fun j => u (j + 1) + 20 * u j) u ≤
      -(1 / 2) * ∑ k ∈ Finset.range (n - 1), wtD n k * u (k + 1) ^ 2 := by
  let g : ℕ → ℝ := fun k => wtD n k * u (k + 1) ^ 2
  let S : ℝ := ∑ k ∈ Finset.range (n - 1), g k
  have hgnn : ∀ k, 0 ≤ g k := fun k => mul_nonneg (le_of_lt (wtD_pos n k)) (sq_nonneg _)
  have hexpand : B1 n (fun j => u (j + 1) + 20 * u j) u =
      (∑ j ∈ Finset.range n, 20 * wtC n j * u j ^ 2) +
      (∑ j ∈ Finset.range n, wtC n j * u j * u (j + 1)) -
      S +
      (∑ j ∈ Finset.range (n - 1), (-40 * wtD n j) * u j * u (j + 1)) +
      (∑ j ∈ Finset.range (n - 1), (-wtD n j) * u j * u (j + 2)) := by
    unfold B1
    have hA : ∑ j ∈ Finset.range n, wtC n j * ((u (j + 1) + 20 * u j) * u j) =
        (∑ j ∈ Finset.range n, 20 * wtC n j * u j ^ 2) +
        (∑ j ∈ Finset.range n, wtC n j * u j * u (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hB : ∑ j ∈ Finset.range (n - 1),
          wtD n j * ((u (j + 1) + 20 * u j) * u (j + 1) + (u (j + 2) + 20 * u (j + 1)) * u j) =
        S - (∑ j ∈ Finset.range (n - 1), (-40 * wtD n j) * u j * u (j + 1)) -
        (∑ j ∈ Finset.range (n - 1), (-wtD n j) * u j * u (j + 2)) := by
      have hB' : ∑ j ∈ Finset.range (n - 1),
            wtD n j * ((u (j + 1) + 20 * u j) * u (j + 1) + (u (j + 2) + 20 * u (j + 1)) * u j) =
          ∑ j ∈ Finset.range (n - 1),
            (g j - (-40 * wtD n j) * u j * u (j + 1) - (-wtD n j) * u j * u (j + 2)) := by
        refine Finset.sum_congr rfl fun j _ => by simp only [g]; ring
      rw [hB', Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  have h1 : ∑ j ∈ Finset.range n, 20 * wtC n j * u j ^ 2 ≤ (1 / 8) * S := by
    rw [sum_range_shift_zero (by simp [h0]), Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hle := twenty_wtC_le_wtD (Finset.mem_range.mp hk)
    simpa only [g, mul_assoc] using mul_le_mul_of_nonneg_right hle (sq_nonneg (u (k + 1)))
  have h2 : ∑ j ∈ Finset.range n, wtC n j * u j * u (j + 1) ≤ (1 / 8) * S := by
    rw [sum_range_shift_zero (by simp [h0])]
    rw [sum_range_drop_last (fun k hk => by
      have : u (k + 2) = 0 := htop (k + 2) (by omega)
      simp [this]), Nat.sub_sub]
    have ht : ∀ k ∈ Finset.range (n - 2),
        wtC n (k + 1) * u (k + 1) * u (k + 2) ≤ (1 / 16) * g k + (1 / 16) * g (k + 1) := by
      intro k _
      have hb := amgm_bound (x := u (k + 1)) (y := u (k + 2))
        (mul_pos (by norm_num) (wtD_pos n k)) (wtC_sq_le_wtD n k)
      simpa only [g, mul_assoc] using hb
    have hs0 := sum_range_shift_le hgnn (m := n - 2) (d := 0) (n := n - 1) (fun k hk => by omega)
    have hs1 := sum_range_shift_le hgnn (m := n - 2) (d := 1) (n := n - 1) (fun k hk => by omega)
    simp only [add_zero] at hs0
    calc ∑ k ∈ Finset.range (n - 2), wtC n (k + 1) * u (k + 1) * u (k + 2)
        ≤ ∑ k ∈ Finset.range (n - 2), ((1 / 16) * g k + (1 / 16) * g (k + 1)) :=
          Finset.sum_le_sum ht
      _ = (1 / 16) * (∑ k ∈ Finset.range (n - 2), g k) +
          (1 / 16) * (∑ k ∈ Finset.range (n - 2), g (k + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 16) * S + (1 / 16) * S := by linarith
      _ = (1 / 8) * S := by ring
  have h3 : ∑ j ∈ Finset.range (n - 1), (-40 * wtD n j) * u j * u (j + 1) ≤ (1 / 8) * S := by
    rw [sum_range_shift_zero (by simp [h0]), Nat.sub_sub]
    have ht : ∀ k ∈ Finset.range (n - 2),
        (-40 * wtD n (k + 1)) * u (k + 1) * u (k + 2) ≤
          (1 / 16) * g k + (1 / 16) * g (k + 1) := by
      intro k hk
      have hb := amgm_bound (x := u (k + 1)) (y := u (k + 2))
        (mul_pos (by norm_num) (wtD_pos n k)) (forty_wtD_sq_le_wtD (Finset.mem_range.mp hk))
      simpa only [g, mul_assoc] using hb
    have hs0 := sum_range_shift_le hgnn (m := n - 2) (d := 0) (n := n - 1) (fun k hk => by omega)
    have hs1 := sum_range_shift_le hgnn (m := n - 2) (d := 1) (n := n - 1) (fun k hk => by omega)
    simp only [add_zero] at hs0
    calc ∑ k ∈ Finset.range (n - 2), (-40 * wtD n (k + 1)) * u (k + 1) * u (k + 2)
        ≤ ∑ k ∈ Finset.range (n - 2), ((1 / 16) * g k + (1 / 16) * g (k + 1)) :=
          Finset.sum_le_sum ht
      _ = (1 / 16) * (∑ k ∈ Finset.range (n - 2), g k) +
          (1 / 16) * (∑ k ∈ Finset.range (n - 2), g (k + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 16) * S + (1 / 16) * S := by linarith
      _ = (1 / 8) * S := by ring
  have h4 : ∑ j ∈ Finset.range (n - 1), (-wtD n j) * u j * u (j + 2) ≤ (1 / 8) * S := by
    rw [sum_range_shift_zero (by simp [h0]), Nat.sub_sub]
    rw [sum_range_drop_last (fun k hk => by
      have : u (k + 3) = 0 := htop (k + 3) (by omega)
      simp [this]), Nat.sub_sub]
    have ht : ∀ k ∈ Finset.range (n - 3),
        (-wtD n (k + 1)) * u (k + 1) * u (k + 3) ≤ (1 / 16) * g k + (1 / 16) * g (k + 2) := by
      intro k _
      have hb := amgm_bound (x := u (k + 1)) (y := u (k + 3))
        (mul_pos (by norm_num) (wtD_pos n k)) (wtD_step2_sq_le_wtD n k)
      simpa only [g, mul_assoc] using hb
    have hs0 := sum_range_shift_le hgnn (m := n - 3) (d := 0) (n := n - 1) (fun k hk => by omega)
    have hs2 := sum_range_shift_le hgnn (m := n - 3) (d := 2) (n := n - 1) (fun k hk => by omega)
    simp only [add_zero] at hs0
    calc ∑ k ∈ Finset.range (n - 3), (-wtD n (k + 1)) * u (k + 1) * u (k + 3)
        ≤ ∑ k ∈ Finset.range (n - 3), ((1 / 16) * g k + (1 / 16) * g (k + 2)) :=
          Finset.sum_le_sum ht
      _ = (1 / 16) * (∑ k ∈ Finset.range (n - 3), g k) +
          (1 / 16) * (∑ k ∈ Finset.range (n - 3), g (k + 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (1 / 16) * S + (1 / 16) * S := by linarith
      _ = (1 / 8) * S := by ring
  linarith

noncomputable def Qfun (n : ℕ) (u v : States n) : ℝ :=
  u.1 * v.1 +
    B1 n (fun j => L0 j u.2) (fun j => L0 j v.2) +
    B1 n (fun j => L1 j u.2) (fun j => L1 j v.2)

theorem Qfun_symm (n : ℕ) (u v : States n) : Qfun n u v = Qfun n v u := by
  unfold Qfun B1
  have h0 : ∑ j ∈ Finset.range n, wtC n j * (L0 j u.2 * L0 j v.2) =
      ∑ j ∈ Finset.range n, wtC n j * (L0 j v.2 * L0 j u.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ j ∈ Finset.range n, wtC n j * (L1 j u.2 * L1 j v.2) =
      ∑ j ∈ Finset.range n, wtC n j * (L1 j v.2 * L1 j u.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h0' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j u.2 * L0 (j + 1) v.2 + L0 (j + 1) u.2 * L0 j v.2) =
      ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j v.2 * L0 (j + 1) u.2 + L0 (j + 1) v.2 * L0 j u.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h1' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j u.2 * L1 (j + 1) v.2 + L1 (j + 1) u.2 * L1 j v.2) =
      ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j v.2 * L1 (j + 1) u.2 + L1 (j + 1) v.2 * L1 j u.2) :=
    Finset.sum_congr rfl fun _ _ => by ring
  linarith

theorem Qfun_add_left (n : ℕ) (u₁ u₂ v : States n) :
    Qfun n (u₁ + u₂) v = Qfun n u₁ v + Qfun n u₂ v := by
  unfold Qfun B1
  have h0 : ∑ j ∈ Finset.range n, wtC n j * (L0 j (u₁ + u₂).2 * L0 j v.2) =
      (∑ j ∈ Finset.range n, wtC n j * (L0 j u₁.2 * L0 j v.2)) +
      (∑ j ∈ Finset.range n, wtC n j * (L0 j u₂.2 * L0 j v.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change wtC n j * (L0 j ((u₁.2 : Polynomial ℝ) + u₂.2) * L0 j v.2) = _
      rw [L0_add]; ring
  have h1 : ∑ j ∈ Finset.range n, wtC n j * (L1 j (u₁ + u₂).2 * L1 j v.2) =
      (∑ j ∈ Finset.range n, wtC n j * (L1 j u₁.2 * L1 j v.2)) +
      (∑ j ∈ Finset.range n, wtC n j * (L1 j u₂.2 * L1 j v.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change wtC n j * (L1 j ((u₁.2 : Polynomial ℝ) + u₂.2) * L1 j v.2) = _
      rw [L1_add]; ring
  have h0' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j (u₁ + u₂).2 * L0 (j + 1) v.2 + L0 (j + 1) (u₁ + u₂).2 * L0 j v.2) =
      (∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j u₁.2 * L0 (j + 1) v.2 + L0 (j + 1) u₁.2 * L0 j v.2)) +
      (∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j u₂.2 * L0 (j + 1) v.2 + L0 (j + 1) u₂.2 * L0 j v.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change wtD n j * (L0 j ((u₁.2 : Polynomial ℝ) + u₂.2) * L0 (j + 1) v.2 +
        L0 (j + 1) ((u₁.2 : Polynomial ℝ) + u₂.2) * L0 j v.2) = _
      rw [L0_add, L0_add]; ring
  have h1' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j (u₁ + u₂).2 * L1 (j + 1) v.2 + L1 (j + 1) (u₁ + u₂).2 * L1 j v.2) =
      (∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j u₁.2 * L1 (j + 1) v.2 + L1 (j + 1) u₁.2 * L1 j v.2)) +
      (∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j u₂.2 * L1 (j + 1) v.2 + L1 (j + 1) u₂.2 * L1 j v.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by
      change wtD n j * (L1 j ((u₁.2 : Polynomial ℝ) + u₂.2) * L1 (j + 1) v.2 +
        L1 (j + 1) ((u₁.2 : Polynomial ℝ) + u₂.2) * L1 j v.2) = _
      rw [L1_add, L1_add]; ring
  have hx : (u₁ + u₂).1 * v.1 = u₁.1 * v.1 + u₂.1 * v.1 := add_mul u₁.1 u₂.1 v.1
  linarith

theorem Qfun_smul_left (n : ℕ) (r : ℝ) (u v : States n) :
    Qfun n (r • u) v = r * Qfun n u v := by
  unfold Qfun B1
  have h0 : ∑ j ∈ Finset.range n, wtC n j * (L0 j (r • u).2 * L0 j v.2) =
      r * ∑ j ∈ Finset.range n, wtC n j * (L0 j u.2 * L0 j v.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change wtC n j * (L0 j (r • (u.2 : Polynomial ℝ)) * L0 j v.2) = _
      rw [L0_smul]; ring
  have h1 : ∑ j ∈ Finset.range n, wtC n j * (L1 j (r • u).2 * L1 j v.2) =
      r * ∑ j ∈ Finset.range n, wtC n j * (L1 j u.2 * L1 j v.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change wtC n j * (L1 j (r • (u.2 : Polynomial ℝ)) * L1 j v.2) = _
      rw [L1_smul]; ring
  have h0' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j (r • u).2 * L0 (j + 1) v.2 + L0 (j + 1) (r • u).2 * L0 j v.2) =
      r * ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L0 j u.2 * L0 (j + 1) v.2 + L0 (j + 1) u.2 * L0 j v.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change wtD n j * (L0 j (r • (u.2 : Polynomial ℝ)) * L0 (j + 1) v.2 +
        L0 (j + 1) (r • (u.2 : Polynomial ℝ)) * L0 j v.2) = _
      rw [L0_smul, L0_smul]; ring
  have h1' : ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j (r • u).2 * L1 (j + 1) v.2 + L1 (j + 1) (r • u).2 * L1 j v.2) =
      r * ∑ j ∈ Finset.range (n - 1),
        wtD n j * (L1 j u.2 * L1 (j + 1) v.2 + L1 (j + 1) u.2 * L1 j v.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by
      change wtD n j * (L1 j (r • (u.2 : Polynomial ℝ)) * L1 (j + 1) v.2 +
        L1 (j + 1) (r • (u.2 : Polynomial ℝ)) * L1 j v.2) = _
      rw [L1_smul, L1_smul]; ring
  have hx : (r • u).1 * v.1 = r * (u.1 * v.1) := by
    change (r * u.1) * v.1 = r * (u.1 * v.1)
    ring
  linarith

noncomputable def Qform (n : ℕ) : LinearMap.BilinForm ℝ (States n) :=
  LinearMap.mk₂ ℝ (Qfun n) (Qfun_add_left n) (Qfun_smul_left n)
    (fun u v₁ v₂ => by rw [Qfun_symm, Qfun_add_left, Qfun_symm n v₁ u, Qfun_symm n v₂ u])
    (fun r u v => by rw [Qfun_symm, Qfun_smul_left, Qfun_symm n v u]; rfl)

theorem feasible_S0 (n : ℕ) : Feasible S0 n := by
  refine ⟨Qform n, Qfun_symm n, ?_, ?_⟩
  · intro v hv
    show 0 < Qfun n v v
    have h0 := B1_pos_bound n (fun j => L0 j v.2)
    have h1 := B1_pos_bound n (fun j => L1 j v.2)
    have hnn0 : ∀ j ∈ Finset.range n, 0 ≤ wtC n j * L0 j v.2 ^ 2 := fun j _ =>
      mul_nonneg (le_of_lt (wtC_pos n j)) (sq_nonneg _)
    have hnn1 : ∀ j ∈ Finset.range n, 0 ≤ wtC n j * L1 j v.2 ^ 2 := fun j _ =>
      mul_nonneg (le_of_lt (wtC_pos n j)) (sq_nonneg _)
    have hs0 : 0 ≤ ∑ j ∈ Finset.range n, wtC n j * L0 j v.2 ^ 2 := Finset.sum_nonneg hnn0
    have hs1 : 0 ≤ ∑ j ∈ Finset.range n, wtC n j * L1 j v.2 ^ 2 := Finset.sum_nonneg hnn1
    have hx : 0 ≤ v.1 * v.1 := mul_self_nonneg v.1
    by_cases hv1 : v.1 ≠ 0
    · have hxp : 0 < v.1 * v.1 := mul_self_pos.mpr hv1
      unfold Qfun
      linarith
    · push Not at hv1
      have hv2 : (v.2 : Polynomial ℝ) ≠ 0 := by
        intro h0p
        apply hv
        exact Prod.ext hv1 (Subtype.ext h0p)
      have hex : ∃ j < n, L0 j v.2 ≠ 0 ∨ L1 j v.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv2
        refine poly_eq_zero_of_L_zero (v.2 : Polynomial ℝ).natDegree v.2 le_rfl fun j => ?_
        by_cases hj : j < n
        · exact hall j hj
        · exact L_zero_of_ge (by omega)
      obtain ⟨j, hj, hne | hne⟩ := hex
      · have hpos : 0 < ∑ k ∈ Finset.range n, wtC n k * L0 k v.2 ^ 2 :=
          Finset.sum_pos' hnn0 ⟨j, Finset.mem_range.mpr hj,
            mul_pos (wtC_pos n j) (sq_pos_of_ne_zero hne)⟩
        unfold Qfun
        linarith
      · have hpos : 0 < ∑ k ∈ Finset.range n, wtC n k * L1 k v.2 ^ 2 :=
          Finset.sum_pos' hnn1 ⟨j, Finset.mem_range.mpr hj,
            mul_pos (wtC_pos n j) (sq_pos_of_ne_zero hne)⟩
        unfold Qfun
        linarith
  · intro v hv hbd
    show Qfun n (generator S0 n v) v < 0
    have hL0 : (fun j => L0 j (generator S0 n v).2) =
        fun j => L0 (j + 1) v.2 + 20 * L0 j v.2 := by
      funext j
      change L0 j (1 • derivative (derivative (v.2 : Polynomial ℝ)) + 20 • v.2) = _
      rw [one_smul, L0_add, L0_deriv2, L0_smul]
    have hL1 : (fun j => L1 j (generator S0 n v).2) =
        fun j => L1 (j + 1) v.2 + 20 * L1 j v.2 := by
      funext j
      change L1 j (1 • derivative (derivative (v.2 : Polynomial ℝ)) + 20 • v.2) = _
      rw [one_smul, L1_add, L1_deriv2, L1_smul]
    have hb0 : L0 0 (v.2 : Polynomial ℝ) = 0 := by
      simpa [L0, S0] using hbd.1
    have hb1 : L1 0 (v.2 : Polynomial ℝ) = 0 := by
      simpa [L1, S0] using hbd.2
    have htop0 : ∀ j, n ≤ j → L0 j (v.2 : Polynomial ℝ) = 0 := fun j hj => (L_zero_of_ge hj).1
    have htop1 : ∀ j, n ≤ j → L1 j (v.2 : Polynomial ℝ) = 0 := fun j hj => (L_zero_of_ge hj).2
    have h0 := B1_deriv_bound n (fun j => L0 j v.2) hb0 htop0
    have h1 := B1_deriv_bound n (fun j => L1 j v.2) hb1 htop1
    have hnn0 : ∀ k ∈ Finset.range (n - 1), 0 ≤ wtD n k * L0 (k + 1) v.2 ^ 2 := fun k _ =>
      mul_nonneg (le_of_lt (wtD_pos n k)) (sq_nonneg _)
    have hnn1 : ∀ k ∈ Finset.range (n - 1), 0 ≤ wtD n k * L1 (k + 1) v.2 ^ 2 := fun k _ =>
      mul_nonneg (le_of_lt (wtD_pos n k)) (sq_nonneg _)
    have hs0 : 0 ≤ ∑ k ∈ Finset.range (n - 1), wtD n k * L0 (k + 1) v.2 ^ 2 :=
      Finset.sum_nonneg hnn0
    have hs1 : 0 ≤ ∑ k ∈ Finset.range (n - 1), wtD n k * L1 (k + 1) v.2 ^ 2 :=
      Finset.sum_nonneg hnn1
    have hgen1 : (generator S0 n v).1 * v.1 = -(v.1 * v.1) := by
      simp only [generator, S0, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hQ : Qfun n (generator S0 n v) v ≤ -(v.1 * v.1) -
        (1 / 2) * (∑ k ∈ Finset.range (n - 1), wtD n k * L0 (k + 1) v.2 ^ 2) -
        (1 / 2) * (∑ k ∈ Finset.range (n - 1), wtD n k * L1 (k + 1) v.2 ^ 2) := by
      unfold Qfun
      rw [hgen1, hL0, hL1]
      linarith
    by_cases hv1 : v.1 ≠ 0
    · have hxp : 0 < v.1 * v.1 := mul_self_pos.mpr hv1
      linarith
    · push Not at hv1
      have hv2 : (v.2 : Polynomial ℝ) ≠ 0 := by
        intro h0p
        apply hv
        exact Prod.ext hv1 (Subtype.ext h0p)
      have hex : ∃ j < n, L0 j v.2 ≠ 0 ∨ L1 j v.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv2
        refine poly_eq_zero_of_L_zero (v.2 : Polynomial ℝ).natDegree v.2 le_rfl fun j => ?_
        by_cases hj : j < n
        · exact hall j hj
        · exact L_zero_of_ge (by omega)
      obtain ⟨j, hj, hne⟩ := hex
      have hj0 : j ≠ 0 := by
        rintro rfl
        rcases hne with hne | hne
        · exact hne hb0
        · exact hne hb1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hk : k < n - 1 := by omega
      rcases hne with hne | hne
      · have hpos : 0 < ∑ i ∈ Finset.range (n - 1), wtD n i * L0 (i + 1) v.2 ^ 2 :=
          Finset.sum_pos' hnn0 ⟨k, Finset.mem_range.mpr hk,
            mul_pos (wtD_pos n k) (sq_pos_of_ne_zero hne)⟩
        have hx0 : v.1 * v.1 = 0 := by rw [hv1, mul_zero]
        linarith
      · have hpos : 0 < ∑ i ∈ Finset.range (n - 1), wtD n i * L1 (i + 1) v.2 ^ 2 :=
          Finset.sum_pos' hnn1 ⟨k, Finset.mem_range.mpr hk,
            mul_pos (wtD_pos n k) (sq_pos_of_ne_zero hne)⟩
        have hx0 : v.1 * v.1 = 0 := by rw [hv1, mul_zero]
        linarith

end OMA.P_arxiv_2303_04446

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2303_04446.main) := by
  intro h
  obtain ⟨n, _, hn⟩ := h OMA.P_arxiv_2303_04446.S0
    (by dsimp [OMA.P_arxiv_2303_04446.S0]; norm_num)
    (by dsimp [OMA.P_arxiv_2303_04446.S0]; norm_num)
    le_rfl
    (by dsimp [OMA.P_arxiv_2303_04446.S0]; norm_num)
    OMA.P_arxiv_2303_04446.growingMode_S0
  exact hn (OMA.P_arxiv_2303_04446.feasible_S0 n)
