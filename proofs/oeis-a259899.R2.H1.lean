import OMAReductions.R_oeis_a259899_R2
import Mathlib

-- Step oeis-a259899.R2.H1: hypothesis H1 of reduction oeis-a259899.R2
-- Credit: @chocomoonc

/-
Proof that `OMA.S_oeis_a259899.heightDensity` attains a global maximum on `(0, ∞)`.

Outline:
1. Define `S k t = ∑' j : ℕ, ((j : ℝ) + 1) ^ k * exp (-(((j : ℝ) + 1) ^ 2 * t))`.
2. Establish geometric majorization for `S k t` on `[c, ∞)` (`c > 0`), giving summability,
   exponential decay `S k t ≤ C_k * exp (-(t - 1/2))` for `t ≥ 1`, and termwise differentiation
   `HasDerivAt (S k) (-S (k + 2) t) t` on `(0, ∞)`.
3. Rewrite `Real.tsum_exp_neg_mul_int_sq` at `a = x^2 / π` as
   `x * (1 + 2 * S 0 (x^2)) = √π * (1 + 2 * S 0 (π^2 / x^2))` for `x > 0`.
4. Differentiate twice on `(0, ∞)` to obtain the exact functional equation
   `heightDensity x = (√π * π / x^3) * heightDensity (π / x)`.
5. Deduce `heightDensity x → 0` as `x → ∞` and as `x → 0+`, check `heightDensity 2 > 0`,
   and apply the extreme value theorem on a compact interval `[A, B] ⊂ (0, ∞)`.
-/

namespace OeisA259899H1

open Filter Topology OMA.S_oeis_a259899

private noncomputable def S (k : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ k * Real.exp (-(((j : ℝ) + 1) ^ 2 * t))

private lemma pow_le_mul_exp (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (k : ℝ) ^ k * Real.exp u := by
  cases k with
  | zero =>
    simp [Real.one_le_exp hu]
  | succ k =>
    let m : ℝ := ((k + 1 : ℕ) : ℝ)
    have hm : 0 < m := by positivity
    have h1 : u / m ≤ Real.exp (u / m) :=
      le_trans (by linarith) (Real.add_one_le_exp (u / m))
    have h2 : (u / m) ^ (k + 1) ≤ (Real.exp (u / m)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (k + 1)
    rw [div_pow, ← Real.exp_nat_mul] at h2
    have hmul : ((k + 1 : ℕ) : ℝ) * (u / m) = u := by
      dsimp [m]
      field_simp
    rw [hmul] at h2
    have h3 := (div_le_iff₀ (pow_pos hm (k + 1))).mp h2
    linarith

private lemma term_le_geom (k : ℕ) {c t : ℝ} (hc : 0 < c) (hct : c ≤ t) (j : ℕ) :
    ((j : ℝ) + 1) ^ k * Real.exp (-(((j : ℝ) + 1) ^ 2 * t)) ≤
      ((k : ℝ) ^ k / (c / 2) ^ k) * Real.exp (-(t - c / 2)) * (Real.exp (-(c / 2))) ^ j := by
  set a : ℝ := (j : ℝ) + 1
  have ha1 : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have ha0 : 0 ≤ a := by linarith
  have hc2 : 0 < c / 2 := by linarith
  have hpart1 : a ^ k * Real.exp (-(a ^ 2 * (c / 2))) ≤ (k : ℝ) ^ k / (c / 2) ^ k := by
    have ha_sq : a ^ k ≤ (a ^ 2) ^ k := pow_le_pow_left₀ ha0 (by nlinarith) k
    have hexp := pow_le_mul_exp k (show 0 ≤ a ^ 2 * (c / 2) by positivity)
    rw [mul_pow] at hexp
    have h1 : a ^ k * (c / 2) ^ k ≤ (k : ℝ) ^ k * Real.exp (a ^ 2 * (c / 2)) :=
      le_trans (mul_le_mul_of_nonneg_right ha_sq (by positivity)) hexp
    have h2 : a ^ k * (c / 2) ^ k * Real.exp (-(a ^ 2 * (c / 2))) ≤ (k : ℝ) ^ k := by
      calc
        a ^ k * (c / 2) ^ k * Real.exp (-(a ^ 2 * (c / 2)))
            ≤ (k : ℝ) ^ k * Real.exp (a ^ 2 * (c / 2)) * Real.exp (-(a ^ 2 * (c / 2))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (k : ℝ) ^ k * (Real.exp (a ^ 2 * (c / 2)) * Real.exp (-(a ^ 2 * (c / 2)))) := by ring
        _ = (k : ℝ) ^ k := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [le_div_iff₀ (pow_pos hc2 k)]
    linarith
  have hpart2 : Real.exp (-(a ^ 2 * (t - c / 2))) ≤
      Real.exp (-(t - c / 2)) * (Real.exp (-(c / 2))) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have ha2 : 1 + (j : ℝ) ≤ a ^ 2 := by dsimp [a]; nlinarith
    have htc : c / 2 ≤ t - c / 2 := by linarith
    have h3 : (t - c / 2) + (j : ℝ) * (c / 2) ≤ (1 + (j : ℝ)) * (t - c / 2) := by nlinarith
    have h4 : (1 + (j : ℝ)) * (t - c / 2) ≤ a ^ 2 * (t - c / 2) := by nlinarith
    linarith
  have hsplit : Real.exp (-(a ^ 2 * t)) =
      Real.exp (-(a ^ 2 * (c / 2))) * Real.exp (-(a ^ 2 * (t - c / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  calc
    a ^ k * Real.exp (-(a ^ 2 * (c / 2))) * Real.exp (-(a ^ 2 * (t - c / 2)))
        ≤ ((k : ℝ) ^ k / (c / 2) ^ k) *
            (Real.exp (-(t - c / 2)) * (Real.exp (-(c / 2))) ^ j) :=
      mul_le_mul hpart1 hpart2 (Real.exp_pos _).le (by positivity)
    _ = ((k : ℝ) ^ k / (c / 2) ^ k) * Real.exp (-(t - c / 2)) * (Real.exp (-(c / 2))) ^ j := by
      ring

private lemma term_le_geom_unif (k : ℕ) {c t : ℝ} (hc : 0 < c) (hct : c ≤ t) (j : ℕ) :
    ((j : ℝ) + 1) ^ k * Real.exp (-(((j : ℝ) + 1) ^ 2 * t)) ≤
      ((k : ℝ) ^ k / (c / 2) ^ k) * (Real.exp (-(c / 2))) ^ j := by
  have h := term_le_geom k hc hct j
  have hexp1 : Real.exp (-(t - c / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : ((k : ℝ) ^ k / (c / 2) ^ k) * Real.exp (-(t - c / 2)) * (Real.exp (-(c / 2))) ^ j ≤
      ((k : ℝ) ^ k / (c / 2) ^ k) * 1 * (Real.exp (-(c / 2))) ^ j := by
    gcongr
  linarith

private lemma summable_geom_exp {r : ℝ} (hr : 0 < r) :
    Summable (fun j : ℕ => (Real.exp (-r)) ^ j) :=
  summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))

private lemma summable_S (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ k * Real.exp (-(((j : ℝ) + 1) ^ 2 * t))) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => term_le_geom_unif k ht le_rfl j) ?_
  exact (summable_geom_exp (by linarith : 0 < t / 2)).mul_left _

private lemma S_nonneg (k : ℕ) (t : ℝ) : 0 ≤ S k t :=
  tsum_nonneg fun j => by positivity

private lemma S_le_exp_of_one_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    S k t ≤ (((k : ℝ) ^ k / (1 / 2 : ℝ) ^ k) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ *
      Real.exp (1 / 2)) * Real.exp (-t) := by
  have hsum_maj : Summable (fun j : ℕ =>
      (((k : ℝ) ^ k / (1 / 2 : ℝ) ^ k) * Real.exp (-(t - 1 / 2))) * (Real.exp (-(1 / 2 : ℝ))) ^ j) :=
    (summable_geom_exp (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _
  have hle : S k t ≤ ∑' j : ℕ,
      (((k : ℝ) ^ k / (1 / 2 : ℝ) ^ k) * Real.exp (-(t - 1 / 2))) * (Real.exp (-(1 / 2 : ℝ))) ^ j :=
    (summable_S k (by linarith)).tsum_le_tsum (fun j => term_le_geom k (by norm_num) ht j) hsum_maj
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) < 0))] at hle
  have hexp_split : Real.exp (-(t - 1 / 2)) = Real.exp (1 / 2) * Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_split] at hle
  linarith

private lemma hasDerivAt_S (k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (S k) (-S (k + 2) t) t := by
  let c : ℝ := t / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let u : ℕ → ℝ := fun j =>
    (((k + 2 : ℕ) : ℝ) ^ (k + 2) / (c / 2) ^ (k + 2)) * (Real.exp (-(c / 2))) ^ j
  have hu : Summable u := (summable_geom_exp (by linarith : 0 < c / 2)).mul_left _
  have hg : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioi c →
      HasDerivAt (fun z : ℝ => ((j : ℝ) + 1) ^ k * Real.exp (-(((j : ℝ) + 1) ^ 2 * z)))
        (-(((j : ℝ) + 1) ^ (k + 2) * Real.exp (-(((j : ℝ) + 1) ^ 2 * y)))) y := by
    intro j y _
    have hlin : HasDerivAt (fun z : ℝ => -(((j : ℝ) + 1) ^ 2 * z)) (-((j : ℝ) + 1) ^ 2) y :=
      (((hasDerivAt_id y).const_mul (((j : ℝ) + 1) ^ 2)).fun_neg).congr_deriv (by ring)
    exact ((hlin.exp).const_mul (((j : ℝ) + 1) ^ k)).congr_deriv (by ring)
  have hg' : ∀ (j : ℕ) (y : ℝ), y ∈ Set.Ioi c →
      ‖-(((j : ℝ) + 1) ^ (k + 2) * Real.exp (-(((j : ℝ) + 1) ^ 2 * y)))‖ ≤ u j := by
    intro j y hy
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    exact term_le_geom_unif (k + 2) hc (le_of_lt hy) j
  have ht_mem : t ∈ Set.Ioi c := Set.mem_Ioi.mpr (by dsimp [c]; linarith)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hg hg' ht_mem (summable_S k ht) ht_mem
  exact hmain.congr_deriv (by simp only [S, tsum_neg])

private lemma heightDensity_eq_S {x : ℝ} (hx : 0 < x) :
    heightDensity x = x * (2 * x ^ 2 * S 4 (x ^ 2) - 3 * S 2 (x ^ 2)) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hs4 := (summable_S 4 hx2).mul_left (2 * x ^ 2)
  have hs2 := (summable_S 2 hx2).mul_left 3
  unfold heightDensity S
  congr 1
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs4.tsum_sub hs2]
  congr 1
  funext j
  ring

private lemma summable_int_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-(t * (n : ℝ) ^ 2))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => Real.exp (-(t * (n : ℝ) ^ 2))) := by
    rw [← summable_nat_add_iff 1]
    have hfun : (fun n : ℕ => Real.exp (-(t * ((n + 1 : ℕ) : ℝ) ^ 2))) =
        fun j : ℕ => ((j : ℝ) + 1) ^ 0 * Real.exp (-(((j : ℝ) + 1) ^ 2 * t)) := by
      funext j
      simp [Nat.cast_add, mul_comm]
    rw [hfun]
    exact summable_S 0 ht
  refine ⟨hnat, ?_⟩
  simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat

private lemma tsum_int_exp_eq {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, Real.exp (-(t * (n : ℝ) ^ 2))) = 1 + 2 * S 0 t := by
  have hsum : HasSum (fun n : ℤ => Real.exp (-(t * (n : ℝ) ^ 2)))
      (∑' n : ℤ, Real.exp (-(t * (n : ℝ) ^ 2))) := (summable_int_exp ht).hasSum
  have hnn := hsum.nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hnn
  simp only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_sq,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, Finset.sum_range_one, Int.cast_zero,
    zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero] at hnn
  have h1 : (fun n : ℕ =>
      Real.exp (-(t * ((n : ℝ) + 1) ^ 2)) + Real.exp (-(t * ((n : ℝ) + 1) ^ 2))) =
      fun n : ℕ => 2 * (((n : ℝ) + 1) ^ 0 * Real.exp (-(((n : ℝ) + 1) ^ 2 * t))) := by
    funext n
    rw [pow_zero, one_mul, mul_comm t]
    ring
  rw [h1] at hnn
  have h2 : HasSum (fun n : ℕ => 2 * (((n : ℝ) + 1) ^ 0 * Real.exp (-(((n : ℝ) + 1) ^ 2 * t))))
      (2 * S 0 t) := ((summable_S 0 ht).hasSum).mul_left 2
  have heq := hnn.unique h2
  linarith

private lemma theta_identity {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * S 0 (x ^ 2)) = Real.sqrt Real.pi * (1 + 2 * S 0 (Real.pi ^ 2 / x ^ 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < x ^ 2 / Real.pi := by positivity
  have hpois := Real.tsum_exp_neg_mul_int_sq ha
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (x ^ 2 / Real.pi) * (n : ℝ) ^ 2)) =
      1 + 2 * S 0 (x ^ 2) := by
    rw [← tsum_int_exp_eq (sq_pos_of_pos hx)]
    congr 1
    funext n
    congr 1
    field_simp [hpi.ne']
  have hrhs : (∑' n : ℤ, Real.exp (-Real.pi / (x ^ 2 / Real.pi) * (n : ℝ) ^ 2)) =
      1 + 2 * S 0 (Real.pi ^ 2 / x ^ 2) := by
    rw [← tsum_int_exp_eq (by positivity : 0 < Real.pi ^ 2 / x ^ 2)]
    congr 1
    funext n
    congr 1
    field_simp [hpi.ne', hx.ne']
  have hfac : (1 : ℝ) / (x ^ 2 / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt Real.pi / x := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx.le, one_div_div]
  rw [hlhs, hrhs, hfac] at hpois
  have := congrArg (fun z : ℝ => x * z) hpois
  rw [show x * (Real.sqrt Real.pi / x * (1 + 2 * S 0 (Real.pi ^ 2 / x ^ 2))) =
      Real.sqrt Real.pi * (1 + 2 * S 0 (Real.pi ^ 2 / x ^ 2)) by field_simp [hx.ne']] at this
  exact this

private lemma hasDerivAt_S_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => S k (y ^ 2)) (-(2 * x * S (k + 2) (x ^ 2))) x := by
  have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hcomp : HasDerivAt (fun y : ℝ => S k (y ^ 2)) (-S (k + 2) (x ^ 2) * (2 * x)) x :=
    HasDerivAt.comp (h₂ := S k) (h := fun y : ℝ => y ^ 2) x (hasDerivAt_S k (sq_pos_of_pos hx)) hsq
  exact hcomp.congr_deriv (by ring)

private lemma hasDerivAt_S_inv_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => S k (Real.pi ^ 2 / y ^ 2))
      (2 * Real.pi ^ 2 / x ^ 3 * S (k + 2) (Real.pi ^ 2 / x ^ 2)) x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hinv : HasDerivAt (fun y : ℝ => Real.pi ^ 2 / y ^ 2) (-(2 * Real.pi ^ 2 / x ^ 3)) x := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hdiv := (hasDerivAt_const x (Real.pi ^ 2)).fun_div hsq (pow_ne_zero 2 hx.ne')
    exact hdiv.congr_deriv (by field_simp [hx.ne']; ring)
  have hcomp : HasDerivAt (fun y : ℝ => S k (Real.pi ^ 2 / y ^ 2))
      (-S (k + 2) (Real.pi ^ 2 / x ^ 2) * -(2 * Real.pi ^ 2 / x ^ 3)) x :=
    HasDerivAt.comp (h₂ := S k) (h := fun y : ℝ => Real.pi ^ 2 / y ^ 2) x
      (hasDerivAt_S k (by positivity : 0 < Real.pi ^ 2 / x ^ 2)) hinv
  exact hcomp.congr_deriv (by ring)

private lemma heightDensity_inv {x : ℝ} (hx : 0 < x) :
    heightDensity x = (Real.sqrt Real.pi * Real.pi / x ^ 3) * heightDensity (Real.pi / x) := by
  let F : ℝ → ℝ := fun y => y * (1 + 2 * S 0 (y ^ 2))
  let G : ℝ → ℝ := fun y => Real.sqrt Real.pi * (1 + 2 * S 0 (Real.pi ^ 2 / y ^ 2))
  let F' : ℝ → ℝ := fun y => 1 + 2 * S 0 (y ^ 2) - 4 * y ^ 2 * S 2 (y ^ 2)
  let G' : ℝ → ℝ := fun y => 4 * Real.sqrt Real.pi * Real.pi ^ 2 / y ^ 3 * S 2 (Real.pi ^ 2 / y ^ 2)
  have hF_deriv : ∀ y : ℝ, 0 < y → HasDerivAt F (F' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun z : ℝ => 1 + 2 * S 0 (z ^ 2)) (-(4 * y * S 2 (y ^ 2))) y :=
      (((hasDerivAt_S_sq 0 hy).const_mul 2).const_add 1).congr_deriv (by ring)
    have h2 := (hasDerivAt_id y).fun_mul h1
    exact h2.congr_deriv (by dsimp [F']; ring)
  have hG_deriv : ∀ y : ℝ, 0 < y → HasDerivAt G (G' y) y := by
    intro y hy
    have h1 := (((hasDerivAt_S_inv_sq 0 hy).const_mul 2).const_add 1).const_mul (Real.sqrt Real.pi)
    exact h1.congr_deriv (by dsimp [G']; field_simp [hy.ne']; ring)
  have hF'_eq_G' : ∀ y : ℝ, 0 < y → F' y = G' y := by
    intro y hy
    have hev : F =ᶠ[𝓝 y] G :=
      Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => theta_identity hz
    exact (hF_deriv y hy).unique ((hG_deriv y hy).congr_of_eventuallyEq hev)
  have hF'_deriv : HasDerivAt F' (4 * heightDensity x) x := by
    have h1 : HasDerivAt (fun z : ℝ => 1 + 2 * S 0 (z ^ 2)) (-(4 * x * S 2 (x ^ 2))) x :=
      (((hasDerivAt_S_sq 0 hx).const_mul 2).const_add 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℝ => 4 * z ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by ring)
    have h3 := h1.fun_sub (h2.fun_mul (hasDerivAt_S_sq 2 hx))
    exact h3.congr_deriv (by rw [heightDensity_eq_S hx]; ring)
  have hG'_deriv : HasDerivAt G'
      (4 * (Real.sqrt Real.pi * Real.pi / x ^ 3) * heightDensity (Real.pi / x)) x := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpow : HasDerivAt (fun z : ℝ => 4 * Real.sqrt Real.pi * Real.pi ^ 2 / z ^ 3)
        (-(12 * Real.sqrt Real.pi * Real.pi ^ 2 / x ^ 4)) x := by
      have h3 : HasDerivAt (fun z : ℝ => z ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hdiv := (hasDerivAt_const x (4 * Real.sqrt Real.pi * Real.pi ^ 2)).fun_div h3
        (pow_ne_zero 3 hx.ne')
      exact hdiv.congr_deriv (by field_simp [hx.ne']; ring)
    have hprod := hpow.fun_mul (hasDerivAt_S_inv_sq 2 hx)
    exact hprod.congr_deriv (by
      rw [heightDensity_eq_S (by positivity : 0 < Real.pi / x), div_pow]
      field_simp [hx.ne']
      ring)
  have hev' : F' =ᶠ[𝓝 x] G' :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => hF'_eq_G' z hz
  have h4 := hF'_deriv.unique (hG'_deriv.congr_of_eventuallyEq hev')
  linarith

private lemma heightDensity_two_pos : 0 < heightDensity 2 := by
  have hsum : Summable (fun j : ℕ =>
      let a := (j : ℝ) + 1
      a ^ 2 * (2 * a ^ 2 * (2 : ℝ) ^ 2 - 3) * Real.exp (-(a ^ 2 * (2 : ℝ) ^ 2))) := by
    have h4 := (summable_S 4 (by norm_num : (0 : ℝ) < 2 ^ 2)).mul_left (2 * (2 : ℝ) ^ 2)
    have h2 := (summable_S 2 (by norm_num : (0 : ℝ) < 2 ^ 2)).mul_left 3
    have hfun : (fun j : ℕ =>
        let a := (j : ℝ) + 1
        a ^ 2 * (2 * a ^ 2 * (2 : ℝ) ^ 2 - 3) * Real.exp (-(a ^ 2 * (2 : ℝ) ^ 2))) =
        fun j : ℕ => 2 * (2 : ℝ) ^ 2 * (((j : ℝ) + 1) ^ 4 * Real.exp (-(((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2))) -
          3 * (((j : ℝ) + 1) ^ 2 * Real.exp (-(((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2))) := by
      funext j
      ring
    rw [hfun]
    exact h4.sub h2
  have hnonneg : ∀ j : ℕ, 0 ≤
      ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2)) := by
    intro j
    have ha : 1 ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have ha2 : 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have hpos : 0 ≤ 2 * ((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2 - 3 := by nlinarith
    positivity
  have hle : ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (2 : ℝ) ^ 2)) ≤
      ∑' j : ℕ,
        ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2 - 3) *
          Real.exp (-(((j : ℝ) + 1) ^ 2 * (2 : ℝ) ^ 2)) :=
    hsum.le_tsum 0 (fun j _ => hnonneg j)
  have hterm0 : 0 < ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) ^ 2 * (2 : ℝ) ^ 2 - 3) *
      Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (2 : ℝ) ^ 2)) := by
    norm_num
    positivity
  unfold heightDensity
  have hsum_pos : 0 < ∑' j : ℕ,
      let a := (j : ℝ) + 1
      a ^ 2 * (2 * a ^ 2 * (2 : ℝ) ^ 2 - 3) * Real.exp (-(a ^ 2 * (2 : ℝ) ^ 2)) :=
    lt_of_lt_of_le hterm0 hle
  linarith

private lemma tendsto_pow_mul_heightDensity (m : ℕ) :
    Tendsto (fun x : ℝ => x ^ m * |heightDensity x|) atTop (𝓝 0) := by
  let C4 : ℝ := ((4 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 4) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * Real.exp (1 / 2)
  let C2 : ℝ := ((2 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2) * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ * Real.exp (1 / 2)
  let C : ℝ := 2 * C4 + 3 * C2
  have hC4 : 0 ≤ C4 := by
    dsimp [C4]
    have h1 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hC2 : 0 ≤ C2 := by
    dsimp [C2]
    have h1 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hC : 0 ≤ C := by dsimp [C]; linarith
  let K : ℝ := C * ((m + 3 : ℕ) : ℝ) ^ (m + 3)
  have hlim : Tendsto (fun x : ℝ => K / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hx2 : 1 ≤ x ^ 2 := by nlinarith
    have hS4 := S_le_exp_of_one_le 4 hx2
    have hS2 := S_le_exp_of_one_le 2 hx2
    have habs : |heightDensity x| ≤ C * x ^ 3 * Real.exp (-(x ^ 2)) := by
      rw [heightDensity_eq_S hx0, abs_mul, abs_of_pos hx0]
      have htri : |2 * x ^ 2 * S 4 (x ^ 2) - 3 * S 2 (x ^ 2)| ≤
          2 * x ^ 2 * S 4 (x ^ 2) + 3 * S 2 (x ^ 2) := by
        have h1 := abs_sub (2 * x ^ 2 * S 4 (x ^ 2)) (3 * S 2 (x ^ 2))
        rw [abs_of_nonneg (mul_nonneg (by positivity) (S_nonneg 4 _)),
            abs_of_nonneg (mul_nonneg (by positivity) (S_nonneg 2 _))] at h1
        exact h1
      have hstep : 2 * x ^ 2 * S 4 (x ^ 2) + 3 * S 2 (x ^ 2) ≤
          (2 * C4 + 3 * C2) * x ^ 2 * Real.exp (-(x ^ 2)) := by
        have ha : 2 * x ^ 2 * S 4 (x ^ 2) ≤ 2 * x ^ 2 * (C4 * Real.exp (-(x ^ 2))) :=
          mul_le_mul_of_nonneg_left hS4 (by positivity)
        have hb : 3 * S 2 (x ^ 2) ≤ 3 * (C2 * Real.exp (-(x ^ 2))) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
        have hc : 3 * (C2 * Real.exp (-(x ^ 2))) ≤ 3 * (C2 * Real.exp (-(x ^ 2))) * x ^ 2 :=
          le_mul_of_one_le_right (by positivity) hx2
        linarith
      calc
        x * |2 * x ^ 2 * S 4 (x ^ 2) - 3 * S 2 (x ^ 2)|
            ≤ x * ((2 * C4 + 3 * C2) * x ^ 2 * Real.exp (-(x ^ 2))) :=
          mul_le_mul_of_nonneg_left (le_trans htri hstep) hx0.le
        _ = C * x ^ 3 * Real.exp (-(x ^ 2)) := by dsimp [C]; ring
    have hpow : x ^ (m + 4) * Real.exp (-(x ^ 2)) ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by
      have hexp := pow_le_mul_exp (m + 3) (sq_nonneg x)
      have hdeg : x ^ (m + 4) ≤ (x ^ 2) ^ (m + 3) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hx (by omega)
      have h1 : x ^ (m + 4) ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 3) * Real.exp (x ^ 2) :=
        le_trans hdeg hexp
      calc
        x ^ (m + 4) * Real.exp (-(x ^ 2))
            ≤ ((m + 3 : ℕ) : ℝ) ^ (m + 3) * Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = ((m + 3 : ℕ) : ℝ) ^ (m + 3) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by ring
        _ = ((m + 3 : ℕ) : ℝ) ^ (m + 3) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [le_div_iff₀ hx0]
    calc
      x ^ m * |heightDensity x| * x
          ≤ x ^ m * (C * x ^ 3 * Real.exp (-(x ^ 2))) * x := by gcongr
      _ = C * (x ^ (m + 4) * Real.exp (-(x ^ 2))) := by
        rw [show m + 4 = m + 3 + 1 by omega, pow_add, pow_add, pow_one]
        ring
      _ ≤ C * ((m + 3 : ℕ) : ℝ) ^ (m + 3) := mul_le_mul_of_nonneg_left hpow hC

private lemma continuousOn_heightDensity {A B : ℝ} (hA : 0 < A) :
    ContinuousOn heightDensity (Set.Icc A B) := by
  intro x hx
  have hx0 : 0 < x := lt_of_lt_of_le hA hx.1
  have hcont_S4 : ContinuousAt (fun y : ℝ => S 4 (y ^ 2)) x :=
    (hasDerivAt_S_sq 4 hx0).continuousAt
  have hcont_S2 : ContinuousAt (fun y : ℝ => S 2 (y ^ 2)) x :=
    (hasDerivAt_S_sq 2 hx0).continuousAt
  have hcont_rhs : ContinuousAt (fun y : ℝ => y * (2 * y ^ 2 * S 4 (y ^ 2) - 3 * S 2 (y ^ 2))) x := by
    fun_prop (disch := assumption)
  have hev : heightDensity =ᶠ[𝓝 x] fun y : ℝ => y * (2 * y ^ 2 * S 4 (y ^ 2) - 3 * S 2 (y ^ 2)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx0) fun y hy => heightDensity_eq_S hy
  exact (hcont_rhs.congr hev.symm).continuousWithinAt

end OeisA259899H1

open OeisA259899H1 Filter Topology OMA.S_oeis_a259899

theorem OMA.solution : OMA.R_oeis_a259899_R2.H1 := by
  have hpos : 0 < heightDensity 2 := heightDensity_two_pos
  have hlim_hi : Tendsto (fun x : ℝ => |heightDensity x|) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_heightDensity 0
  have hB_ev : ∀ᶠ x : ℝ in atTop, |heightDensity x| < heightDensity 2 :=
    hlim_hi.eventually (gt_mem_nhds hpos)
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hB_ev
  let B : ℝ := max 2 B₀
  have h2B : 2 ≤ B := le_max_left _ _
  have hhi : ∀ x : ℝ, B ≤ x → heightDensity x ≤ heightDensity 2 := by
    intro x hx
    have h1 := hB₀ x (le_trans (le_max_right 2 B₀) hx)
    exact le_trans (le_abs_self _) h1.le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlim_lo : Tendsto (fun y : ℝ =>
      (Real.sqrt Real.pi * Real.pi / Real.pi ^ 3) * (y ^ 3 * |heightDensity y|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_heightDensity 3).const_mul (Real.sqrt Real.pi * Real.pi / Real.pi ^ 3)
  have hY_ev : ∀ᶠ y : ℝ in atTop,
      (Real.sqrt Real.pi * Real.pi / Real.pi ^ 3) * (y ^ 3 * |heightDensity y|) < heightDensity 2 :=
    hlim_lo.eventually (gt_mem_nhds hpos)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hY_ev
  let Y : ℝ := max (Real.pi / 2) Y₀
  have hY_pos : 0 < Y := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let A : ℝ := Real.pi / Y
  have hA_pos : 0 < A := by positivity
  have hA2 : A ≤ 2 := by
    dsimp [A]
    rw [div_le_iff₀ hY_pos]
    have h1 : Real.pi / 2 ≤ Y := le_max_left _ _
    linarith
  have hlo : ∀ x : ℝ, 0 < x → x ≤ A → heightDensity x ≤ heightDensity 2 := by
    intro x hx hxA
    have hyY : Y ≤ Real.pi / x := by
      rw [le_div_iff₀ hx]
      have h1 : x ≤ Real.pi / Y := hxA
      have h2 := (le_div_iff₀ hY_pos).mp h1
      linarith
    have hbound := hY₀ (Real.pi / x) (le_trans (le_max_right _ _) hyY)
    rw [heightDensity_inv hx]
    have hfac_nonneg : 0 ≤ Real.sqrt Real.pi * Real.pi / x ^ 3 := by positivity
    calc
      Real.sqrt Real.pi * Real.pi / x ^ 3 * heightDensity (Real.pi / x)
          ≤ Real.sqrt Real.pi * Real.pi / x ^ 3 * |heightDensity (Real.pi / x)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hfac_nonneg
      _ = (Real.sqrt Real.pi * Real.pi / Real.pi ^ 3) *
            ((Real.pi / x) ^ 3 * |heightDensity (Real.pi / x)|) := by
        rw [div_pow]
        field_simp [hpi.ne', hx.ne']
      _ ≤ heightDensity 2 := hbound.le
  obtain ⟨K, hK_mem, hK_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_trans hA2 h2B))
      (continuousOn_heightDensity hA_pos)
  have hK_pos : K ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_of_lt_of_le hA_pos hK_mem.1)
  have h2_le_K : heightDensity 2 ≤ heightDensity K := hK_max ⟨hA2, h2B⟩
  refine ⟨K, hK_pos, ?_⟩
  intro x hx
  by_cases h1 : x ≤ A
  · exact le_trans (hlo x hx h1) h2_le_K
  · by_cases h2 : B ≤ x
    · exact le_trans (hhi x h2) h2_le_K
    · exact hK_max ⟨le_of_not_ge h1, le_of_not_ge h2⟩
