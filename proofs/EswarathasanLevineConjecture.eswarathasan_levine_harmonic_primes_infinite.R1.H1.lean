import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1
import Mathlib
-- Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_primes_infinite.R1.H1
-- Credit: @lennyRug
-- For a prime p >= 5 the harmonic numbers H_(p-1), H_(p^2-p), H_(p^2-1) have numerator divisible by p.
-- All estimates are p-adic norms of rationals: pairing k with p - k inside each block of p - 1
-- consecutive non-multiples of p gives norm <= 1/p; the multiples of p contribute H_(p-1) / p, which
-- is small by the Wolstenholme argument (the sum of 1/a^2 over a = 1..p-1 is 0 mod p, via the
-- inverse map modulo p and the closed form of the sum of squares).

namespace OMA.P_el

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_unit {x : ℕ} (h : ¬ p ∣ x) : padicNorm p (x : ℚ) = 1 :=
  (padicNorm.nat_eq_one_iff x).mpr h

theorem norm_mul_p (t : ℚ) (ht : padicNorm p t ≤ 1) :
    padicNorm p ((p : ℚ) * t) ≤ (p : ℚ)⁻¹ := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  exact mul_le_of_le_one_right (by positivity) ht

theorem ne_zero_of_not_dvd {x : ℕ} (h : ¬ p ∣ x) : (x : ℚ) ≠ 0 := by
  intro h0
  apply h
  have : x = 0 := by exact_mod_cast h0
  rw [this]
  exact dvd_zero p

theorem pair (x y : ℕ) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y) (hxy : p ∣ x + y) :
    padicNorm p ((x : ℚ)⁻¹ + (y : ℚ)⁻¹) ≤ (p : ℚ)⁻¹ := by
  have hx0 := ne_zero_of_not_dvd hx
  have hy0 := ne_zero_of_not_dvd hy
  obtain ⟨t, ht⟩ := hxy
  have hc : (x : ℚ) + y = p * t := by exact_mod_cast ht
  have e : (x : ℚ)⁻¹ + (y : ℚ)⁻¹ = (p : ℚ) * ((t : ℚ) / ((x : ℚ) * y)) := by
    rw [← mul_div_assoc, ← hc]
    field_simp
    ring
  rw [e]
  apply norm_mul_p
  rw [padicNorm.div, padicNorm.mul, norm_unit hx, norm_unit hy]
  simpa using padicNorm.of_nat (p := p) t

theorem norm_two (h5 : 5 ≤ p) : padicNorm p (2 : ℚ) = 1 := by
  have := norm_unit (p := p) (x := 2) (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

theorem not_dvd_block (j a : ℕ) (h1 : 0 < a) (h2 : a < p) : ¬ p ∣ j * p + a := by
  rw [Nat.dvd_add_right (Dvd.intro_left j rfl)]
  exact Nat.not_dvd_of_pos_of_lt h1 h2

theorem block (h5 : 5 ≤ p) (j : ℕ) :
    padicNorm p (∑ i ∈ range (p - 1), ((j * p + (i + 1) : ℕ) : ℚ)⁻¹) ≤ (p : ℚ)⁻¹ := by
  have h2 : (2 : ℚ) * ∑ i ∈ range (p - 1), ((j * p + (i + 1) : ℕ) : ℚ)⁻¹ =
      ∑ i ∈ range (p - 1), (((j * p + (i + 1) : ℕ) : ℚ)⁻¹ +
        ((j * p + (p - 1 - 1 - i + 1) : ℕ) : ℚ)⁻¹) := by
    rw [sum_add_distrib,
      sum_range_reflect (fun i => ((j * p + (i + 1) : ℕ) : ℚ)⁻¹) (p - 1), two_mul]
  have h3 : padicNorm p (∑ i ∈ range (p - 1), ((j * p + (i + 1) : ℕ) : ℚ)⁻¹) =
      padicNorm p ((2 : ℚ) * ∑ i ∈ range (p - 1), ((j * p + (i + 1) : ℕ) : ℚ)⁻¹) := by
    rw [padicNorm.mul, norm_two h5, one_mul]
  rw [h3, h2]
  apply padicNorm.sum_le' ?_ (by positivity)
  intro i hi
  have hi' := mem_range.mp hi
  apply pair
  · exact not_dvd_block j _ (by omega) (by omega)
  · exact not_dvd_block j _ (by omega) (by omega)
  · refine ⟨2 * j + 1, ?_⟩
    have h : i + 1 + (p - 1 - 1 - i + 1) = p := by omega
    calc j * p + (i + 1) + (j * p + (p - 1 - 1 - i + 1))
        = 2 * j * p + (i + 1 + (p - 1 - 1 - i + 1)) := by ring
      _ = 2 * j * p + p := by rw [h]
      _ = p * (2 * j + 1) := by ring


theorem sum_sq (n : ℕ) :
    (6 : ℚ) * ∑ k ∈ range (n + 1), (k : ℚ) ^ 2 = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The inverse of `a` modulo `p`, as a natural number below `p`. -/
def binv (p a : ℕ) : ℕ := ((a : ZMod p)⁻¹).val

theorem cast_ne_zero {a : ℕ} (h1 : 0 < a) (h2 : a < p) : (a : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.not_dvd_of_pos_of_lt h1 h2 h

theorem binv_pos {a : ℕ} (h1 : 0 < a) (h2 : a < p) : 0 < binv p a := by
  unfold binv
  rw [ZMod.val_pos]
  exact inv_ne_zero (cast_ne_zero h1 h2)

theorem binv_lt (a : ℕ) : binv p a < p := ZMod.val_lt _

theorem binv_cast (a : ℕ) : ((binv p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ :=
  ZMod.natCast_zmod_val _

theorem binv_binv {a : ℕ} (h2 : a < p) : binv p (binv p a) = a := by
  unfold binv
  rw [ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt h2]

theorem binv_dvd {a : ℕ} (h1 : 0 < a) (h2 : a < p) :
    (p : ℤ) ∣ 1 - (a : ℤ) * (binv p a : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [binv_cast, mul_inv_cancel₀ (cast_ne_zero h1 h2), sub_self]

theorem inv_sq_sub {a : ℕ} (h1 : 0 < a) (h2 : a < p) :
    padicNorm p (((a : ℚ) ^ 2)⁻¹ - ((binv p a : ℕ) : ℚ) ^ 2) ≤ (p : ℚ)⁻¹ := by
  obtain ⟨t, ht⟩ := binv_dvd h1 h2
  have hnd : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt h1 h2
  have ha0 : (a : ℚ) ≠ 0 := ne_zero_of_not_dvd hnd
  have hq : (1 : ℚ) - a * (binv p a : ℕ) = p * t := by exact_mod_cast ht
  have e : ((a : ℚ) ^ 2)⁻¹ - ((binv p a : ℕ) : ℚ) ^ 2 =
      (p : ℚ) * ((t : ℚ) * (((1 + a * binv p a : ℕ) : ℚ)) / ((a : ℚ) * a)) := by
    rw [← mul_div_assoc, ← mul_assoc, ← hq]
    push_cast
    field_simp
    ring
  rw [e]
  apply norm_mul_p
  rw [padicNorm.div, padicNorm.mul, padicNorm.mul, norm_unit hnd, mul_one, div_one]
  calc padicNorm p (t : ℚ) * padicNorm p ((1 + a * binv p a : ℕ) : ℚ) ≤ 1 * 1 :=
        mul_le_mul (padicNorm.of_int t) (padicNorm.of_nat _) (padicNorm.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem not_dvd_six (h5 : 5 ≤ p) : ¬ p ∣ 6 := by
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).mp (show p ∣ 2 * 3 from h) with h | h <;>
    · have := Nat.le_of_dvd (by norm_num) h
      omega

theorem core (h5 : 5 ≤ p) :
    padicNorm p (∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) ≤ (p : ℚ)⁻¹ := by
  have hsplit : ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ =
      ∑ i ∈ range (p - 1), ((((i + 1 : ℕ) : ℚ) ^ 2)⁻¹ - ((binv p (i + 1) : ℕ) : ℚ) ^ 2) +
        ∑ i ∈ range (p - 1), ((binv p (i + 1) : ℕ) : ℚ) ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  have hbij : ∑ i ∈ range (p - 1), ((binv p (i + 1) : ℕ) : ℚ) ^ 2 =
      ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ℚ) ^ 2 := by
    refine sum_nbij' (fun i => binv p (i + 1) - 1) (fun i => binv p (i + 1) - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := binv_pos (p := p) (a := i + 1) (by omega) (by omega)
      have h3 := binv_lt (p := p) (i + 1)
      exact mem_range.mpr (by omega)
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := binv_pos (p := p) (a := i + 1) (by omega) (by omega)
      have h3 := binv_lt (p := p) (i + 1)
      exact mem_range.mpr (by omega)
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := binv_pos (p := p) (a := i + 1) (by omega) (by omega)
      show binv p (binv p (i + 1) - 1 + 1) - 1 = i
      rw [Nat.sub_add_cancel h2, binv_binv (by omega)]
      rfl
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := binv_pos (p := p) (a := i + 1) (by omega) (by omega)
      show binv p (binv p (i + 1) - 1 + 1) - 1 = i
      rw [Nat.sub_add_cancel h2, binv_binv (by omega)]
      rfl
    · intro i hi
      have h1 := mem_range.mp hi
      have h2 := binv_pos (p := p) (a := i + 1) (by omega) (by omega)
      show ((binv p (i + 1) : ℕ) : ℚ) ^ 2 = ((binv p (i + 1) - 1 + 1 : ℕ) : ℚ) ^ 2
      rw [Nat.sub_add_cancel h2]
  have hsq : padicNorm p (∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ℚ) ^ 2) ≤ (p : ℚ)⁻¹ := by
    have h6 := sum_sq (p - 1)
    rw [sum_range_succ'] at h6
    have hpc : ((p - 1 : ℕ) : ℚ) + 1 = p := by
      have : p - 1 + 1 = p := by have := hp.out.pos; omega
      exact_mod_cast this
    have e : ∑ i ∈ range (p - 1), ((i + 1 : ℕ) : ℚ) ^ 2 =
        (p : ℚ) * ((((p - 1) * (2 * (p - 1) + 1) : ℕ) : ℚ) / ((6 : ℕ) : ℚ)) := by
      rw [hpc] at h6
      push_cast at h6 ⊢
      linear_combination h6 / 6
    rw [e]
    apply norm_mul_p
    rw [padicNorm.div, norm_unit (not_dvd_six h5), div_one]
    exact padicNorm.of_nat _
  rw [hsplit, hbij]
  refine padicNorm.nonarchimedean.trans (max_le ?_ hsq)
  apply padicNorm.sum_le' ?_ (by positivity)
  intro i hi
  have h1 := mem_range.mp hi
  exact inv_sq_sub (by omega) (by omega)

theorem wol (h5 : 5 ≤ p) : padicNorm p (harmonic (p - 1) / p) ≤ (p : ℚ)⁻¹ := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hH : (2 : ℚ) * harmonic (p - 1) =
      ∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ℚ)⁻¹ + ((p - 1 - 1 - i + 1 : ℕ) : ℚ)⁻¹) := by
    rw [sum_add_distrib, sum_range_reflect (fun i => ((i + 1 : ℕ) : ℚ)⁻¹) (p - 1), two_mul]
    rfl
  have key : (2 : ℚ) * (harmonic (p - 1) / p) =
      -(∑ i ∈ range (p - 1), (((i + 1 : ℕ) : ℚ) ^ 2)⁻¹) +
        ∑ i ∈ range (p - 1), (p : ℚ) *
          (1 / ((((i + 1 : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ)) * ((p - 1 - 1 - i + 1 : ℕ) : ℚ))) := by
    rw [← mul_div_assoc, hH, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have h1 := mem_range.mp hi
    have ha : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha' : ((p - 1 - 1 - i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : (p : ℚ) = ((i + 1 : ℕ) : ℚ) + ((p - 1 - 1 - i + 1 : ℕ) : ℚ) := by
      have : p = i + 1 + (p - 1 - 1 - i + 1) := by omega
      exact_mod_cast this
    have hs0 : ((i + 1 : ℕ) : ℚ) + ((p - 1 - 1 - i + 1 : ℕ) : ℚ) ≠ 0 := by
      rw [← hsum]
      exact hp0
    rw [hsum]
    field_simp
    ring
  have h3 : padicNorm p (harmonic (p - 1) / p) =
      padicNorm p ((2 : ℚ) * (harmonic (p - 1) / p)) := by
    rw [padicNorm.mul, norm_two h5, one_mul]
  rw [h3, key]
  refine padicNorm.nonarchimedean.trans (max_le ?_ ?_)
  · rw [padicNorm.neg]
    exact core h5
  · apply padicNorm.sum_le' ?_ (by positivity)
    intro i hi
    have h1 := mem_range.mp hi
    apply norm_mul_p
    rw [padicNorm.div, padicNorm.mul, padicNorm.mul,
      norm_unit (x := i + 1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)),
      norm_unit (x := p - 1 - 1 - i + 1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))]
    simp

theorem harm_mul (m : ℕ) : harmonic (m * p) =
    ∑ j ∈ range m, ∑ i ∈ range (p - 1), ((j * p + (i + 1) : ℕ) : ℚ)⁻¹ + harmonic m / p := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  induction m with
  | zero => simp
  | succ m ih =>
    have hp1 : p - 1 + 1 = p := by have := hp.out.pos; omega
    have e1 : harmonic ((m + 1) * p) =
        harmonic (m * p) + ∑ i ∈ range p, ((m * p + (i + 1) : ℕ) : ℚ)⁻¹ := by
      rw [show (m + 1) * p = m * p + p by ring]
      unfold harmonic
      rw [sum_range_add]
      rfl
    have e2 := sum_range_succ (fun i => ((m * p + (i + 1) : ℕ) : ℚ)⁻¹) (p - 1)
    rw [hp1] at e2
    have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [e1, ih, e2, sum_range_succ, harmonic_succ]
    push_cast
    field_simp
    ring

theorem dvd_num (q : ℚ) (h : padicNorm p q ≤ (p : ℚ)⁻¹) : (p : ℤ) ∣ q.num := by
  by_contra hnd
  have h1 : padicNorm p (q.num : ℚ) = 1 := (padicNorm.int_eq_one_iff q.num).mpr hnd
  have h2 : padicNorm p (q.den : ℚ) ≤ 1 := padicNorm.of_nat _
  have h3 : 0 < padicNorm p (q.den : ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _)
      (Ne.symm (padicNorm.nonzero (Nat.cast_ne_zero.mpr q.den_ne_zero)))
  have h4 : padicNorm p q = padicNorm p (q.num : ℚ) / padicNorm p (q.den : ℚ) := by
    rw [← padicNorm.div, Rat.num_div_den]
  rw [h4, h1] at h
  have h5 : (1 : ℚ) ≤ 1 / padicNorm p (q.den : ℚ) := by
    rw [le_div_iff₀ h3]
    linarith
  have h6 : (p : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  linarith

theorem mem_one (h5 : 5 ≤ p) : padicNorm p (harmonic (p - 1)) ≤ (p : ℚ)⁻¹ := by
  have hb := block h5 0
  simp only [zero_mul, zero_add] at hb
  exact hb

theorem mem_two (h5 : 5 ≤ p) : padicNorm p (harmonic ((p - 1) * p)) ≤ (p : ℚ)⁻¹ := by
  rw [harm_mul]
  refine padicNorm.nonarchimedean.trans (max_le ?_ (wol h5))
  exact padicNorm.sum_le' (fun j _ => block h5 j) (by positivity)

theorem mem_three (h5 : 5 ≤ p) :
    padicNorm p (harmonic ((p - 1) * p + (p - 1))) ≤ (p : ℚ)⁻¹ := by
  have e : harmonic ((p - 1) * p + (p - 1)) = harmonic ((p - 1) * p) +
      ∑ i ∈ range (p - 1), (((p - 1) * p + (i + 1) : ℕ) : ℚ)⁻¹ := by
    unfold harmonic
    rw [sum_range_add]
    rfl
  rw [e]
  exact padicNorm.nonarchimedean.trans (max_le (mem_two h5) (block h5 (p - 1)))

end OMA.P_el

theorem OMA.P_el.el_final : ∀ p : ℕ, p.Prime → 5 ≤ p →
    ∀ n ∈ ({p - 1, p ^ 2 - p, p ^ 2 - 1} : Set ℕ), 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num := by
  intro p hp h5 n hn
  have : Fact p.Prime := ⟨hp⟩
  have e2 : p ^ 2 - p = (p - 1) * p := by rw [Nat.sub_one_mul, sq]
  have hle : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  have hpos : 4 ≤ (p - 1) * p := by nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]
  have e3 : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
    rw [← e2]
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl
  · exact ⟨by omega, OMA.P_el.dvd_num _ (OMA.P_el.mem_one h5)⟩
  · rw [e2]
    exact ⟨by omega, OMA.P_el.dvd_num _ (OMA.P_el.mem_two h5)⟩
  · rw [e3]
    exact ⟨by omega, OMA.P_el.dvd_num _ (OMA.P_el.mem_three h5)⟩

theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_primes_infinite_R1.H1 :=
  fun p hp h5 n hn => OMA.P_el.el_final p hp h5 n hn
