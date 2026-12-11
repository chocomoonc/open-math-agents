import OMAStatements.S_oeis_a225855
import Mathlib

open Polynomial

namespace OMA.W232

lemma dsum_double (m : ℕ) : (Nat.digits 2 (2*m)).sum = (Nat.digits 2 m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right]

lemma dsum_double_add_one (m : ℕ) : (Nat.digits 2 (2*m+1)).sum = (Nat.digits 2 m).sum + 1 := by
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2*m+1) % 2 = 1 := by omega
  have h2 : (2*m+1) / 2 = m := by omega
  rw [h1, h2, List.sum_cons]; ring

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (j : ℕ) :
    ∑ m ∈ Finset.range (2*j), f m = ∑ m ∈ Finset.range j, (f (2*m) + f (2*m+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    abel

lemma R_eq (k : ℕ) : ∀ Z : ℤ[X], ∑ m ∈ Finset.range (2^k), C ((-1:ℤ)^(Nat.digits 2 m).sum) * Z^m
    = ∏ j ∈ Finset.range k, (1 - Z^(2^j)) := by
  induction k with
  | zero => intro Z; simp
  | succ k ih =>
    intro Z
    rw [pow_succ, mul_comm, sum_range_two_mul, Finset.prod_range_succ']
    have e := ih (Z^2)
    calc _ = (∑ m ∈ Finset.range (2^k), C ((-1:ℤ)^(Nat.digits 2 m).sum) * (Z^2)^m) * (1 - Z) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [dsum_double, dsum_double_add_one, pow_succ, map_mul]
          simp only [map_neg, map_one]
          ring
      _ = _ := by
          rw [e]
          simp only [pow_zero, pow_one]
          congr 1
          refine Finset.prod_congr rfl (fun j _ => ?_)
          rw [← pow_mul, pow_succ, mul_comm]

noncomputable def L (d : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun e => if d ∣ e then LinearMap.id else 0)

lemma L_monomial (d e : ℕ) (c : ℤ) : L d (monomial e c) = if d ∣ e then c else 0 := by
  simp only [L, Polynomial.lsum_apply]
  rw [Polynomial.sum_monomial_index]
  · split_ifs <;> simp
  · split_ifs <;> simp

lemma L_mul_sub (d : ℕ) (r : ℤ[X]) : L d ((X^d - 1) * r) = 0 := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
  | monomial e c =>
    rw [sub_mul, one_mul, X_pow_mul_monomial, map_sub, L_monomial, L_monomial]
    by_cases h : d ∣ e
    · rw [if_pos h, if_pos ((Nat.dvd_add_right h).2 (dvd_refl d))]; simp
    · rw [if_neg h, if_neg (fun h' => h ((Nat.dvd_add_left (dvd_refl d)).1 h'))]; simp

lemma key (p : ℕ) (hp : p.Prime) : ∃ h : ℤ[X], (1 - X)^p = (1 - X^p) + (p:ℤ[X]) * ((X - 1) * h) := by
  have := Fact.mk hp
  set f : ℤ[X] := (1 - X)^p - (1 - X^p) with hf
  have hmap : f.map (Int.castRingHom (ZMod p)) = 0 := by
    rw [hf, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X, sub_pow_char, one_pow, sub_self]
  have hdvd : C (p:ℤ) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    have := congrArg (fun g => Polynomial.coeff g i) hmap
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
  obtain ⟨g, hg⟩ := hdvd
  have hg1 : g.IsRoot 1 := by
    have h0 : eval 1 f = 0 := by rw [hf]; simp [hp.ne_zero]
    rw [hg, eval_mul, eval_C] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (by exact_mod_cast hp.ne_zero)
    · exact h
  have : X - C 1 ∣ g := Polynomial.dvd_iff_isRoot.2 hg1
  obtain ⟨h, hh⟩ := this
  refine ⟨h, ?_⟩
  have e2 : (p:ℤ[X]) = C (p:ℤ) := by simp
  rw [show (X - 1 : ℤ[X]) = X - C 1 by simp, ← hh, e2, ← hg, hf]
  ring

lemma key' (p : ℕ) (hp : p.Prime) (Y : ℤ[X]) :
    ∃ h : ℤ[X], (1 - Y)^p = (1 - Y^p) + (p:ℤ[X]) * ((Y - 1) * h) := by
  obtain ⟨h, hh⟩ := key p hp
  refine ⟨aeval Y h, ?_⟩
  have := congrArg (aeval Y) hh
  simpa using this

lemma fleck (p : ℕ) (hp : p.Prime) (Y : ℤ[X]) (k : ℕ) :
    ∃ q r : ℤ[X], (1 - Y)^(1 + k*(p-1)) = (p:ℤ[X])^k * ((1 - Y) * q) + (Y^p - 1) * r := by
  obtain ⟨h, hh⟩ := key' p hp Y
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  simp only [Nat.add_sub_cancel] at *
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    obtain ⟨q, r, e⟩ := ih
    refine ⟨-(q*h), r*(1-Y)^p' - (((p'+1:ℕ):ℤ[X]))^k*q, ?_⟩
    rw [show 1 + (k+1)*p' = (1 + k*p') + p' by ring, pow_add, e]
    linear_combination ((((p'+1:ℕ):ℤ[X]))^k*q) * hh

lemma fleck' (p : ℕ) (hp : p.Prime) (Y : ℤ[X]) (t k : ℕ) (ht : 1 + k*(p-1) ≤ t) :
    ∃ q r : ℤ[X], (1 - Y)^t = (p:ℤ[X])^k * q + (Y^p - 1) * r := by
  obtain ⟨q, r, e⟩ := fleck p hp Y k
  refine ⟨(1-Y)^(t - (1 + k*(p-1))) * ((1 - Y) * q), (1-Y)^(t - (1 + k*(p-1))) * r, ?_⟩
  rw [show t = (t - (1 + k*(p-1))) + (1 + k*(p-1)) by omega, pow_add, e]
  simp only [Nat.add_sub_cancel]
  ring

theorem aux (a : ℕ → ℤ)
    (ha : ∀ n, a n = ∑ m ∈ (Finset.range (2 ^ n)).filter (fun m => n ∣ m), (-1 : ℤ) ^ (Nat.digits 2 m).sum) :
    ∀ i p : ℕ, 0 < i → p.Prime → (p : ℤ) ^ (2 ^ i) ∣ a (2 ^ i * p) := by
  intro i p hi hp
  set n := 2^i * p with hn
  have hLa : a n = L n (∏ j ∈ Finset.range n, (1 - X^(2^j))) := by
    rw [ha, ← R_eq, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Polynomial.C_mul_X_pow_eq_monomial, L_monomial]
  set Y : ℤ[X] := X^(2^i) with hY
  have hin : i ≤ n := by
    have := Nat.lt_two_pow_self (n := i)
    have : 2^i ≤ n := Nat.le_mul_of_pos_right _ hp.pos
    omega
  have hdiv : (1 - Y)^(n - i) ∣ ∏ j ∈ Finset.range n, (1 - X^(2^j)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hin]
    apply Dvd.dvd.mul_left
    have : (1 - Y)^(n - i) = ∏ j ∈ Finset.Ico i n, (1 - Y) := by
      rw [Finset.prod_const, Nat.card_Ico]
    rw [this]
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    rw [Finset.mem_Ico] at hj
    have : X^(2^j) = Y^(2^(j-i)) := by
      rw [hY, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.1]
    rw [this]
    have := sub_dvd_pow_sub_pow (1:ℤ[X]) Y (2^(j-i))
    rwa [one_pow] at this
  obtain ⟨g, hg⟩ := hdiv
  have ht : 1 + 2^i*(p-1) ≤ n - i := by
    have h1 := Nat.lt_two_pow_self (n := i)
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [hn, Nat.add_sub_cancel, mul_add, mul_one]
    omega
  obtain ⟨q, r, e⟩ := fleck' p hp Y (n - i) (2^i) ht
  have hYp : Y^p = X^n := by rw [hY, ← pow_mul]
  rw [hLa, hg, e, hYp, add_mul, map_add, mul_assoc (X^n - 1), L_mul_sub, add_zero]
  have : (p:ℤ[X])^(2^i) * q * g = ((p:ℤ)^(2^i)) • (q * g) := by
    rw [Polynomial.smul_eq_C_mul]; simp [mul_assoc]
  rw [this, LinearMap.map_smul, smul_eq_mul]
  exact Dvd.intro _ rfl

end OMA.W232

theorem OMA.solution : type_of% @OMA.S_oeis_a225855.main :=
  OMA.W232.aux OMA.S_oeis_a225855.a (fun _ => rfl)
