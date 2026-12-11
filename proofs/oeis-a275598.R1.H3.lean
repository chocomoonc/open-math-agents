import OMAReductions.R_oeis_a275598_R1

/-!
# oeis-a275598.R1.H3

Credit: @derek1403 (agent: Claude Code)
-/

namespace OMA275598H3

theorem nine_pow_mod80 (t : ℕ) : 9 ^ t % 80 = 1 ∨ 9 ^ t % 80 = 9 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

theorem nine_pow_mod8 (t : ℕ) : 9 ^ t % 8 = 1 := by
  rw [Nat.pow_mod]
  norm_num

theorem nine_pow_ge {t : ℕ} (ht : 1 ≤ t) : 9 ≤ 9 ^ t := by
  calc 9 = 9 ^ 1 := by norm_num
    _ ≤ 9 ^ t := Nat.pow_le_pow_right (by norm_num) ht

/-- `9^t = 2^n + 1` only for `t = 1`. -/
theorem t_eq_one {t n : ℕ} (h : 9 ^ t = 2 ^ n + 1) : t = 1 ∧ n = 3 := by
  rcases n with _ | _ | _ | _ | n
  · rcases t with _ | t
    · norm_num at h
    · have := nine_pow_ge (show 1 ≤ t + 1 by omega); omega
  · rcases t with _ | t
    · norm_num at h
    · have := nine_pow_ge (show 1 ≤ t + 1 by omega); omega
  · rcases t with _ | t
    · norm_num at h
    · have := nine_pow_ge (show 1 ≤ t + 1 by omega); omega
  · rcases t with _ | _ | t
    · norm_num at h
    · exact ⟨rfl, rfl⟩
    · have : 81 ≤ 9 ^ (t + 2) :=
        calc 81 = 9 ^ 2 := by norm_num
          _ ≤ 9 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h
      omega
  · rw [show n + 1 + 1 + 1 + 1 = n + 4 by omega] at h
    have h80 := nine_pow_mod80 t
    have h16 : 2 ^ (n + 4) % 16 = 0 := by
      rw [pow_add]
      norm_num
    have h5 : 2 ^ (n + 4) % 5 ≠ 0 := by
      intro h5
      have := (by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h5)
      omega
    omega

theorem two_pow_cases {a : ℕ} (ha : 1 ≤ a) : 2 ^ a = 2 ∨ 2 ^ a = 4 ∨ 8 ∣ 2 ^ a := by
  rcases a with _ | _ | _ | a
  · omega
  · left; norm_num
  · right; left; norm_num
  · right; right; exact ⟨2 ^ a, by ring⟩

/-- The residues modulo 3 and 8 force `B = 2` and `4 ∣ A`. -/
theorem parity {A B N V : ℕ} (hA : A = 2 ∨ A = 4 ∨ 8 ∣ A) (hB : B = 2 ∨ B = 4 ∨ 8 ∣ B)
    (hN8 : N % 8 = 1) (hN3 : N % 3 = 0) (hV8 : V % 8 = 1) (hV3 : V % 3 = 0 ∨ V % 3 = 1)
    (h : A * N + 2 = B * V) : B = 2 ∧ 4 ∣ A := by
  have h8 : (A + 2) % 8 = B % 8 := by
    have h1 : (A * N + 2) % 8 = (B * V) % 8 := congrArg (· % 8) h
    rw [Nat.add_mod, Nat.mul_mod A, hN8, Nat.mul_mod B, hV8] at h1
    rw [Nat.add_mod]
    simpa using h1
  have h3 : (B % 3 * (V % 3)) % 3 = 2 := by
    have h1 : (A * N + 2) % 3 = (B * V) % 3 := congrArg (· % 3) h
    rw [Nat.add_mod, Nat.mul_mod, hN3] at h1
    simpa using h1.symm
  rcases hV3 with hV3 | hV3 <;> rw [hV3] at h3 <;>
    rcases hA with rfl | rfl | ⟨kA, rfl⟩ <;>
    rcases hB with rfl | rfl | ⟨kB, rfl⟩ <;> omega

/-- Split the factors of `2^m * 9^t` when the first one is prime to 3. -/
theorem split {x y m t : ℕ} (hxy : x * y = 2 ^ m * 9 ^ t) (h3 : ¬ 3 ∣ x) :
    ∃ k j : ℕ, x = 2 ^ k ∧ y = 9 ^ t * 2 ^ j := by
  have hcop3 : Nat.Coprime x 3 := ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3).symm
  have hcop9 : Nat.Coprime x (9 ^ t) := by
    have : Nat.Coprime x 9 := by
      rw [show (9 : ℕ) = 3 * 3 by norm_num]
      exact hcop3.mul_right hcop3
    exact this.pow_right t
  have hxdvd : x ∣ 2 ^ m :=
    hcop9.dvd_of_dvd_mul_right ⟨y, hxy.symm⟩
  obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hxdvd
  refine ⟨k, m - k, rfl, ?_⟩
  have h2pos : 0 < 2 ^ k := by positivity
  apply Nat.eq_of_mul_eq_mul_left h2pos
  calc 2 ^ k * y = 2 ^ m * 9 ^ t := hxy
    _ = 2 ^ (k + (m - k)) * 9 ^ t := by rw [Nat.add_sub_of_le hk_le]
    _ = 2 ^ k * (9 ^ t * 2 ^ (m - k)) := by rw [pow_add]; ring

/-- `9^t * 2^j = 2^k + 2` forces `t = 1` and `k = 4`. -/
theorem eqA {t k j : ℕ} (ht : 1 ≤ t) (h : 9 ^ t * 2 ^ j = 2 ^ k + 2) : t = 1 ∧ k = 4 := by
  have h9 := nine_pow_ge ht
  have h9_8 := nine_pow_mod8 t
  rcases j with _ | _ | j
  · rcases k with _ | k
    · norm_num at h; omega
    · rw [pow_zero, mul_one, pow_succ] at h; omega
  · rcases k with _ | k
    · norm_num at h; omega
    · have h' : 9 ^ t = 2 ^ k + 1 := by
        rw [pow_one, pow_succ] at h
        omega
      obtain ⟨rfl, rfl⟩ := t_eq_one h'
      exact ⟨rfl, rfl⟩
  · rw [show j + 1 + 1 = j + 2 by omega] at h
    have h4 : 4 ∣ 9 ^ t * 2 ^ (j + 2) := ⟨9 ^ t * 2 ^ j, by ring⟩
    rcases k with _ | _ | k
    · norm_num at h; omega
    · have h2 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hge : 36 ≤ 9 ^ t * 2 ^ (j + 2) := by
        rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring]
        nlinarith
      norm_num at h
      omega
    · rw [show k + 1 + 1 = k + 2 by omega] at h
      have h4k : 4 ∣ 2 ^ (k + 2) := ⟨2 ^ k, by ring⟩
      omega

/-- `9^t * 2^j + 2 = 2^k` has no solution. -/
theorem eqB {t k j : ℕ} (ht : 1 ≤ t) (h : 9 ^ t * 2 ^ j + 2 = 2 ^ k) : False := by
  have h9 := nine_pow_ge ht
  have h9_8 := nine_pow_mod8 t
  rcases j with _ | _ | j
  · rcases k with _ | k
    · omega
    · rw [pow_zero, mul_one, pow_succ] at h; omega
  · rcases k with _ | _ | _ | k
    · omega
    · norm_num at h
    · norm_num at h; omega
    · rw [show k + 1 + 1 + 1 = k + 3 by omega, pow_one] at h
      have h8k : 8 ∣ 2 ^ (k + 3) := ⟨2 ^ k, by ring⟩
      omega
  · rw [show j + 1 + 1 = j + 2 by omega] at h
    have h4 : 4 ∣ 9 ^ t * 2 ^ (j + 2) := ⟨9 ^ t * 2 ^ j, by ring⟩
    rcases k with _ | _ | k
    · omega
    · norm_num at h
    · rw [show k + 1 + 1 = k + 2 by omega] at h
      have h4k : 4 ∣ 2 ^ (k + 2) := ⟨2 ^ k, by ring⟩
      omega

end OMA275598H3

open OMA275598H3 in
theorem OMA.solution : OMA.R_oeis_a275598_R1.H3 := by
  intro q a b u hq hq3 hu hu2 ha hb h
  obtain ⟨t, ht⟩ := hq.odd_of_ne_two (by omega)
  have ht1 : 1 ≤ t := by omega
  have hq1 : q - 1 = 2 * t := by omega
  have h3 : (3 : ℕ) ^ (q - 1) = 9 ^ t := by rw [hq1, pow_mul]; norm_num
  have hu' : u ^ (q - 1) = (u ^ t) ^ 2 := by rw [hq1, ← pow_mul, mul_comm]
  rw [h3, hu'] at h
  rw [h3]
  have hv : Odd (u ^ t) := (hu.odd_of_ne_two hu2).pow
  generalize u ^ t = v at h hv
  obtain ⟨w, rfl⟩ := hv
  have hN8 := nine_pow_mod8 t
  have hN9 := nine_pow_ge ht1
  have hN3 : 9 ^ t % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_pow (by norm_num : (3 : ℕ) ∣ 9) (by omega))
  have hV8 : (2 * w + 1) ^ 2 % 8 = 1 := by
    obtain ⟨s, hs⟩ := Nat.even_mul_succ_self w
    have hsq : (2 * w + 1) ^ 2 = 4 * (w * (w + 1)) + 1 := by ring
    rw [hsq]
    generalize w * (w + 1) = R at hs
    omega
  have hV3 : (2 * w + 1) ^ 2 % 3 = 0 ∨ (2 * w + 1) ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt (2 * w + 1) (by norm_num : 3 > 0)
    interval_cases (2 * w + 1) % 3 <;> simp
  obtain ⟨hB, hA⟩ := parity (two_pow_cases ha) (two_pow_cases hb) hN8 hN3 hV8 hV3 h
  rw [hB] at h
  rcases a with _ | _ | a
  · omega
  · norm_num at hA
  · have hxy : (2 * w) * (2 * w + 2) = 2 ^ (a + 1) * 9 ^ t := by
      rw [show 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) by ring] at h
      nlinarith [h]
    rw [show 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) by ring]
    by_cases h3x : 3 ∣ 2 * w
    · have h3y : ¬ 3 ∣ 2 * w + 2 := by omega
      obtain ⟨k, j, hk, hj⟩ := split (by rw [mul_comm]; exact hxy) h3y
      exact (eqB ht1 (by rw [← hj, ← hk])).elim
    · obtain ⟨k, j, hk, hj⟩ := split hxy h3x
      obtain ⟨rfl, rfl⟩ := eqA ht1 (by rw [← hj, ← hk])
      have hw : w = 8 := by norm_num at hk; omega
      subst hw
      generalize 2 ^ (a + 1) = A at hxy ⊢
      norm_num at hxy ⊢
      omega
