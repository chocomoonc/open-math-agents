import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R3

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R4.H3.R3
-- Credit: @josusanmartin
-- Modulo t the product (t - 1) ... (t - L) is plus or minus L factorial, whose p-adic valuation is below that a of (2 L) factorial, while t - 1 ends in a base-p digits p - 1 so the central binomial coefficient has at least a carries.

lemma oma_desc_cong (t : ℕ) : ∀ k : ℕ, k ≤ t → ∃ c : ℤ, ((t - 1).descFactorial k : ℤ) - (-1) ^ k * (k.factorial : ℤ) = t * c := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hc⟩ := ih (by omega)
    have hcast : ((t - 1 - k : ℕ) : ℤ) = (t : ℤ) - 1 - k := by omega
    refine ⟨(-1) ^ k * (k.factorial : ℤ) + ((t : ℤ) - 1 - k) * c, ?_⟩
    rw [Nat.descFactorial_succ, Nat.factorial_succ]
    push_cast [hcast]
    rw [pow_succ]
    linear_combination ((t : ℤ) - 1 - k) * hc

lemma oma_fact_lt (p L : ℕ) (hp : p.Prime) (hpL : p ≤ 2 * L) :
    (L.factorial).factorization p < ((2 * L).factorial).factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
  have hb : Nat.log p (2 * L) < Nat.log p (2 * L) + 1 := Nat.lt_succ_self _
  have hb' : Nat.log p L < Nat.log p (2 * L) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  rw [padicValNat_factorial hb, padicValNat_factorial hb']
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.div_le_div_right (by omega)
  · refine ⟨1, ?_, ?_⟩
    · have h1 : 1 ≤ Nat.log p (2 * L) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpL)
      exact Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
    · rw [pow_one]
      have hp0 := hp.pos
      have h1 := Nat.div_add_mod L p
      have h2 := Nat.mod_lt L hp0
      have h3 : (L / p + 1) * p ≤ 2 * L := by
        rcases Nat.eq_zero_or_pos (L / p) with h | h
        · rw [h]; omega
        · have : p ≤ L := by
            by_contra hc
            push Not at hc
            rw [Nat.div_eq_of_lt hc] at h
            omega
          have e : (L / p + 1) * p = p * (L / p) + p := by ring
          omega
      have h4 : L / p + 1 ≤ 2 * L / p := (Nat.le_div_iff_mul_le hp0).mpr h3
      omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R3.H1 := by
  intro L t hL hLt hdvd p hp hpL
  have : Fact p.Prime := ⟨hp⟩
  set a := ((2 * L).factorial).factorization p with ha
  have hpa : p ^ a ∣ t := (Nat.ordProj_dvd _ p).trans hdvd
  have hlt := oma_fact_lt p L hp hpL
  rw [← ha] at hlt
  have hD0 : (t - 1).descFactorial L ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hLHS : ((t - 1).descFactorial L).factorization p < a := by
    by_contra hge
    push Not at hge
    have h1 : p ^ a ∣ (t - 1).descFactorial L :=
      (hp.pow_dvd_iff_le_factorization hD0).mpr hge
    obtain ⟨c, hc⟩ := oma_desc_cong t L hLt.le
    have h2 : ((p ^ a : ℕ) : ℤ) ∣ ((t - 1).descFactorial L : ℤ) := Int.natCast_dvd_natCast.mpr h1
    have h3 : ((p ^ a : ℕ) : ℤ) ∣ (t : ℤ) * c := (Int.natCast_dvd_natCast.mpr hpa).mul_right c
    have h4 : ((p ^ a : ℕ) : ℤ) ∣ (-1) ^ L * (L.factorial : ℤ) := by
      have := dvd_sub h2 h3
      rwa [← hc, sub_sub_cancel] at this
    have h5 : ((p ^ a : ℕ) : ℤ) ∣ (L.factorial : ℤ) := by
      rcases neg_one_pow_eq_or ℤ L with h | h <;> rw [h] at h4
      · simpa using h4
      · simpa using h4
    have h6 : p ^ a ∣ L.factorial := Int.natCast_dvd_natCast.mp h5
    have h7 := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero L)).mp h6
    omega
  have hRHS : a ≤ (t - 1).centralBinom.factorization p := by
    have hpa_le : p ^ a ≤ t := Nat.le_of_dvd (by omega) hpa
    set m := t - 1 with hm
    have e : m + m = 2 * m := by ring
    have key := padicValNat_choose' (p := p) (n := m) (k := m) (b := Nat.log p (2 * m) + 1)
      (by rw [e]; exact Nat.lt_succ_self _)
    rw [e] at key
    rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, key]
    have hsub : Finset.Ico 1 (a + 1) ⊆ (Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
        (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) := by
      intro i hi
      have hi' := Finset.mem_Ico.mp hi
      have hpi : p ^ i ∣ t := (pow_dvd_pow p (by omega)).trans hpa
      have hpi2 : 2 ≤ p ^ i := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
      have hmod : m % p ^ i = p ^ i - 1 := by
        obtain ⟨c, hc⟩ := hpi
        have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h] at hc; omega
          · exact h
        have hmc : m = p ^ i * (c - 1) + (p ^ i - 1) := by
          have : p ^ i * c = p ^ i * (c - 1) + p ^ i := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hmc, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have hlog : i ≤ Nat.log p (2 * m) := by
        apply Nat.le_log_of_pow_le hp.one_lt
        have : p ^ i ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩, by omega⟩
    have := Finset.card_le_card hsub
    simpa using this
  omega
