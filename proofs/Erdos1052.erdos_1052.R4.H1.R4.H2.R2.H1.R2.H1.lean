import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2

-- Step Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R4.H2.R2.H1.R2
-- Credit: @josusanmartin
-- Each p in T has exponent 1, so p + 1 is a factor of the unitary divisor product 2 n, and a common prime of p + 1 and a prime of S would be 2 or have exponent at least 2.

-- The first three helper lemmas (the unitary divisor sum as a product over prime powers) are adapted from
-- proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R1.H1.lean in this repository.
lemma oma_ppe (n : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.support_factorization]
  first
    | exact Nat.factorization_prod_pow_eq_self hn
    | exact Nat.prod_factorization_pow_eq_self hn

lemma oma_g_pf (e : ℕ → ℕ) : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → (∀ p ∈ T, e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a T ha ih =>
    intro hT he
    have hap : a.Prime := hT a (Finset.mem_insert_self a T)
    have hT' : ∀ p ∈ T, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have he' : ∀ p ∈ T, e p ≠ 0 := fun p hp => he p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT' p hp).ne_zero),
      Nat.primeFactors_pow _ (he a (Finset.mem_insert_self a T)), hap.primeFactors, ih hT' he']
    exact (Finset.insert_eq a T).symm

lemma oma_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  have hn0 : n ≠ 0 := hn.ne'
  have hPp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hPe : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp => by
    have h := Nat.mem_primeFactors.mp hp
    exact (h.1.factorization_pos_of_dvd h.2.2 h.2.1).ne'
  have hU : ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    have hins : (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
        insert n (Erdos1052.properUnitaryDivisors n) := by
      unfold Erdos1052.properUnitaryDivisors
      rw [← Finset.Ico_insert_right hn, Finset.filter_insert,
        if_pos ⟨dvd_rfl, by rw [Nat.div_self hn]; exact Nat.coprime_one_right n⟩]
    rw [hins, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), add_comm]
  have key : ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, p ^ n.factorization p =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d := by
    refine Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      try simp only [Finset.mem_coe] at hT ⊢
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      have hsd := Finset.prod_sdiff (f := fun p => p ^ n.factorization p) hT'
      rw [oma_ppe n hn0] at hsd
      have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hPp p (hT' hp)).pos _
      have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
      have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
          ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hapos hsd.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hq' := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (hPp p (hT' hp)) (hPp q hq'.1)
        (fun h => hq'.2 (h ▸ hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd ⊢
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd'.2.1 hn0)
    · intro T hT
      try simp only [Finset.mem_coe] at hT
      have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
      exact oma_g_pf n.factorization T (fun p hp => hPp p (hT' hp)) (fun p hp => hPe p (hT' hp))
    · intro d hd
      try simp only [Finset.mem_coe] at hd
      obtain ⟨hd1, hdn, hcop⟩ := Finset.mem_filter.mp hd
      have hd1' := (Finset.mem_Icc.mp hd1).1
      have hd0 : d ≠ 0 := by omega
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdn) (by omega)).ne'
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
      have hfe : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hnot : ¬ p ∣ n / d := by
          intro h
          have h1 := Nat.dvd_gcd hpd h
          rw [Nat.Coprime.gcd_eq_one hcop] at h1
          exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
        conv_lhs => rw [hnd]
        rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
      calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
          = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl (fun p hp => by rw [hfe p hp])
        _ = d := oma_ppe d hd0
    · intro T _
      rfl
  rw [hU, ← key, Finset.prod_one_add]

lemma oma_prod_eq (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← oma_usum n hn.2, hn.1]
  ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R2.H1 := by
  intro n S T hn
  have hS : ∀ p ∈ S, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hT : ∀ p ∈ T, p ∈ S ∧ ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q := by
    intro p hp
    exact Finset.mem_filter.mp hp
  refine ⟨?_, ?_⟩
  · rw [← oma_prod_eq n hn]
    have hsub : T ⊆ n.primeFactors := fun p hp => (hS p (hT p hp).1).1
    calc ∏ p ∈ T, (p + 1) = ∏ p ∈ T, (1 + p ^ n.factorization p) :=
          Finset.prod_congr rfl (fun p hp => by rw [(hS p (hT p hp).1).2.2]; ring)
      _ ∣ _ := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  · refine Nat.Coprime.prod_left (fun p hp => Nat.Coprime.prod_right (fun s hs => ?_))
    obtain ⟨hsn, hs2, hs1⟩ := hS s hs
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hsn
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hsp]
    intro hdv
    have hmem : s ∈ (p + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hsp, hdv, by omega⟩
    rcases (hT p hp).2 s hmem with h | h
    · exact hs2 h
    · omega
