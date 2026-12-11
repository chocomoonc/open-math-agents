import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3

theorem OMA.aux_tele_step (T s : ℕ) (hs : 0 < s) : T / (s + 1) ^ 2 + T / (s + 1) ≤ T / s := by
  have h1 : T / (s + 1) ^ 2 ≤ T / (s * (s + 1)) :=
    Nat.div_le_div_left (by nlinarith) (Nat.mul_pos hs (Nat.succ_pos s))
  have hq : T / (s * (s + 1)) * (s * (s + 1)) ≤ T := Nat.div_mul_le_self T _
  have hu : T / (s + 1) * (s + 1) ≤ T := Nat.div_mul_le_self T _
  have hqs : T / (s * (s + 1)) * s ≤ T / (s + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos s)]
    calc T / (s * (s + 1)) * s * (s + 1) = T / (s * (s + 1)) * (s * (s + 1)) := by ring
      _ ≤ T := hq
  rw [Nat.le_div_iff_mul_le hs]
  calc (T / (s + 1) ^ 2 + T / (s + 1)) * s
      ≤ (T / (s * (s + 1)) + T / (s + 1)) * s := Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 _)
    _ = T / (s * (s + 1)) * s + T / (s + 1) * s := by ring
    _ ≤ T / (s + 1) + T / (s + 1) * s := Nat.add_le_add_right hqs _
    _ = T / (s + 1) * (s + 1) := by ring
    _ ≤ T := hu

theorem OMA.aux_tele (T B : ℕ) (hB : 0 < B) (d : ℕ) :
    ∑ k ∈ Finset.Ioc B (B + d), T / k ^ 2 + T / (B + d) ≤ T / B := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : B + (d + 1) = (B + d) + 1 := by ring
    rw [e, Finset.sum_Ioc_succ_top (by omega : B ≤ B + d)]
    have := OMA.aux_tele_step T (B + d) (by omega)
    omega

theorem OMA.aux_class_count (T d : ℕ) (hd : 0 < d) (A : Finset ℕ) (hA : A ⊆ Finset.range T)
    (hcong : ∀ x ∈ A, ∀ y ∈ A, x % d = y % d) : A.card ≤ T / d + 1 := by
  have hinj : Set.InjOn (fun t => t / d) (A : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hcong x hx y hy
    have h2 : x / d = y / d := hxy
    have e1 := Nat.div_add_mod x d
    have e2 := Nat.div_add_mod y d
    rw [h2, h1] at e1
    omega
  have hmaps : ∀ t ∈ A, (fun t => t / d) t ∈ Finset.range (T / d + 1) := by
    intro t ht
    have : t < T := Finset.mem_range.mp (hA ht)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this.le))
  have := Finset.card_le_card_of_injOn (fun t => t / d) hmaps hinj
  simpa using this

theorem OMA.aux_one_class (M T p i : ℕ) (hp : p.Prime) (hcop : Nat.Coprime (p ^ 2) M)
    (hpos : ∀ t, 0 < M * (t + 1) - 1 - i) :
    ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
  apply OMA.aux_class_count T (p ^ 2) (pow_pos hp.pos 2) _ (Finset.filter_subset _ _)
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  have key : ∀ a b : ℕ, a ≤ b → p ^ 2 ∣ (M * (a + 1) - 1) - i → p ^ 2 ∣ (M * (b + 1) - 1) - i →
      a % p ^ 2 = b % p ^ 2 := by
    intro a b hab ha hb
    have h1 := hpos a
    have h2 := hpos b
    have hle : M * (a + 1) ≤ M * (b + 1) := Nat.mul_le_mul_left M (by omega)
    have hsub : (M * (b + 1) - 1 - i) - (M * (a + 1) - 1 - i) = M * (b - a) := by
      have e : M * (b + 1) = M * (a + 1) + M * (b - a) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
    have hd : p ^ 2 ∣ M * (b - a) := by rw [← hsub]; exact Nat.dvd_sub hb ha
    have hd2 : p ^ 2 ∣ b - a := hcop.dvd_of_dvd_mul_left hd
    exact (Nat.modEq_iff_dvd' hab).mpr hd2
  rcases Nat.le_total x y with h | h
  · exact key x y h hx.2 hy.2
  · exact (key y x h hy.2 hx.2).symm

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 := by
  classical
  intro m B T hB M
  have hBpos : 0 < B := by omega
  have hM : m + 2 ≤ M := by
    have h2 : 2 ≤ B.factorial := by
      have := Nat.self_le_factorial B
      omega
    have h3 : 2 ^ (m + 1) ≤ B.factorial ^ (m + 1) := Nat.pow_le_pow_left h2 _
    have h4 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    exact Nat.succ_le_of_lt (lt_of_lt_of_le h4 h3)
  have hpos : ∀ i ≤ m, ∀ t, 0 < M * (t + 1) - 1 - i := by
    intro i hi t
    have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    omega
  have hcop : ∀ p : ℕ, p.Prime → B < p → Nat.Coprime (p ^ 2) M := by
    intro p hp hBp
    apply Nat.Coprime.pow
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := (Nat.Prime.dvd_factorial hp).mp hd
    omega
  set s := Nat.sqrt (M * T) with hs
  set Pr := (Finset.Ioc B (B + s)).filter Nat.Prime with hPr
  have hsub : (Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (Finset.range (m + 1)).biUnion (fun i => Pr.biUnion (fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htT, p, hp, hBp, i, hi, hd⟩ := ht
    have htT' : t < T := Finset.mem_range.mp htT
    have hle : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd (hpos i hi t) hd
    have hlt : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hps : p ≤ s := by
      rw [hs, Nat.le_sqrt']
      omega
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, ?_, Finset.mem_filter.mpr ⟨htT, hd⟩⟩
    rw [hPr, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨hBp, by omega⟩, hp⟩
  have hinner : ∀ i ∈ Finset.range (m + 1), (Pr.biUnion (fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card ≤
        T / B + s + 1 := by
    intro i hi
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    have h1 := Finset.card_biUnion_le (s := Pr) (t := fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))
    have h2 : ∑ p ∈ Pr, ((Finset.range T).filter
        (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card ≤ ∑ p ∈ Pr, (T / p ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hPr, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact OMA.aux_one_class M T p i hp.2 (hcop p hp.2 hp.1.1) (hpos i hi')
    have h3 : ∑ p ∈ Pr, (T / p ^ 2 + 1) ≤ ∑ p ∈ Finset.Ioc B (B + s), (T / p ^ 2 + 1) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4 : ∑ p ∈ Finset.Ioc B (B + s), (T / p ^ 2 + 1) =
        ∑ p ∈ Finset.Ioc B (B + s), T / p ^ 2 + s := by
      rw [Finset.sum_add_distrib]
      simp
    have h5 : ∑ p ∈ Finset.Ioc B (B + s), T / p ^ 2 ≤ T / B :=
      le_trans (Nat.le_add_right _ _) (OMA.aux_tele T B hBpos s)
    omega
  calc _ ≤ ((Finset.range (m + 1)).biUnion (fun i => Pr.biUnion (fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (m + 1), (Pr.biUnion (fun p =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (m + 1), (T / B + s + 1) := Finset.sum_le_sum hinner
    _ = (m + 1) * (T / B + s + 1) := by simp
