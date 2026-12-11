import OMAReductions.R_wp_de_polignac_s_conjecture_R1

theorem OMA.solution : OMA.R_wp_de_polignac_s_conjecture_R1.H1 := by
  intro h_wit n hn heven
  obtain ⟨k, rfl⟩ := heven
  have hk1 : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  refine Set.infinite_iff_exists_gt.mpr fun M => ?_
  obtain ⟨p, hpM, hp_odd, hp, hpk, hmid⟩ := h_wit k hk1 (M + 1)
  refine ⟨p, ⟨hp, hpk, fun q hpq hqk hq_prime => ?_⟩, by omega⟩
  rcases hq_prime.eq_two_or_odd with rfl | hq_odd
  · have := hp.two_le
    omega
  · have hj_eq : q = p + 2 * ((q - p) / 2) := by omega
    rw [hj_eq] at hq_prime
    exact hmid ((q - p) / 2) (by omega) (by omega) hq_prime
