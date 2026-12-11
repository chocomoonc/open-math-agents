import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H1 :=
  fun n p j h => by
    have q := pow_pos h j
    have := Nat.mod_add_div n (p ^ j)
    have := Nat.mod_lt n q
    rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by linarith, Nat.add_mul_div_left _ _ q, Nat.add_sub_cancel]
    exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
