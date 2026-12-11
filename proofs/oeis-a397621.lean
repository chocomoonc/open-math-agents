import OMAStatements.S_oeis_a397621
import Mathlib.Algebra.CharP.Lemmas

open Polynomial

namespace O

noncomputable abbrev B : (ZMod 2)[X] := 1 + X

theorem d (m : ℕ) : (B ^ m).natDegree ≤ m := by
  have hbase : B.natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  simpa using natDegree_pow_le_of_le m hbase

theorem c (m : ℕ) : (B ^ m).coeff 0 = 1 := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, mul_coeff_zero, ih, B]

theorem t (k : ℕ) : B ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [one_pow] using
    add_pow_char_pow (1 : (ZMod 2)[X]) (X : (ZMod 2)[X]) 2 k

end O

open O OMA.S_oeis_a397621

theorem OMA.solution : type_of% @OMA.S_oeis_a397621.main := by
  intro n hn
  let M : ℕ := 2 ^ n.log2
  have hM : M ≤ n := Nat.log2_self_le hn.ne'
  have hdouble : 2 ^ (n.log2 + 1) = 2 * M := by
    rw [pow_succ, Nat.mul_comm]
  have hnupper : n < 2 * M := hdouble ▸ Nat.lt_log2_self
  rw [hdouble]
  let L₀ := 2 * M - n
  change IsLeast {L : ℕ | RecurrenceOrder n L} L₀
  refine ⟨?_, ?_⟩
  · change RecurrenceOrder n L₀
    refine ⟨B ^ L₀, c _, d _, ?_⟩
    intro j hjlo hjhi
    change (B ^ L₀ * B ^ n).coeff j = 0
    have hexp : L₀ + n = 2 * M := by dsimp [L₀]; omega
    rw [← pow_add, hexp, ← hdouble, t, hdouble]
    have hj0 : j ≠ 0 := by dsimp [L₀] at hjlo; omega
    have hjM : j ≠ 2 * M := by omega
    simp [coeff_one, coeff_X_pow, hj0, hjM]
  · intro L hL
    change RecurrenceOrder n L at hL
    apply le_of_not_gt
    intro hLsmall
    obtain ⟨Q, hQ0, hQdegree, hQ⟩ := hL
    let r := n - M
    let F := Q * B ^ r
    have hn' : n = M + r := by dsimp [r]; omega
    have hdegree : F.natDegree < M := by
      have hFdeg : F.natDegree ≤ L + r :=
        (natDegree_mul_le).trans (Nat.add_le_add hQdegree (d _))
      dsimp [L₀, r] at hLsmall hFdeg
      omega
    have hF0 : F.coeff 0 = 1 := by
      simp [F, mul_coeff_zero, hQ0, c]
    have hprod : Q * B ^ n = F + X ^ M * F := by
      rw [hn', pow_add, show B ^ M = 1 + X ^ M from t n.log2]
      dsimp [F]
      ring
    have hLM : L ≤ M := by dsimp [L₀] at hLsmall; omega
    have hzero := hQ M hLM hM
    change (Q * B ^ n).coeff M = 0 at hzero
    have hshift : (X ^ M * F).coeff M = 1 := by
      simpa using (coeff_X_pow_mul F M 0).trans hF0
    rw [hprod, coeff_add, coeff_eq_zero_of_natDegree_lt hdegree, hshift, zero_add] at hzero
    exact one_ne_zero hzero

