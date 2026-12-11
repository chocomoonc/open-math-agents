import OMAStatements.S_oeis_a005309
import Mathlib.Tactic

open PowerSeries

namespace OMA.P_oeis_a005309

open OMA.S_oeis_a005309

private lemma cX (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
  cases n <;> simp

private def L (f : ℕ → ℤ) : List ℤ := (List.range 8).map f

private def mulL (a b : List ℤ) : List ℤ :=
  L fun i => ((List.range (i + 1)).map fun j => a.getD j 0 * b.getD (i - j) 0).sum

private lemma lsum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n <;> simp [List.range_succ, Finset.sum_range_succ, *]

private lemma cmul {f g : PowerSeries ℤ} {a b : List ℤ}
    (hf : ∀ i < 8, coeff i f = a.getD i 0) (hg : ∀ i < 8, coeff i g = b.getD i 0) :
    ∀ i < 8, coeff i (f * g) = (mulL a b).getD i 0 := by
  intro i hi
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x f * coeff y g)]
  simp only [mulL, L, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, lsum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [Finset.mem_range] at hj; rw [hf j (by omega), hg (i - j) (by omega)]; simp [List.getD_eq_getElem?_getD]

private def pw (k : ℕ) : ℕ → List ℤ
  | 0 => [1]
  | m + 1 => mulL (pw k m) (L fun m => if m = 0 then 1 else if k ∣ m then 2 else 0)

private def Q : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulL (Q n) (pw (n + 1) n)

private lemma c1 : ∀ i < 8, coeff i (1 : PowerSeries ℤ) = [1].getD i 0 := by
  intro i _; cases i <;> simp [coeff_one]

private lemma hP (k : ℕ) : ∀ m, ∀ i < 8, coeff i (fermionicFactor k ^ m) = (pw k m).getD i 0
  | 0 => c1
  | m + 1 => by
    rw [pow_succ]
    exact cmul (hP k m) fun i hi => by
      simp [fermionicFactor, L, List.getD_eq_getElem?_getD, List.getElem?_range hi]

private lemma hQ : ∀ n, ∀ i < 8,
    coeff i (∏ k ∈ Finset.Icc 1 n, fermionicFactor k ^ (k - 1)) = (Q n).getD i 0
  | 0 => by simpa [Q] using c1
  | n + 1 => by rw [Finset.prod_Icc_succ_top (by omega)]; exact cmul (hQ n) (hP _ _)

private theorem prove_disproof : ¬ type_of% @OMA.S_oeis_a005309.main := by
  intro h
  have e : A005309 7 = 60 := (hQ 7 7 (by omega)).trans (by decide)
  have s := fun n => congrArg (coeff n) h
  have := s 0; have := s 1; have := s 2; have := s 3
  have := s 4; have := s 5; have := s 6; have := s 7
  simp only [add_mul, neg_mul, one_mul, mul_assoc, map_add, map_neg, map_sub, coeff_C_mul, cX,
    coeff_one, coeff_X, coeff_X_pow, coeff_mk] at *
  norm_num at *
  linarith

end OMA.P_oeis_a005309

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005309.main) :=
  OMA.P_oeis_a005309.prove_disproof
