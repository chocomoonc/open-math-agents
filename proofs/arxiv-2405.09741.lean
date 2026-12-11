import OMAStatements.S_arxiv_2405_09741
import Mathlib

open scoped ENNReal NNReal

theorem OMA.L09741.stepE (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.binaryStep μ 1 = μ 0 * μ 2 + μ 1 * μ 1 + μ 2 * μ 0 := by
  unfold OMA.S_arxiv_2405_09741.binaryStep
  rw [PMF.bind_apply]
  have inner : ∀ x : ℕ, (μ.map fun y => x + y - 1) 1 = if x ≤ 2 then μ (2 - x) else 0 := by
    intro x
    rw [PMF.map_apply]
    split_ifs with h
    · rw [tsum_eq_single (2 - x)]
      · rw [if_pos (by omega)]
      · intro y hy
        rw [if_neg (by omega)]
    · exact ENNReal.tsum_eq_zero.2 fun y => if_neg (by omega)
  simp_rw [inner]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
  · intro x hx
    simp only [Finset.mem_range] at hx
    rw [if_neg (by omega), mul_zero]

theorem OMA.L09741.step (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep μ) 1 =
      2 * OMA.S_arxiv_2405_09741.mass μ 0 * OMA.S_arxiv_2405_09741.mass μ 2 +
        OMA.S_arxiv_2405_09741.mass μ 1 ^ 2 := by
  unfold OMA.S_arxiv_2405_09741.mass
  rw [OMA.L09741.stepE]
  have h0 := PMF.apply_ne_top μ 0
  have h1 := PMF.apply_ne_top μ 1
  have h2 := PMF.apply_ne_top μ 2
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  ring

theorem OMA.L09741.sum3 (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.mass μ 0 + OMA.S_arxiv_2405_09741.mass μ 1 +
      OMA.S_arxiv_2405_09741.mass μ 2 ≤ 1 := by
  unfold OMA.S_arxiv_2405_09741.mass
  have h : μ 0 + μ 1 + μ 2 ≤ 1 := by
    have h := ENNReal.sum_le_tsum (f := μ) (Finset.range 3)
    rw [PMF.tsum_coe] at h
    simpa [Finset.sum_range_succ] using h
  have h0 := PMF.apply_ne_top μ 0
  have h1 := PMF.apply_ne_top μ 1
  have h2 := PMF.apply_ne_top μ 2
  have := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness)] at this
  simpa using this

theorem OMA.L09741.mass_nn (μ : PMF ℕ) (k : ℕ) : 0 ≤ OMA.S_arxiv_2405_09741.mass μ k :=
  ENNReal.toReal_nonneg

theorem OMA.L09741.mass_le (μ : PMF ℕ) (k : ℕ) : OMA.S_arxiv_2405_09741.mass μ k ≤ 1 := by
  unfold OMA.S_arxiv_2405_09741.mass
  have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ k)
  simpa using this

theorem OMA.L09741.bnd (μ : PMF ℕ) :
    OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep μ) 1 ≤
      OMA.S_arxiv_2405_09741.mass μ 1 ^ 2 + (1 - OMA.S_arxiv_2405_09741.mass μ 1) ^ 2 / 2 := by
  rw [OMA.L09741.step]
  have s := OMA.L09741.sum3 μ
  have n0 := OMA.L09741.mass_nn μ 0
  have n1 := OMA.L09741.mass_nn μ 1
  have n2 := OMA.L09741.mass_nn μ 2
  have l1 := OMA.L09741.mass_le μ 1
  set a := OMA.S_arxiv_2405_09741.mass μ 0
  set b := OMA.S_arxiv_2405_09741.mass μ 1
  set t := OMA.S_arxiv_2405_09741.mass μ 2
  nlinarith [sq_nonneg (a - t), mul_nonneg (show 0 ≤ 1 - b - a - t by linarith)
    (show 0 ≤ 1 - b + a + t by linarith)]

theorem OMA.L09741.init (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.initial ν p hp) 1 ≤
      1 - OMA.S_arxiv_2405_09741.tailMass ν := by
  have h1 : OMA.S_arxiv_2405_09741.initial ν p hp 1 ≤ ν 1 := by
    unfold OMA.S_arxiv_2405_09741.initial
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.ofFintype_apply, cond_true, cond_false, if_true]
    have : (PMF.pure 0 : PMF ℕ) 1 = 0 := by simp
    simp only [Bool.false_eq_true, if_false, this, mul_zero, add_zero]
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hp)
  have h2 : ν 1 + ν.toMeasure (Set.Ici 2) ≤ 1 := by
    rw [← PMF.toMeasure_apply_singleton ν 1 (measurableSet_singleton 1),
      ← MeasureTheory.measure_union (by
        rw [Set.disjoint_singleton_left]; simp) measurableSet_Ici]
    exact MeasureTheory.prob_le_one
  unfold OMA.S_arxiv_2405_09741.mass OMA.S_arxiv_2405_09741.tailMass
  have hA := PMF.apply_ne_top ν 1
  have hB : ν.toMeasure (Set.Ici 2) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
  have e1 := ENNReal.toReal_mono hA h1
  have e2 := ENNReal.toReal_mono ENNReal.one_ne_top h2
  rw [ENNReal.toReal_add hA hB] at e2
  simp only [ENNReal.toReal_one] at e2
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp _ hc n hn
  set c := OMA.S_arxiv_2405_09741.tailMass ν with hcdef
  set μ0 := OMA.S_arxiv_2405_09741.initial ν p hp
  have claim : ∀ k : ℕ,
      OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0) 1 ≤ 1 / 2 ∨
      (5 / 4 : ℝ) ^ k * c ≤
        1 - OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0) 1 := by
    intro k
    induction k with
    | zero =>
      right
      simp only [Function.iterate_zero_apply]
      linarith [OMA.L09741.init ν p hp]
    | succ k ih =>
      have hb := OMA.L09741.bnd (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0)
      rw [← Function.iterate_succ_apply' OMA.S_arxiv_2405_09741.binaryStep] at hb
      have n1 := OMA.L09741.mass_nn (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0) 1
      have l1 := OMA.L09741.mass_le (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0) 1
      set b := OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep^[k] μ0) 1
      set b' := OMA.S_arxiv_2405_09741.mass (OMA.S_arxiv_2405_09741.binaryStep^[k+1] μ0) 1
      rcases le_or_gt b (1 / 2) with h | h
      · left
        nlinarith [mul_nonneg n1 (show 0 ≤ 2 - 3 * b by linarith)]
      · rcases ih with ih | ih
        · linarith
        · right
          have hpow : (5 / 4 : ℝ) ^ (k + 1) * c = 5 / 4 * ((5 / 4 : ℝ) ^ k * c) := by ring
          rw [hpow]
          nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith) (show 0 ≤ 2 * b - 1 by linarith)]
  have hN : (1 : ℝ) < (5 / 4 : ℝ) ^ n * c := by
    have h1 : Real.logb (5 / 4) (1 / c) < (n : ℝ) := by
      have := Nat.lt_floor_add_one (Real.logb (5 / 4) (1 / c))
      have h2 : ((⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2
      linarith
    have h3 : (5 / 4 : ℝ) ^ (Real.logb (5 / 4) (1 / c)) < (5 / 4 : ℝ) ^ (n : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h3
    exact (div_lt_iff₀ hc).1 h3
  rcases claim n with h | h
  · exact h
  · have := OMA.L09741.mass_nn (OMA.S_arxiv_2405_09741.binaryStep^[n] μ0) 1
    linarith
