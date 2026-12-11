import OMAStatements.S_mo_508440
import Mathlib
open Finset OMA.S_mo_508440
theorem OMA.solution : type_of% @OMA.S_mo_508440.main := by
  classical
  intro n hn ε he
  let L : ℝ := (n+1:ℝ)^2 / ε + n + 2
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hL : (n:ℝ)+1 ≤ L := by
    dsimp [L]
    have : 0 ≤ (n+1:ℝ)^2 / ε := by positivity
    linarith
  have hL0 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hbudget : ((n:ℝ)+1)*n ≤ ε*(L+n) := by
    dsimp [L]; field_simp; nlinarith [mul_nonneg he.le hn0]
  let g : Game Bool (Option (Fin n)) := {
    N := fun _ => univ
    alloc := fun s v => if s then (if v = none then 0 else 1) else (if v = none then L else 0)
    val := fun s => if s then 0 else L
    frac := fun s => if s then 1 else 1/L^2
    pos := by intro s v; split <;> split <;> linarith
    off := by simp
    valpos := by intro s; split <;> linarith
    bounds := by intro s; cases s <;> simp [Set.mem_Icc, one_div, inv_nonneg, sq_nonneg, inv_le_one_of_one_le₀ (show 1 ≤ L^2 by nlinarith)] }
  have hstake (v : Option (Fin n)) : stake g v = if v = none then L else 1 := by cases v <;> simp [stake,g]
  have hsum : ∑ v, stake g v = L+n := by simp [Fintype.sum_option,hstake]
  refine ⟨g, ?_, ⟨false,rfl⟩, by rw [hsum]; positivity, ?_⟩
  · intro s A hA ha
    cases s
    · simp [g] at ha ⊢; split_ifs at * <;> simp_all <;> linarith [mul_pos (inv_pos.mpr (sq_pos_of_pos hLp)) hLp]
    · exact sum_nonneg (fun v _ => g.pos true v)
  · intro w hw hs
    have hcore := hw none
    simp [hstake] at hcore
    have htot : (n+1:ℝ)*L ≤ ∑ v, w v := by
      by_contra! h
      have ht : (∑ v, w v) ≤ L^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hL) hLp.le]
      have hthreshold : 1/L^2 * (∑ v, w v) ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        simpa using ht
      have hsome (i : Fin n) : L ≤ w (some i) := by
        have hp : 1 ≤ w (some i) := by simpa [hstake] using hw (some i)
        simpa [g] using hs {some i} {false} (by simpa [g] using hthreshold.trans hp)
      rw [Fintype.sum_option] at h
      have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => hsome i)
      simp at hsum
      linarith
    rw [sum_sub_distrib, hsum]; nlinarith
