import OMAReductions.R_oeis_a048819_R1

/-!
Five distinct fixed points of Minkowski's question-mark function on the unit interval.
The reflection equation supplies three rational fixed points and pairs the other two.
To locate a fixed point below one half, compare the values at two explicit rationals.
The graph crosses the diagonal because f(2/5) = 3/8 and f(3/7) = 7/16.
First project proof by @grp06. Shorter proof by @RabeaZr.
See Gayfulin and Shulga, arXiv:1811.10139, for the fixed-point conjecture.
-/

namespace MinkowskiFixedPoints

lemma e (f : ℝ → ℝ) (k : ContinuousOn f (Set.Icc 0 1))
    (m : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (s : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    ∃ t ∈ Set.Ioo (2/5 : ℝ) (3/7), f t = t := by
  have a := s (1/2)
  have b := m (1/2)
  have c := s (1/3)
  have d := m (1/3)
  have e := s (1/4)
  have l := m (2/3)
  have r := m (3/4)
  norm_num [Set.mem_Icc] at a b c d e l r
  have c : ContinuousOn (fun x ↦ f x - x) (Set.Icc (2/5 : ℝ) (3/7)) :=
    (k.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).sub continuousOn_id
  have h : 0 ∈ Set.Ioo (f (2/5) - 2/5) (f (3/7) - 3/7) := by
    constructor <;> linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (by norm_num : (2/5 : ℝ) ≤ 3/7) c h
  exact ⟨t, ht, sub_eq_zero.mp he⟩

open Classical

theorem g (f : ℝ → ℝ)
    (s : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (z : f 0 = 0) (x : ℝ) (w : x ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (e : f x = x) :
    let s : Finset ℝ := {0, x, 1 / 2, 1 - x, 1}
    s.card = 5 ∧ (s : Set ℝ) ⊆ {y ∈ Set.Icc (0 : ℝ) 1 | f y = y} := by
  classical
  obtain ⟨a, b⟩ := w
  have h := s (1 / 2) (by constructor <;> norm_num)
  norm_num at h
  have h1 : f 1 = 1 := by simpa [z] using s 0 (by simp)
  have t := s x ⟨a.le, by linarith⟩
  rw [e] at t
  dsimp only
  constructor
  · repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      grind)]
    rfl
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end MinkowskiFixedPoints

theorem OMA.solution : OMA.R_oeis_a048819_R1.H1 := by
  rintro f ⟨c, l, s⟩
  obtain ⟨x, hx, q⟩ := MinkowskiFixedPoints.e f c l s
  obtain ⟨a, b⟩ := hx
  have z := l 0 (by simp)
  norm_num at z
  refine ⟨x, ⟨by linarith, b.le⟩, ?_⟩
  exact MinkowskiFixedPoints.g f s (by linarith) x ⟨by linarith, by linarith⟩ q

