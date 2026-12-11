import OMAStatements.S_mo_319920
import Mathlib

open Set in
theorem OMA.box_open_aux_319920 (P : (ℕ → ℝ) → Prop)
    (hP : ∀ x y : ℕ → ℝ, (∀ i, |y i - x i| < 1) → P x → P y) :
    @IsOpen _ OMA.S_mo_319920.boxTopology {x | P x} := by
  rw [@isOpen_iff_forall_mem_open _ OMA.S_mo_319920.boxTopology]
  intro x hx
  refine ⟨Set.pi univ (fun i => Ioo (x i - 1) (x i + 1)), ?_, ?_, ?_⟩
  · intro y hy
    refine hP x y (fun i => ?_) hx
    have h := hy i (mem_univ i)
    simp only [mem_Ioo] at h
    rw [abs_lt]
    constructor <;> linarith [h.1, h.2]
  · exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, fun i => isOpen_Ioo, rfl⟩
  · intro i _
    simp

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro h
  have hc : @ConnectedSpace (ℕ → ℝ) OMA.S_mo_319920.boxTopology :=
    @PathConnectedSpace.connectedSpace _ OMA.S_mo_319920.boxTopology h
  have ho1 := OMA.box_open_aux_319920 (fun x => ∃ C, ∀ n, |x n| ≤ C) (by
    rintro x y hxy ⟨C, hC⟩
    refine ⟨C + 1, fun n => ?_⟩
    have h1 := hxy n
    have h2 := hC n
    have h3 : |y n| ≤ |y n - x n| + |x n| := by
      have := abs_add_le (y n - x n) (x n)
      simpa using this
    linarith)
  have ho2 := OMA.box_open_aux_319920 (fun x => ¬ ∃ C, ∀ n, |x n| ≤ C) (by
    rintro x y hxy hx ⟨C, hC⟩
    refine hx ⟨C + 1, fun n => ?_⟩
    have h1 := hxy n
    have h2 := hC n
    have h3 : |x n| ≤ |x n - y n| + |y n| := by
      have := abs_add_le (x n - y n) (y n)
      simpa using this
    rw [abs_sub_comm] at h1
    linarith)
  have hcl : @IsClopen _ OMA.S_mo_319920.boxTopology {x : ℕ → ℝ | ∃ C, ∀ n, |x n| ≤ C} := by
    refine ⟨?_, ho1⟩
    rw [← @isOpen_compl_iff]
    exact ho2
  rcases (@isClopen_iff _ OMA.S_mo_319920.boxTopology hc.toPreconnectedSpace _).1 hcl with h1 | h1
  · have h0 : (0 : ℕ → ℝ) ∈ {x : ℕ → ℝ | ∃ C, ∀ n, |x n| ≤ C} := ⟨0, fun n => by simp⟩
    rw [h1] at h0
    exact h0
  · have h0 : (fun n : ℕ => (n : ℝ)) ∈ (univ : Set (ℕ → ℝ)) := trivial
    rw [← h1] at h0
    obtain ⟨C, hC⟩ := h0
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h2 := hC n
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at h2
    linarith
