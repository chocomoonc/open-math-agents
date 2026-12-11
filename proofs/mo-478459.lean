import OMAStatements.S_mo_478459
import Mathlib

namespace OMA.W478459

open OMA.S_mo_478459

def W (K N T : ℕ) (x : Position N) :=
  {f : Fin (T + 1) → Position N // f 0 = x ∧ ∀ i : Fin T, close K (f i.castSucc) (f i.succ)}

theorem lip_iff (K N T : ℕ) (f : Fin (T + 1) → Position N) :
    (∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|) ↔
      ∀ i : Fin T, close K (f i.castSucc) (f i.succ) := by
  constructor
  · intro h i
    have := h i.castSucc i.succ
    unfold close
    simpa using this
  · intro h
    let g : ℕ → ℤ := fun k => if hk : k < T + 1 then ((f ⟨k, hk⟩ : Position N) : ℤ) else 0
    have hg : ∀ k (hk : k < T + 1), g k = f ⟨k, hk⟩ := fun k hk => by simp only [g, dif_pos hk]
    have step : ∀ k, k < T → |g (k + 1) - g k| ≤ K := by
      intro k hk
      rw [hg k (by omega), hg (k + 1) (by omega)]
      exact h ⟨k, hk⟩
    have key : ∀ d i, i + d ≤ T → |g (i + d) - g i| ≤ (K : ℤ) * d := by
      intro d
      induction d with
      | zero => intro i _; simp
      | succ d ih =>
        intro i hi
        have h1 := ih i (by omega)
        have h2 := step (i + d) (by omega)
        have e : g (i + (d + 1)) - g i = (g (i + d + 1) - g (i + d)) + (g (i + d) - g i) := by
          rw [show i + (d + 1) = i + d + 1 by omega]; ring
        rw [e]
        calc _ ≤ |g (i + d + 1) - g (i + d)| + |g (i + d) - g i| := abs_add_le _ _
          _ ≤ K + K * d := add_le_add h2 h1
          _ = K * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    have key2 : ∀ i j : Fin (T + 1), i.val ≤ j.val →
        |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)| := by
      intro i j hij
      have := key (j.val - i.val) i.val (by omega)
      rw [show i.val + (j.val - i.val) = j.val by omega, hg _ j.2, hg _ i.2] at this
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (j.val : ℤ) - i.val)]
      simpa [Nat.cast_sub hij] using this
    intro i j
    rcases le_total i.val j.val with hij | hij
    · exact key2 i j hij
    · have := key2 j i hij
      rw [abs_sub_comm, abs_sub_comm (j.val : ℤ)]
      exact this

theorem card_W (K N : ℕ) : ∀ T (x : Position N), Nat.card (W K N T x) = count K N T x := by
  intro T
  induction T with
  | zero =>
    intro x
    show Nat.card _ = 1
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨fun _ => x, rfl, fun i => i.elim0⟩, ?_⟩
    intro y
    apply Subtype.ext
    funext i
    rw [Fin.fin_one_eq_zero i]
    exact y.2.1
  | succ T ih =>
    intro x
    classical
    have e : W K N (T + 1) x ≃ Σ y : {y : Position N // close K x y}, W K N T y.1 :=
      { toFun := fun f => ⟨⟨f.1 (Fin.succ 0), by
            have := f.2.2 0
            simpa [f.2.1] using this⟩,
          ⟨Fin.tail f.1, rfl, fun i => by
            have := f.2.2 i.succ
            simpa [Fin.tail] using this⟩⟩
        invFun := fun p => ⟨Fin.cons x p.2.1, by simp, by
            intro i
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa [p.2.2.1] using p.1.2
            · have := p.2.2.2 j
              simpa using this⟩
        left_inv := by
          rintro ⟨f, hf0, hf⟩
          subst hf0
          apply Subtype.ext
          exact Fin.cons_self_tail f
        right_inv := by
          rintro ⟨⟨y, hy⟩, ⟨g, hg0, hg⟩⟩
          simp only at hg0
          subst hg0
          rfl }
    have : ∀ y, Finite (W K N T y) := fun y =>
      inferInstanceAs (Finite {f : Fin (T + 1) → Position N // _})
    rw [Nat.card_congr e, Nat.card_sigma]
    simp only [ih]
    show _ = ∑ y : Position N, if close K x y then count K N T y else 0
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun y => by simp) _).symm

end OMA.W478459

theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  rw [← OMA.W478459.card_W]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => and_congr_right fun _ =>
    OMA.W478459.lip_iff K N T f))

