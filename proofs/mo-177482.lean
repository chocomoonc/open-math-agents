import OMAStatements.S_mo_177482
import Mathlib

def M177482P : Subgroup ℂˣ where
  carrier := {z | ∃ n : ℕ, z ^ (2 ^ n) = 1}
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    have h1 : a ^ (2 ^ (m + n)) = 1 := by rw [pow_add, pow_mul, hm, one_pow]
    have h2 : b ^ (2 ^ (m + n)) = 1 := by rw [pow_add, mul_comm, pow_mul, hn, one_pow]
    exact ⟨m + n, by rw [mul_pow, h1, h2, one_mul]⟩
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

theorem M177482ord (x : ℂ) (hx : ∃ n : ℕ, x ^ (2 ^ n) = 1) : ∃ a : ℕ, orderOf x = 2 ^ a := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hn)
  exact ⟨a, ha⟩

theorem M177482key (x y : ℂ) (hx : ∃ n : ℕ, x ^ (2 ^ n) = 1) (hy : ∃ n : ℕ, y ^ (2 ^ n) = 1) :
    (∃ i : ℕ, y ^ i = x) ∨ (∃ i : ℕ, x ^ i = y) := by
  obtain ⟨a, ha⟩ := M177482ord x hx
  obtain ⟨b, hb⟩ := M177482ord y hy
  rcases le_total a b with hab | hab
  · left
    have hxy : x ^ orderOf y = 1 := by
      rw [hb]
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hab
      rw [hc, pow_mul, ← ha, pow_orderOf_eq_one, one_pow]
    have : NeZero (orderOf y) := ⟨by rw [hb]; positivity⟩
    obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one hxy
    exact ⟨i, hi⟩
  · right
    have hxy : y ^ orderOf x = 1 := by
      rw [ha]
      obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hab
      rw [hc, pow_mul, ← hb, pow_orderOf_eq_one, one_pow]
    have : NeZero (orderOf x) := ⟨by rw [ha]; positivity⟩
    obtain ⟨i, -, hi⟩ := (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one hxy
    exact ⟨i, hi⟩

theorem M177482mem (g : M177482P) : ∃ n : ℕ, ((g : ℂˣ) : ℂ) ^ (2 ^ n) = 1 := by
  obtain ⟨n, hn⟩ := g.2
  exact ⟨n, by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one]⟩

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  refine ⟨M177482P, ?_, ?_⟩
  · let f : ℕ → M177482P := fun n =>
      ⟨Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)))
        (Complex.exp_ne_zero _),
        ⟨n, Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
          exact (Complex.isPrimitiveRoot_exp _ (by positivity)).pow_eq_one)⟩⟩
    refine Infinite.of_injective f ?_
    intro a b hab
    have e := congrArg (fun g : M177482P => ((g : ℂˣ) : ℂ)) hab
    simp only [f, Units.val_mk0] at e
    have h1 := Complex.isPrimitiveRoot_exp (2 ^ a) (by positivity)
    have h2 := Complex.isPrimitiveRoot_exp (2 ^ b) (by positivity)
    rw [e] at h1
    exact Nat.pow_right_injective (le_refl 2) (h1.unique h2)
  · intro H K
    by_cases hHK : H ≤ K
    · exact Or.inl hHK
    · right
      intro k hk
      obtain ⟨h, hH, hK⟩ := SetLike.not_le_iff_exists.1 hHK
      rcases M177482key _ _ (M177482mem k) (M177482mem h) with ⟨i, hi⟩ | ⟨i, hi⟩
      · have : k = h ^ i := by
          apply Subtype.ext; apply Units.ext; simpa using hi.symm
        rw [this]; exact H.pow_mem hH i
      · have : h = k ^ i := by
          apply Subtype.ext; apply Units.ext; simpa using hi.symm
        exact absurd (this ▸ K.pow_mem hk i) hK
