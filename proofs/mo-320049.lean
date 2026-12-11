import OMAStatements.S_mo_320049

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hDouble
  constructor
  · rintro ⟨evenCommutes, oddAnticommutes⟩ x y
    let : LieRing R := LieRing.ofAssociativeRing
    have evenBracket (a b : R) : ⁅a + τ a, b⁆ = 0 := by
      change (a + τ a) * b - b * (a + τ a) = 0
      exact sub_eq_zero.mpr (evenCommutes _ _ (by rw [map_add, hτ, add_comm]))
    have leftBracket (a b : R) : ⁅a - τ a, b⁆ = ⁅a, b⁆ + ⁅a, b⁆ := by
      have h := evenBracket a b
      rw [add_lie] at h
      rw [sub_lie, eq_neg_of_add_eq_zero_right h, sub_neg_eq_add]
    have rightBracket (a b : R) : ⁅a, b - τ b⁆ = ⁅a, b⁆ + ⁅a, b⁆ := by
      rw [← lie_skew a (b - τ b), leftBracket, neg_add, lie_skew]
    have odd (a : R) : τ (a - τ a) = -(a - τ a) := by
      rw [map_sub, hτ, neg_sub]
    have hprod := oddAnticommutes _ _ (odd x) (odd y)
    apply hDouble
    calc
      _ = ⁅x - τ x, y - τ y⁆ := by
        rw [leftBracket, rightBracket]
        rfl
      _ = _ := by
        change (x - τ x) * (y - τ y) - (y - τ y) * (x - τ x) = _
        rw [sub_eq_add_neg, ← hprod]
  · intro identity
    constructor
    · intro x y hx
      apply sub_eq_zero.mp
      apply hDouble
      simpa only [hx, sub_self, zero_mul, add_zero] using identity x y
    · intro x y hx hy
      have h := identity x y
      simp only [hx, hy, sub_neg_eq_add] at h
      apply hDouble
      calc
        x * y + x * y = (x + x) * (y + y) - (x * y + x * y) := by noncomm_ring
        _ = -(y * x) + -(y * x) := by
          rw [← h]
          abel
