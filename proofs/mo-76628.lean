import OMAStatements.S_mo_76628
import Mathlib

open OMA.S_mo_76628

theorem OMA.solution : type_of% @OMA.S_mo_76628.main := by
  intro d hd hmod _ hufm
  have hd5 : (5 : ℤ) ≤ (d : ℤ) := by omega
  let α : ℤ√(-(d : ℤ)) := ⟨2, 0⟩
  have hnorm_ge : ∀ z : ℤ√(-(d : ℤ)), Zsqrtd.norm z = z.re ^ 2 + (d : ℤ) * z.im ^ 2 := by
    intro z
    simp [Zsqrtd.norm]
    ring
  have hunit_of_norm : ∀ z : ℤ√(-(d : ℤ)), Zsqrtd.norm z = 1 → IsUnit z := by
    intro z hz
    rw [hnorm_ge] at hz
    have him0 : z.im = 0 := by
      by_contra hne
      have h1 : 1 ≤ z.im ^ 2 := by
        have : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
        rcases this with h | h <;> nlinarith
      nlinarith [sq_nonneg z.re]
    rw [him0] at hz
    have hre_sq : z.re ^ 2 = 1 := by linarith
    have hfac : (z.re - 1) * (z.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | hm1
    · have hz1 : z = 1 := Zsqrtd.ext (by simp; omega) (by simp; omega)
      rw [hz1]; exact isUnit_one
    · have hzm1 : z = -1 := Zsqrtd.ext (by simp; omega) (by simp; omega)
      rw [hzm1]; exact isUnit_one.neg
  have hirr : Irreducible α := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hnu : Zsqrtd.norm α = 1 ∨ Zsqrtd.norm α = -1 := by
        rcases hu with ⟨u, hu⟩
        have h1 : Zsqrtd.norm (u : ℤ√(-(d : ℤ))) * Zsqrtd.norm (↑u⁻¹ : ℤ√(-(d : ℤ))) = 1 := by
          rw [← Zsqrtd.norm_mul]
          simp
        rw [hu] at h1
        exact Int.eq_one_or_neg_one_of_mul_eq_one h1
      have hna : Zsqrtd.norm α = 4 := by simp [α, Zsqrtd.norm]
      omega
    · intro x y hxy
      have hmul : Zsqrtd.norm x * Zsqrtd.norm y = 4 := by
        rw [← Zsqrtd.norm_mul, ← hxy]
        simp [α, Zsqrtd.norm]
      have hnx0 : 0 ≤ Zsqrtd.norm x := by rw [hnorm_ge]; nlinarith [sq_nonneg x.re, sq_nonneg x.im]
      have hny0 : 0 ≤ Zsqrtd.norm y := by rw [hnorm_ge]; nlinarith [sq_nonneg y.re, sq_nonneg y.im]
      have hnot2 : ∀ z : ℤ√(-(d : ℤ)), Zsqrtd.norm z ≠ 2 := by
        intro z hz
        rw [hnorm_ge] at hz
        have him0 : z.im = 0 := by
          by_contra hne
          have h1 : 1 ≤ z.im ^ 2 := by
            have : z.im ≤ -1 ∨ 1 ≤ z.im := by omega
            rcases this with h | h <;> nlinarith
          nlinarith [sq_nonneg z.re]
        rw [him0] at hz
        have h2 : z.re ^ 2 = 2 := by linarith
        have hle1 : z.re ≤ 1 := by nlinarith
        have hge1 : -1 ≤ z.re := by nlinarith
        interval_cases z.re <;> norm_num at h2
      have hcases : Zsqrtd.norm x = 1 ∨ Zsqrtd.norm y = 1 := by
        have hny_pos : 1 ≤ Zsqrtd.norm y := by
          by_contra h0
          have hy0 : Zsqrtd.norm y = 0 := by omega
          rw [hy0, mul_zero] at hmul
          omega
        have hle : Zsqrtd.norm x ≤ 4 := by nlinarith
        have hne2 := hnot2 x
        interval_cases hnx : Zsqrtd.norm x
        · omega
        · left; rfl
        · exact absurd rfl hne2
        · omega
        · right; omega
      rcases hcases with hx1 | hy1
      · left; exact hunit_of_norm x hx1
      · right; exact hunit_of_norm y hy1
  have hprime : Prime α := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hirr
  let u : ℤ√(-(d : ℤ)) := ⟨1, 1⟩
  let v : ℤ√(-(d : ℤ)) := ⟨1, -1⟩
  have hdvd : α ∣ u * v := by
    refine ⟨⟨((d : ℤ) + 1) / 2, 0⟩, ?_⟩
    apply Zsqrtd.ext
    · simp [u, v, α, Zsqrtd.re_mul]
      omega
    · simp [u, v, α, Zsqrtd.im_mul]
  rcases hprime.2.2 u v hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hre := congrArg Zsqrtd.re hw
    simp [u, α, Zsqrtd.re_mul] at hre
    omega
  · have hre := congrArg Zsqrtd.re hw
    simp [v, α, Zsqrtd.re_mul] at hre
    omega
