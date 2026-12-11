import OMAStatements.S_mo_283201
import Mathlib

open OMA.S_mo_283201

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u₁ v₁ u₂ v₂ s₂ s₁ s₀ hp hndvd hlat hform
  have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hm
    apply hndvd
    exact dvd_sub (dvd_pow hm (by norm_num)) (dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) 4) n)
  have hcop : IsCoprime (p : ℤ) m := by
    have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact hprime_int.coprime_iff_not_dvd.mpr hpm
  obtain ⟨r, k, hrk⟩ := hcop
  -- r * p + k * m = 1, so m * (-k * n) + n = (r * n) * p
  let c : ℤ := -k * n
  have hc_lat : (p : ℤ) ∣ m * c + n * 1 := by
    refine ⟨r * n, ?_⟩
    have : m * c + n * 1 = n * (1 - k * m) := by dsimp only [c]; ring
    rw [this]
    have h1 : 1 - k * m = r * p := by linarith
    rw [h1]
    ring
  have hp0_lat : (p : ℤ) ∣ m * (p : ℤ) + n * 0 := by
    refine ⟨m, ?_⟩; ring
  -- Write (p, 0) and (c, 1) as combinations of (u₁, v₁), (u₂, v₂)
  obtain ⟨a₁, b₁, ha₁, hb₁⟩ := (hlat p 0).mp hp0_lat
  obtain ⟨a₂, b₂, ha₂, hb₂⟩ := (hlat c 1).mp hc_lat
  -- Write (u₁, v₁) and (u₂, v₂) as combinations of (p, 0), (c, 1)
  have hu₁v₁ : (p : ℤ) ∣ m * u₁ + n * v₁ :=
    (hlat u₁ v₁).mpr ⟨1, 0, by ring, by ring⟩
  have hu₂v₂ : (p : ℤ) ∣ m * u₂ + n * v₂ :=
    (hlat u₂ v₂).mpr ⟨0, 1, by ring, by ring⟩
  have hex_rep : ∀ x y : ℤ, (p : ℤ) ∣ m * x + n * y → ∃ q : ℤ, x = q * p + y * c := by
    intro x y hxy
    have hsub : (p : ℤ) ∣ m * (x - y * c) := by
      have h1 : m * (x - y * c) = (m * x + n * y) - y * (m * c + n * 1) := by ring
      rw [h1]
      exact dvd_sub hxy (dvd_mul_of_dvd_right hc_lat y)
    have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_diff : (p : ℤ) ∣ x - y * c :=
      (hprime_int.dvd_or_dvd hsub).resolve_left hpm
    obtain ⟨q, hq⟩ := hdvd_diff
    exact ⟨q, by linarith⟩
  obtain ⟨q₁, hq₁⟩ := hex_rep u₁ v₁ hu₁v₁
  obtain ⟨q₂, hq₂⟩ := hex_rep u₂ v₂ hu₂v₂
  have hdet1 : (u₁ * v₂ - u₂ * v₁) = (p : ℤ) * (q₁ * v₂ - q₂ * v₁) := by
    rw [hq₁, hq₂]; ring
  have hdet2 : (p : ℤ) = (a₁ * b₂ - a₂ * b₁) * (u₁ * v₂ - u₂ * v₁) := by
    have : (p : ℤ) * 1 - c * 0 = (a₁ * u₁ + b₁ * u₂) * (a₂ * v₁ + b₂ * v₂) -
        (a₂ * u₁ + b₂ * u₂) * (a₁ * v₁ + b₁ * v₂) := by
      rw [← ha₁, ← hb₁, ← ha₂, ← hb₂]
    linarith [show (a₁ * u₁ + b₁ * u₂) * (a₂ * v₁ + b₂ * v₂) -
        (a₂ * u₁ + b₂ * u₂) * (a₁ * v₁ + b₁ * v₂) =
        (a₁ * b₂ - a₂ * b₁) * (u₁ * v₂ - u₂ * v₁) by ring]
  have hprod : (a₁ * b₂ - a₂ * b₁) * (q₁ * v₂ - q₂ * v₁) = 1 := by
    rw [hdet1] at hdet2
    apply mul_left_cancel₀ hp_ne
    have hmul : (p : ℤ) * ((a₁ * b₂ - a₂ * b₁) * (q₁ * v₂ - q₂ * v₁)) =
        (a₁ * b₂ - a₂ * b₁) * ((p : ℤ) * (q₁ * v₂ - q₂ * v₁)) := by ring
    linarith
  have hsq1 : (q₁ * v₂ - q₂ * v₁) ^ 2 = 1 := by
    have hcomm : (q₁ * v₂ - q₂ * v₁) * (a₁ * b₂ - a₂ * b₁) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hcomm with h2 | h2
    · rw [h2]; norm_num
    · rw [h2]; norm_num
  have hdet_sq : (u₁ * v₂ - u₂ * v₁) ^ 2 = (p : ℤ) ^ 2 := by
    rw [hdet1, mul_pow, hsq1, mul_one]
  -- Extract coefficients s₂, s₀, s₁ from hform
  have h10 := hform 1 0
  have h01 := hform 0 1
  have h11 := hform 1 1
  have hs2 : (p : ℤ) * s₂ = p * u₁ ^ 2 + m * u₁ * v₁ + n * v₁ ^ 2 := by linarith
  have hs0 : (p : ℤ) * s₀ = p * u₂ ^ 2 + m * u₂ * v₂ + n * v₂ ^ 2 := by linarith
  have hs1 : (p : ℤ) * s₁ = 2 * p * u₁ * u₂ + m * (u₁ * v₂ + u₂ * v₁) + 2 * n * v₁ * v₂ := by
    linarith
  have hdisc : ((p : ℤ) * s₁) ^ 2 - 4 * ((p : ℤ) * s₂) * ((p : ℤ) * s₀) =
      (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * p * n) := by
    rw [hs1, hs2, hs0]
    ring
  have hp2_ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  apply mul_left_cancel₀ hp2_ne
  calc
    (p : ℤ) ^ 2 * (s₁ ^ 2 - 4 * s₂ * s₀)
        = ((p : ℤ) * s₁) ^ 2 - 4 * ((p : ℤ) * s₂) * ((p : ℤ) * s₀) := by ring
    _ = (u₁ * v₂ - u₂ * v₁) ^ 2 * (m ^ 2 - 4 * p * n) := hdisc
    _ = (p : ℤ) ^ 2 * (m ^ 2 - 4 * p * n) := by rw [hdet_sq]
