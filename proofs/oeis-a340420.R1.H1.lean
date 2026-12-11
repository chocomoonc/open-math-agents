import OMAReductions.R_oeis_a340420_R1
import Mathlib

/-! Every `1 ≤ n ≤ 100` reaches `1` under `step`. Primality is decided by trial division
(`a340420_isPrime`, proved equal to `Nat.Prime`), and the kernel follows each trajectory
(`a340420_reach`, at most 100 steps). -/

open OMA.S_oeis_a340420

/-- `a340420_trial p fuel d`: no `m` with `d ≤ m` and `m * m ≤ p` divides `p` (given enough fuel). -/
def a340420_trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => p < d * d || (p % d != 0 && a340420_trial p fuel (d + 1))

theorem a340420_trial_spec (p : ℕ) :
    ∀ fuel d, p < (d + fuel) * (d + fuel) →
      (a340420_trial p fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd
    simp only [a340420_trial, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    simp at hd
    omega
  | succ fuel ih =>
    intro d hd
    have ih' := ih (d + 1) (by rw [show d + 1 + fuel = d + (fuel + 1) by omega]; exact hd)
    simp only [a340420_trial, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ne_eq, ih']
    constructor
    · rintro (h | ⟨h1, h2⟩) m hm hmm hdvd
      · have : d * d ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h2 m hlt hmm hdvd
    · intro h
      by_cases hp : p < d * d
      · exact Or.inl hp
      · refine Or.inr ⟨fun h0 => h d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0), ?_⟩
        intro m hm hmm
        exact h m (by omega) hmm

/-- Boolean primality test agreeing with `Nat.Prime`. -/
def a340420_isPrime (p : ℕ) : Bool := 2 ≤ p && a340420_trial p p 2

theorem a340420_isPrime_iff (p : ℕ) : a340420_isPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [a340420_isPrime, Bool.and_eq_true, decide_eq_true_eq]
  rw [a340420_trial_spec p p 2 (by nlinarith)]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms => h m hm (Nat.le_sqrt.mp hms)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmm => h m hm (Nat.le_sqrt.mpr hmm)⟩

/-- `step` with the primality test replaced by `a340420_isPrime`. -/
def a340420_stepc (m : ℕ) : ℕ :=
  if m % 2 = 0 then m / 2 else if a340420_isPrime m = true then 3 * m + 1 else m - 1

theorem a340420_step_eq (m : ℕ) : step m = a340420_stepc m := by
  have hp := a340420_isPrime_iff m
  unfold step a340420_stepc
  by_cases h : m % 2 = 0
  · simp [h]
  · by_cases hq : m.Prime
    · simp [h, hq, hp.mpr hq]
    · have hf : a340420_isPrime m = false := by
        cases hb : a340420_isPrime m
        · rfl
        · exact absurd (hp.mp hb) hq
      simp [h, hq, hf]

/-- `a340420_reach f n`: the trajectory of `n` under `a340420_stepc` hits `1` within `f` steps. -/
def a340420_reach : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || a340420_reach f (a340420_stepc n)

theorem a340420_reach_sound : ∀ f n, a340420_reach f n = true →
    ∃ k, a340420_stepc^[k] n = 1 := by
  intro f
  induction f with
  | zero =>
    intro n h
    simp only [a340420_reach, beq_iff_eq] at h
    exact ⟨0, by simpa using h⟩
  | succ f ih =>
    intro n h
    simp only [a340420_reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  unfold OMA.R_oeis_a340420_R1.H1
  intro n hn h1
  have hs : step = a340420_stepc := funext a340420_step_eq
  rw [hs]
  have hall : ∀ m, m < 101 → 1 ≤ m → a340420_reach 100 m = true := by decide +kernel
  exact a340420_reach_sound 100 n (hall n (by omega) h1)
