import OMAStatements.S_arxiv_2309_01785
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  let A : Module.End K V := a
  let B : Module.End K V := b
  let Ai : Module.End K V := ↑a⁻¹
  let Bi : Module.End K V := ↑b⁻¹
  have hAAi : A * Ai = 1 := a.mul_inv
  have hBBi : B * Bi = 1 := b.mul_inv
  have hA2 : A * A + p • A + c • 1 = 0 := by simpa [sq, A] using ha
  have hB2 : B * B + q • B + d • 1 = 0 := by simpa [sq, B] using hb
  have hcAi : c • Ai = -(A + p • 1) := by
    have h1 := congrArg (fun x => x * Ai) hA2
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, mul_assoc, hAAi, mul_one] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hdBi : d • Bi = -(B + q • 1) := by
    have h1 := congrArg (fun x => x * Bi) hB2
    simp only [add_mul, smul_mul_assoc, one_mul, zero_mul, mul_assoc, hBBi, mul_one] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hcd : (c * d) • (↑(a * b)⁻¹ : Module.End K V) =
      B * A + p • B + q • A + (p * q) • 1 := by
    have hinv : (↑(a * b)⁻¹ : Module.End K V) = Bi * Ai := by
      rw [mul_inv_rev]
      rfl
    rw [hinv]
    calc (c * d) • (Bi * Ai) = (d • Bi) * (c • Ai) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d c]
      _ = (-(B + q • 1)) * (-(A + p • 1)) := by rw [hdBi, hcAi]
      _ = (B + q • 1) * (A + p • 1) := neg_mul_neg _ _
      _ = B * A + p • B + q • A + (p * q) • 1 := by
          simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
            smul_smul]
          abel
  have hA2_eq : A * A + p • A = -(c • 1) := eq_neg_of_add_eq_zero_left hA2
  have hB2_eq : B * B + q • B = -(d • 1) := eq_neg_of_add_eq_zero_left hB2
  have hz : (↑(a * b) : Module.End K V) + (c * d) • (↑(a * b)⁻¹ : Module.End K V) =
      A * B + B * A + p • B + q • A + (p * q) • 1 := by
    have hab : (↑(a * b) : Module.End K V) = A * B := rfl
    rw [hab, hcd]
    abel
  constructor
  · show A * _ = _ * A
    rw [hz]
    have hL : A * (A * B + B * A + p • B + q • A + (p * q) • 1) =
        (A * A + p • A) * B + A * B * A + q • (A * A) + (p * q) • A := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      abel
    have hR : (A * B + B * A + p • B + q • A + (p * q) • 1) * A =
        A * B * A + B * (A * A + p • A) + q • (A * A) + (p * q) • A := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
      abel
    rw [hL, hR, hA2_eq]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  · show B * _ = _ * B
    rw [hz]
    have hL : B * (A * B + B * A + p • B + q • A + (p * q) • 1) =
        B * A * B + (B * B + q • B) * A + p • (B * B) + (p * q) • B := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      abel
    have hR : (A * B + B * A + p • B + q • A + (p * q) • 1) * B =
        A * (B * B + q • B) + B * A * B + p • (B * B) + (p * q) • B := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_assoc]
      abel
    rw [hL, hR, hB2_eq]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
