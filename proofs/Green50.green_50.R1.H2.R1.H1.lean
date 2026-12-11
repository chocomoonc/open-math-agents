-- Credit: @longvvy
import OMAReductions.R_Green50_green_50_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Green50_green_50_R1_H2_R1.H1`:
Translating a nonempty `A ⊆ 𝔽₂ⁿ` to contain `0` and passing via a linear isomorphism to the
ambient span `U = span(A - a₀) ≃ 𝔽₂ᵐ` (`m ≤ n`), preserving `10 • A` containment and the bound
`2^n * |A|^C ≤ 2^(dim W + C * n)`.
-/

namespace OMA.P_Green50_green_50_R1_H2_R1_H1

open scoped Pointwise
open Finset

private lemma nsmul_mem_translate {n : ℕ} (a₀ : 𝔽₂ n) (A : Finset (𝔽₂ n)) :
    ∀ k : ℕ, ∀ x ∈ k • A.image (fun a => a - a₀), k • a₀ + x ∈ k • A
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    rw [zero_nsmul a₀, zero_add, zero_nsmul, Finset.mem_zero]
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hsum : (k + 1) • a₀ + (y + (a - a₀)) = (k • a₀ + y) + a := by
      rw [succ_nsmul]
      abel
    rw [hsum]
    exact Finset.add_mem_add (nsmul_mem_translate a₀ A k y hy) ha

private lemma nsmul_map_mem {m n : ℕ} (ι : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ n)
    (B : Finset (𝔽₂ m)) (A' : Finset (𝔽₂ n)) (hsub : ∀ b ∈ B, ι b ∈ A') :
    ∀ k : ℕ, ∀ x ∈ k • B, ι x ∈ k • A'
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    rw [map_zero, zero_nsmul, Finset.mem_zero]
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    rw [map_add]
    exact Finset.add_mem_add (nsmul_map_mem ι B A' hsub k y hy) (hsub z hz)

lemma solution_aux : OMA.R_Green50_green_50_R1_H2_R1.H1 := by
  classical
  intro C hC hspan n A hA
  obtain ⟨a₀, ha₀⟩ := hA
  let A' : Finset (𝔽₂ n) := A.image (fun a => a - a₀)
  have h0A' : (0 : 𝔽₂ n) ∈ A' := Finset.mem_image.mpr ⟨a₀, ha₀, sub_self a₀⟩
  have hcardA' : A'.card = A.card :=
    Finset.card_image_of_injective A (fun x y h => sub_left_injective h)
  let U : Submodule (ZMod 2) (𝔽₂ n) := Submodule.span (ZMod 2) (A' : Set (𝔽₂ n))
  let m : ℕ := Module.finrank (ZMod 2) U
  have hm_eq_f2 : Module.finrank (ZMod 2) (𝔽₂ m) = m := Module.finrank_fin_fun (ZMod 2)
  have hm_eq_U : Module.finrank (ZMod 2) U = m := rfl
  have hm_le : m ≤ n := by
    calc m = Module.finrank (ZMod 2) U := rfl
      _ ≤ Module.finrank (ZMod 2) (𝔽₂ n) := Submodule.finrank_le U
      _ = n := Module.finrank_fin_fun (ZMod 2)
  let e : U ≃ₗ[ZMod 2] 𝔽₂ m := LinearEquiv.ofFinrankEq U (𝔽₂ m) (hm_eq_U.trans hm_eq_f2.symm)
  let ι : 𝔽₂ m →ₗ[ZMod 2] 𝔽₂ n := U.subtype.comp e.symm.toLinearMap
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.symm.injective
  let B : Finset (𝔽₂ m) :=
    A'.attach.image (fun x => e ⟨x.1, Submodule.subset_span x.2⟩)
  have hB_mem : ∀ x : 𝔽₂ m, x ∈ B ↔ ι x ∈ A' := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hx
      simpa [ι] using ha
    · intro hx
      refine Finset.mem_image.mpr ⟨⟨ι x, hx⟩, Finset.mem_attach _ _, ?_⟩
      have hsub : (⟨ι x, Submodule.subset_span hx⟩ : U) = e.symm x :=
        Subtype.ext rfl
      rw [hsub, e.apply_symm_apply]
  have h0B : (0 : 𝔽₂ m) ∈ B := by
    rw [hB_mem, map_zero]
    exact h0A'
  have hB_image : B.image ι = A' := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (hB_mem x).mp hx
    · intro hy
      have hx : e ⟨y, Submodule.subset_span hy⟩ ∈ B :=
        Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
      refine Finset.mem_image.mpr ⟨e ⟨y, Submodule.subset_span hy⟩, hx, ?_⟩
      change U.subtype (e.symm (e ⟨y, Submodule.subset_span hy⟩)) = y
      rw [e.symm_apply_apply]
      rfl
  have hcardB : B.card = A.card := by
    rw [← hcardA', ← hB_image, Finset.card_image_of_injective B hι_inj]
  have hspanB : Submodule.span (ZMod 2) (B : Set (𝔽₂ m)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hιx : ι x ∈ U := (e.symm x).2
    have hmap : (Submodule.span (ZMod 2) (B : Set (𝔽₂ m))).map ι = U := by
      rw [Submodule.map_span]
      congr 1
      have hset : ι '' (B : Set (𝔽₂ m)) = (A' : Set (𝔽₂ n)) := by
        simpa only [Finset.coe_image] using congrArg (fun S : Finset (𝔽₂ n) => (S : Set (𝔽₂ n))) hB_image
      exact hset
    rw [← hmap] at hιx
    obtain ⟨x', hx', hxx'⟩ := Submodule.mem_map.mp hιx
    rwa [← hι_inj hxx']
  obtain ⟨W₀, v₀, hv₀, hineq⟩ := hspan m B h0B hspanB
  refine ⟨W₀.map ι, (10 : ℕ) • a₀ + ι v₀, ?_, ?_⟩
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hy
    obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hw
    have hvw : v₀ + w₀ ∈ v₀ +ᵥ (W₀ : Set (𝔽₂ m)) := Set.vadd_mem_vadd_set hw₀
    have hmemB : v₀ + w₀ ∈ (10 : ℕ) • B := hv₀ hvw
    have hmemA' : ι (v₀ + w₀) ∈ (10 : ℕ) • A' :=
      nsmul_map_mem ι B A' (fun b hb => (hB_mem b).mp hb) 10 (v₀ + w₀) hmemB
    have hmemA : (10 : ℕ) • a₀ + ι (v₀ + w₀) ∈ (10 : ℕ) • A :=
      nsmul_mem_translate a₀ A 10 (ι (v₀ + w₀)) hmemA'
    change ((10 : ℕ) • a₀ + ι v₀) +ᵥ ι w₀ ∈ ↑((10 : ℕ) • A)
    rw [vadd_eq_add, add_assoc, ← map_add]
    exact hmemA
  · have hdim : Module.finrank (ZMod 2) (W₀.map ι) = Module.finrank (ZMod 2) W₀ :=
      (Submodule.equivMapOfInjective ι hι_inj W₀).symm.finrank_eq
    rw [hdim, ← hcardB]
    have hmul := Nat.mul_le_mul_left (2 ^ (n - m)) hineq
    have hlhs : 2 ^ (n - m) * (2 ^ m * B.card ^ C) = 2 ^ n * B.card ^ C := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le]
    have hexp : (n - m) + (Module.finrank (ZMod 2) W₀ + C * m) ≤
        Module.finrank (ZMod 2) W₀ + C * n := by
      have h1 : n - m ≤ C * (n - m) := Nat.le_mul_of_pos_left (n - m) hC
      calc (n - m) + (Module.finrank (ZMod 2) W₀ + C * m)
          = Module.finrank (ZMod 2) W₀ + ((n - m) + C * m) := by omega
        _ ≤ Module.finrank (ZMod 2) W₀ + (C * (n - m) + C * m) := by omega
        _ = Module.finrank (ZMod 2) W₀ + C * n := by
              rw [← mul_add, Nat.sub_add_cancel hm_le]
    have hrhs : 2 ^ (n - m) * 2 ^ (Module.finrank (ZMod 2) W₀ + C * m) ≤
        2 ^ (Module.finrank (ZMod 2) W₀ + C * n) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) hexp
    exact hlhs.symm.trans_le (hmul.trans hrhs)

end OMA.P_Green50_green_50_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green50_green_50_R1_H2_R1.H1 :=
  OMA.P_Green50_green_50_R1_H2_R1_H1.solution_aux
