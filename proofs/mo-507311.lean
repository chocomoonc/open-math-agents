import OMAStatements.S_mo_507311
import Mathlib

namespace W200e
open OMA.S_mo_507311

abbrev A := AddMonoidAlgebra ℂ ℂ

noncomputable def sg (z : ℂ) : A := AddMonoidAlgebra.single z (1 : ℂ)

theorem sg_zero : sg 0 = 1 := rfl

theorem sg_add (a b : ℂ) : sg (a + b) = sg a * sg b := by
  simp [sg, AddMonoidAlgebra.single_mul_single]

theorem sg_pow (a : ℂ) (k : ℕ) : sg a ^ k = sg (k * a) := by
  simp [sg, AddMonoidAlgebra.single_pow]

theorem sg_mul_neg (a : ℂ) : sg a * sg (-a) = 1 := by
  rw [← sg_add, add_neg_cancel, sg_zero]

noncomputable def iota : N →ₗ[ℂ] A :=
  Finsupp.linearCombination ℂ (fun c : ℂˣ => sg (c : ℂ) - 1)

theorem f_ne {z : ℂ} (hz : z ≠ 0) : f z = Finsupp.single (Units.mk0 z hz) 1 := by
  unfold f
  simp [hz]

theorem f_zero : f 0 = 0 := by
  unfold f
  simp

theorem f_unit (c : ℂˣ) : f (c : ℂ) = Finsupp.single c 1 := by
  rw [f_ne c.ne_zero]
  congr 1
  ext
  simp

theorem iota_f (z : ℂ) : iota (f z) = sg z - 1 := by
  by_cases hz : z = 0
  · subst hz
    rw [f_zero, map_zero, sg_zero, sub_self]
  · rw [f_ne hz]
    simp [iota, Finsupp.linearCombination_single]

theorem u_f (b z : ℂ) : u b (f z) = f (b + z) - f b := by
  by_cases hz : z = 0
  · subst hz
    simp [f_zero]
  · rw [f_ne hz]
    simp [u, Finsupp.linearCombination_single]

theorem h_f (t : ℂˣ) (z : ℂ) : h t (f z) = (t : ℂ)⁻¹ • f (z * (t : ℂ) ^ 2) := by
  by_cases hz : z = 0
  · subst hz
    simp [f_zero]
  · rw [f_ne hz]
    simp [h, Finsupp.linearCombination_single]

theorem s_f (z : ℂ) : s (f z) = (-z) • f (-z⁻¹) := by
  by_cases hz : z = 0
  · subst hz
    simp [f_zero]
  · rw [f_ne hz]
    simp [s, Finsupp.linearCombination_single]

theorem iota_u (b : ℂ) (v : N) : iota (u b v) = sg b * iota v := by
  have : iota ∘ₗ u b = (LinearMap.mulLeft ℂ (sg b)) ∘ₗ iota := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    change iota (u b (Finsupp.single c 1)) = sg b * iota (Finsupp.single c 1)
    rw [← f_unit, u_f, map_sub, iota_f, iota_f, iota_f, sg_add]
    ring
  exact LinearMap.congr_fun this v

noncomputable def dil (l : ℂ) : A →ₐ[ℂ] A :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.mulLeft l : ℂ →+ ℂ)

theorem dil_sg (l z : ℂ) : dil l (sg z) = sg (l * z) := by
  simp [dil, sg, AddMonoidAlgebra.mapDomain_single]

theorem iota_h (t : ℂˣ) (v : N) : iota (h t v) = (t : ℂ)⁻¹ • dil ((t : ℂ) ^ 2) (iota v) := by
  have : iota ∘ₗ h t = ((t : ℂ)⁻¹ • (dil ((t : ℂ) ^ 2)).toLinearMap) ∘ₗ iota := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    change iota (h t (Finsupp.single c 1)) =
      (t : ℂ)⁻¹ • dil ((t : ℂ) ^ 2) (iota (Finsupp.single c 1))
    rw [← f_unit, h_f, map_smul, iota_f, iota_f, map_sub, map_one, dil_sg, mul_comm]
  exact LinearMap.congr_fun this v

noncomputable def lc (c : ℂ) : A →ₗ[ℂ] ℂ where
  toFun x := x.coeff c
  map_add' x y := by simp [AddMonoidAlgebra.coeff_add]
  map_smul' r x := by simp

theorem lc_iota (c : ℂˣ) (v : N) : (iota v).coeff (c : ℂ) = v c := by
  have : lc (c : ℂ) ∘ₗ iota = Finsupp.lapply c := by
    refine Finsupp.lhom_ext' fun d => LinearMap.ext_ring ?_
    change (iota (Finsupp.single d 1)).coeff (c : ℂ) = (Finsupp.single d (1 : ℂ)) c
    have e : iota (Finsupp.single d 1) = sg (d : ℂ) - 1 := by rw [← f_unit, iota_f]
    have h1 : (sg (d : ℂ) - 1 : A) = sg (d : ℂ) + (-1 : ℂ) • sg 0 := by
      rw [sg_zero]; simp [sub_eq_add_neg]
    rw [e, h1, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_smul]
    simp [sg, Finsupp.single_apply, Units.val_inj, c.ne_zero, eq_comm]
  exact LinearMap.congr_fun this v

theorem iota_inj : Function.Injective iota := by
  intro v w hvw
  ext c
  rw [← lc_iota, ← lc_iota, hvw]

section ideal
variable (W : Submodule ℂ N)
  (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W)
  (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
  (hs : ∀ v : N, v ∈ W → s v ∈ W)
include hu in
theorem J_sg (b : ℂ) (x : A) (hx : x ∈ W.map iota) : sg b * x ∈ W.map iota := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨u b v, hu b v hv, iota_u b v⟩

/-- the image of W as an ideal -/
noncomputable def J : Ideal A where
  carrier := W.map iota
  add_mem' := fun ha hb => (W.map iota).add_mem ha hb
  zero_mem' := (W.map iota).zero_mem
  smul_mem' := by
    intro r x hx
    induction r using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_smul]; exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [add_smul]
      exact (W.map iota).add_mem ha hb
    | single z c =>
      have : (AddMonoidAlgebra.single z c : A) = c • sg z := by
        simp [sg, AddMonoidAlgebra.smul_single]
      rw [this, smul_eq_mul, smul_mul_assoc]
      exact (W.map iota).smul_mem c (J_sg W hu z x hx)

include hh in
theorem J_dil (l : ℂ) (hl : l ≠ 0) (x : A) (hx : x ∈ J W hu) : dil l x ∈ J W hu := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq l (n := 2) two_pos
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hl (by rw [← ht]; simp)
  obtain ⟨v, hv, rfl⟩ := hx
  have h1 : iota (h (Units.mk0 t ht0) v) ∈ J W hu := ⟨_, hh _ v hv, rfl⟩
  rw [iota_h] at h1
  simp only [Units.val_mk0, ht] at h1
  have h2 := Submodule.smul_of_tower_mem (J W hu) t h1
  rwa [smul_smul, mul_inv_cancel₀ ht0, one_smul] at h2

end ideal

theorem ded (I : Ideal A) : ∀ (n : ℕ) (S : Finset ℂ), S.card = n + 1 →
    ∀ (r : ℂ → A) (E : Finset ℂ),
    (∀ l : ℂ, l ∉ E → ∑ z ∈ S, r z * sg (l * z) ∈ I) →
    ∀ z1 ∈ S, ∀ c : ℂ, r z1 * (sg c - 1) ^ n ∈ I := by
  intro n
  induction n with
  | zero =>
    intro S hS r E hE z1 hz1 c
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset E
    have h1 := hE l hl
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    rw [Finset.mem_singleton] at hz1
    subst hz1
    rw [Finset.sum_singleton] at h1
    have h2 := I.mul_mem_left (sg (-(l * z1))) h1
    have e : sg (-(l * z1)) * (r z1 * sg (l * z1)) = r z1 := by
      rw [mul_comm, mul_assoc, sg_mul_neg, mul_one]
    rw [e] at h2
    simpa using h2
  | succ n ih =>
    intro S hS r E hE z1 hz1 c
    obtain ⟨zn, hzn, hne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) z1
    have hsub : z1 - zn ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hmu : c / (z1 - zn) * z1 = c / (z1 - zn) * zn + c := by
      field_simp
      ring
    have key := ih (S.erase zn) (by rw [Finset.card_erase_of_mem hzn, hS]; rfl)
      (fun z => r z * (sg (c / (z1 - zn) * z) - sg (c / (z1 - zn) * zn)))
      (E ∪ E.image (fun e => e - c / (z1 - zn))) ?_ z1
      (Finset.mem_erase.2 ⟨Ne.symm hne, hz1⟩) c
    · have e : r z1 * (sg (c / (z1 - zn) * z1) - sg (c / (z1 - zn) * zn)) * (sg c - 1) ^ n
          = sg (c / (z1 - zn) * zn) * (r z1 * (sg c - 1) ^ (n + 1)) := by
        rw [hmu, sg_add, pow_succ]
        ring
      rw [e] at key
      have h3 := I.mul_mem_left (sg (-(c / (z1 - zn) * zn))) key
      rwa [← mul_assoc, mul_comm (sg (-(c / (z1 - zn) * zn))), sg_mul_neg, one_mul] at h3
    · intro l hl
      rw [Finset.mem_union, not_or] at hl
      have h1 := hE l hl.1
      have h2 := hE (l + c / (z1 - zn)) (by
        intro hmem
        exact hl.2 (Finset.mem_image.2 ⟨l + c / (z1 - zn), hmem, by ring⟩))
      have h3 := I.sub_mem h2 (I.mul_mem_left (sg (c / (z1 - zn) * zn)) h1)
      have e : ∑ z ∈ S.erase zn,
          r z * (sg (c / (z1 - zn) * z) - sg (c / (z1 - zn) * zn)) * sg (l * z)
          = ∑ z ∈ S, r z * sg ((l + c / (z1 - zn)) * z)
            - sg (c / (z1 - zn) * zn) * ∑ z ∈ S, r z * sg (l * z) := by
        rw [Finset.sum_erase _ (by simp), Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro z _
        rw [add_mul, sg_add]
        ring
      rw [e]
      exact h3

theorem dil_repr (x : A) (l : ℂ) :
    dil l x = ∑ z ∈ x.coeff.support, (x.coeff z • (1 : A)) * sg (l * z) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  have : (AddMonoidAlgebra.single z (x.coeff z) : A) = x.coeff z • sg z := by
    simp [sg, AddMonoidAlgebra.smul_single]
  rw [this, map_smul, dil_sg, smul_mul_assoc, one_mul]

theorem pow_sub_one (y : A) (d : ℕ) :
    ∃ r : A, y ^ d - 1 = (d : ℂ) • (y - 1) + (y - 1) ^ 2 * r := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(d : ℂ) • 1 + (y - 1) * r + r, ?_⟩
    have h1 : y ^ (d + 1) - 1 = y * (y ^ d - 1) + (y - 1) := by ring
    rw [h1, hr]
    simp only [Algebra.smul_def, Nat.cast_succ, map_add, map_one, mul_one]
    ring

section ideal2
variable (W : Submodule ℂ N)
  (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W)
  (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
  (hs : ∀ v : N, v ∈ W → s v ∈ W)

include hh in
theorem pow_mem (hW : W ≠ ⊥) : ∃ n : ℕ, ∀ c : ℂ, (sg c - 1) ^ n ∈ J W hu := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have hx0 : (iota v).coeff ≠ 0 := by
    intro h0
    apply hv0
    apply iota_inj
    rw [map_zero]
    exact AddMonoidAlgebra.coeff_injective h0
  have hne : (iota v).coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 hx0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.2 hne)
  refine ⟨n, fun c => ?_⟩
  obtain ⟨z1, hz1⟩ := hne
  have h1 := ded (J W hu) n (iota v).coeff.support hn (fun z => (iota v).coeff z • (1 : A)) {0}
    (fun l hl => by
      rw [← dil_repr]
      exact J_dil W hh hu l (by simpa using hl) (iota v) ⟨v, hv, rfl⟩) z1 hz1 c
  have hc1 : (iota v).coeff z1 ≠ 0 := Finsupp.mem_support_iff.1 hz1
  have h2 := Submodule.smul_of_tower_mem (J W hu) ((iota v).coeff z1)⁻¹ h1
  rwa [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hc1, one_smul] at h2

include hs in
theorem descent (m0 : ℕ) (H : ∀ c : ℂ, (sg c - 1) ^ (m0 + 2) ∈ J W hu) :
    ∀ c : ℂ, (sg c - 1) ^ (m0 + 1) ∈ J W hu := by
  intro c
  by_cases hc : c = 0
  · subst hc
    rw [sg_zero, sub_self, zero_pow (by omega)]
    exact (J W hu).zero_mem
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ, Nf = (m0 + 2).factorial := ⟨_, rfl⟩
  have hNpos : 0 < Nf := hNf ▸ Nat.factorial_pos _
  have hN0 : (Nf : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  obtain ⟨a, ha⟩ : ∃ a : ℂ, a = -((Nf : ℂ) * c)⁻¹ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, g = fun k => (-1 : ℂ) ^ k * ((m0 + 2).choose k : ℂ) := ⟨_, rfl⟩
  have H0 : ∑ k ∈ Finset.range (m0 + 3), g k = 0 := by
    have h1 := Int.alternating_sum_range_choose_of_ne (n := m0 + 2) (by omega)
    have h2 := congrArg (fun z : ℤ => (z : ℂ)) h1
    rw [hg]
    simpa using h2
  have E1 : (sg a - 1) ^ (m0 + 2)
      = ∑ k ∈ Finset.range (m0 + 3), g k • sg (((m0 + 2 - k : ℕ) : ℂ) * a) := by
    rw [sub_eq_neg_add, add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [sg_pow, hg]
    simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  obtain ⟨q, hq⟩ : ∃ q : N,
      q = ∑ k ∈ Finset.range (m0 + 3), g k • f (((m0 + 2 - k : ℕ) : ℂ) * a) := ⟨_, rfl⟩
  have hiq : iota q = (sg a - 1) ^ (m0 + 2) := by
    rw [hq, map_sum, E1]
    simp only [map_smul, iota_f, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, H0, zero_smul, sub_zero]
  have hqW : q ∈ W := by
    obtain ⟨p, hp, hpe⟩ := H a
    have hpq : p = q := iota_inj (hpe.trans hiq.symm)
    rwa [← hpq]
  have hsq : iota (s q) ∈ J W hu := ⟨s q, hs q hqW, rfl⟩
  have hsq' : iota (s q) = ∑ k ∈ Finset.range (m0 + 3),
      g k • ((-(((m0 + 2 - k : ℕ) : ℂ) * a)) •
        (sg (-(((m0 + 2 - k : ℕ) : ℂ) * a)⁻¹) - 1)) := by
    rw [hq, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, s_f, map_smul, iota_f]
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℂ, w = fun k => if k = m0 + 2 then 0 else g k / c := ⟨_, rfl⟩
  have hterm : ∀ k ∈ Finset.range (m0 + 3),
      (sg c - 1) ^ m0 * (g k • ((-(((m0 + 2 - k : ℕ) : ℂ) * a)) •
        (sg (-(((m0 + 2 - k : ℕ) : ℂ) * a)⁻¹) - 1)))
        - w k • (sg c - 1) ^ (m0 + 1) ∈ J W hu := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hk2 : k = m0 + 2
    · subst hk2
      have : w (m0 + 2) = 0 := by rw [hw]; simp
      rw [this]
      simp
    · obtain ⟨d, hd⟩ : (m0 + 2 - k) ∣ Nf := hNf ▸ Nat.dvd_factorial (by omega) (by omega)
      have hd0 : d ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hd
        omega
      have hj0 : ((m0 + 2 - k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (by omega : m0 + 2 - k ≠ 0)
      have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      have hNd : (Nf : ℂ) = ((m0 + 2 - k : ℕ) : ℂ) * (d : ℂ) := by
        rw [hd]
        push_cast
        ring
      have e1 : -(((m0 + 2 - k : ℕ) : ℂ) * a)⁻¹ = (d : ℂ) * c := by
        rw [ha, hNd]
        field_simp
      have e2 : -(((m0 + 2 - k : ℕ) : ℂ) * a) = ((d : ℂ) * c)⁻¹ := by
        rw [ha, hNd]
        field_simp
      obtain ⟨r, hr⟩ := pow_sub_one (sg c) d
      have hwk : w k = g k / c := by rw [hw]; simp [hk2]
      rw [e1, e2, ← sg_pow, hr, hwk]
      have e3 : (sg c - 1) ^ m0 * (g k • (((d : ℂ) * c)⁻¹ •
            ((d : ℂ) • (sg c - 1) + (sg c - 1) ^ 2 * r)))
          - (g k / c) • (sg c - 1) ^ (m0 + 1)
          = (algebraMap ℂ A (g k * ((d : ℂ) * c)⁻¹) * r) * (sg c - 1) ^ (m0 + 2) := by
        have hk' : algebraMap ℂ A (g k / c)
            = algebraMap ℂ A (g k * ((d : ℂ) * c)⁻¹) * algebraMap ℂ A (d : ℂ) := by
          rw [← map_mul]
          congr 1
          field_simp
        simp only [Algebra.smul_def, hk', map_mul]
        ring
      rw [e3]
      exact (J W hu).mul_mem_left _ (H c)
  have hsum := (J W hu).sum_mem hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hsq', ← Finset.sum_smul] at hsum
  have h5 : (∑ k ∈ Finset.range (m0 + 3), w k) • (sg c - 1) ^ (m0 + 1) ∈ J W hu := by
    have h := (J W hu).sub_mem ((J W hu).mul_mem_left ((sg c - 1) ^ m0) hsq) hsum
    simpa using h
  have h6 : ∑ k ∈ Finset.range (m0 + 3), w k = -g (m0 + 2) / c := by
    rw [Finset.sum_range_succ]
    have hwk : ∀ k ∈ Finset.range (m0 + 2), w k = g k / c := by
      intro k hk
      have := Finset.mem_range.1 hk
      rw [hw]
      simp only
      rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hwk, ← Finset.sum_div]
    rw [Finset.sum_range_succ] at H0
    have h9 : ∑ k ∈ Finset.range (m0 + 2), g k = -g (m0 + 2) := by linear_combination H0
    rw [h9, hw]
    simp
  have h7 : -g (m0 + 2) / c ≠ 0 := by
    rw [hg]
    simp [hc]
  rw [h6] at h5
  have h8 := Submodule.smul_of_tower_mem (J W hu) (-g (m0 + 2) / c)⁻¹ h5
  rwa [smul_smul, inv_mul_cancel₀ h7, one_smul] at h8

end ideal2

end W200e

open OMA.S_mo_507311 in
theorem OMA.solution : type_of% @OMA.S_mo_507311.main := by
  intro W hh hu hs
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨n, hn⟩ := W200e.pow_mem W hh hu hW
  have hn1 : ∀ c : ℂ, (W200e.sg c - 1) ^ (n + 1) ∈ W200e.J W hu := by
    intro c
    rw [pow_succ]
    exact (W200e.J W hu).mul_mem_right _ (hn c)
  have claim : ∀ k : ℕ, (∀ c : ℂ, (W200e.sg c - 1) ^ (k + 1) ∈ W200e.J W hu) →
      ∀ c : ℂ, (W200e.sg c - 1) ^ 1 ∈ W200e.J W hu := by
    intro k
    induction k with
    | zero => exact fun H => H
    | succ k ih => exact fun H => ih (W200e.descent W hu hs k H)
  have h1 := claim n hn1
  have hf : ∀ c : ℂˣ, Finsupp.single c (1 : ℂ) ∈ W := by
    intro c
    obtain ⟨p, hp, hpe⟩ := h1 (c : ℂ)
    rw [pow_one, ← W200e.iota_f] at hpe
    have := W200e.iota_inj hpe
    rw [this, W200e.f_unit] at hp
    exact hp
  have hall : ∀ v : N, v ∈ W := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => exact W.zero_mem
    | add a b ha hb => exact W.add_mem ha hb
    | single c r =>
      rw [← Finsupp.smul_single_one c r]
      exact W.smul_mem r (hf c)
  rw [eq_top_iff]
  intro v _
  exact hall v
