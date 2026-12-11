import OMAStatements.S_mo_220018
import Mathlib

namespace OMA.W267

open Matrix

noncomputable def xx : Fin 1 → Fin 2 → ℝ := fun _ a => if a = 0 then 2 else 0

theorem bn (j : Fin 1) : OMA.S_mo_220018.blockNorm xx j = 2 := by
  unfold OMA.S_mo_220018.blockNorm
  rw [Fin.sum_univ_two]
  simp only [xx, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, if_true]
  rw [show (2 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

noncomputable def gG : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  diagonal fun i => if i.2 = 0 then 1 else 0
noncomputable def gH : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  diagonal fun i => if i.2 = 1 then 1 else 0

theorem trace_prod (g : Fin 1 × Fin 2 → ℝ) :
    trace (OMA.S_mo_220018.productAB 1 xx (diagonal g)) =
      g (0, 0) * 1 + (1 - g (0, 0)) * 0 + (g (0, 1) * (1 / 2) + (1 - g (0, 1)) * (1 / 2)) := by
  unfold OMA.S_mo_220018.productAB
  have hD : ∀ i, OMA.S_mo_220018.blockD 1 xx i i =
      if i.2 = 0 then 1 else 1 / 2 := by
    rintro ⟨j, a⟩
    unfold OMA.S_mo_220018.blockD
    rw [bn]
    fin_cases j; fin_cases a <;> simp [xx] <;> norm_num
  have h1 : (1 - diagonal g) = diagonal (fun i => 1 - g i) := by
    ext i j; by_cases h : i = j <;> simp [one_apply, h]
  rw [h1, trace, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [diag, Matrix.add_apply, diagonal_mul, Matrix.sub_apply, one_apply_eq, hD]
  norm_num

theorem one_sub_diag (g : Fin 1 × Fin 2 → ℝ) :
    (1 - diagonal g) = diagonal (fun i => 1 - g i) := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem part1 : ¬ OMA.S_mo_220018.SpectralDetermination := by
  intro h
  have hpsd : ∀ g : Fin 1 × Fin 2 → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) →
      (diagonal g).PosSemidef ∧ (1 - diagonal g).PosSemidef := by
    intro g hg
    rw [one_sub_diag]
    exact ⟨PosSemidef.diagonal fun i => (hg i).1,
      PosSemidef.diagonal fun i => sub_nonneg.mpr (hg i).2⟩
  have hb : ∀ i : Fin 1 × Fin 2, (0 : ℝ) ≤ (if i.2 = 0 then 1 else 0) ∧
      (if i.2 = 0 then (1 : ℝ) else 0) ≤ 1 := by
    intro i; split_ifs <;> norm_num
  have hb' : ∀ i : Fin 1 × Fin 2, (0 : ℝ) ≤ (if i.2 = 1 then 1 else 0) ∧
      (if i.2 = 1 then (1 : ℝ) else 0) ≤ 1 := by
    intro i; split_ifs <;> norm_num
  have hc : gG.charpoly = gH.charpoly := by
    unfold gG gH
    rw [charpoly_diagonal, charpoly_diagonal, Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp [Fin.prod_univ_two]
    ring
  have := h 1 2 one_pos two_pos 1 one_pos xx (by intro j; rw [bn]; norm_num) gG gH
    (hpsd _ hb).1 (hpsd _ hb).2 (hpsd _ hb').1 (hpsd _ hb').2 hc
  have ht := congrArg (fun p => -Polynomial.coeff p (Fintype.card (Fin 1 × Fin 2) - 1)) this
  simp only [← trace_eq_neg_charpoly_coeff] at ht
  unfold gG gH at ht
  rw [trace_prod, trace_prod] at ht
  norm_num at ht

end OMA.W267

namespace OMA.W267b

open Matrix
open scoped ComplexOrder

theorem aff {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] (a : A) (μ α β : 𝕜) (hα : α ≠ 0) :
    μ ∈ spectrum 𝕜 a ↔
      α * μ + β ∈ spectrum 𝕜 (algebraMap 𝕜 A α * a + algebraMap 𝕜 A β) := by
  simp only [spectrum.mem_iff]
  have : algebraMap 𝕜 A (α * μ + β) - (algebraMap 𝕜 A α * a + algebraMap 𝕜 A β) =
      algebraMap 𝕜 A α * (algebraMap 𝕜 A μ - a) := by
    rw [map_add, map_mul]; noncomm_ring
  rw [this]
  have hu : IsUnit (algebraMap 𝕜 A α) := (isUnit_iff_ne_zero.mpr hα).map _
  constructor
  · intro h h'
    obtain ⟨u, hu'⟩ := hu
    apply h
    have : algebraMap 𝕜 A μ - a = (↑u⁻¹ : A) * (algebraMap 𝕜 A α * (algebraMap 𝕜 A μ - a)) := by
      rw [← hu', ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact (Units.isUnit _).mul h'
  · intro h h'
    exact h (hu.mul h')

theorem psd_transfer {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.PosSemidef) : (M.map Complex.ofRealHom).PosSemidef := by
  have hs : ∀ i j, M i j = M j i := fun i j => by
    have := hM.1.apply i j; simpa using this.symm
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j; simp [conjTranspose_apply, hs i j]
  have ha := hM.dotProduct_mulVec_nonneg (fun i => (v i).re)
  have hb := hM.dotProduct_mulVec_nonneg (fun i => (v i).im)
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum] at ha hb
  rw [Complex.nonneg_iff]
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Complex.im_sum, map_apply,
    Complex.mul_re, Complex.mul_im, Pi.star_apply, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofRealHom_eq_coe, Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · have : ∀ i j, ((v i).re * (M i j * (v j).re - 0 * (v j).im) -
        -(v i).im * (M i j * (v j).im + 0 * (v j).re)) =
        (v i).re * (M i j * (v j).re) + (v i).im * (M i j * (v j).im) := by
      intro i j; ring
    simp only [this, Finset.sum_add_distrib]
    linarith
  · have : ∀ i j, ((v i).re * (M i j * (v j).im + 0 * (v j).re) +
        -(v i).im * (M i j * (v j).re - 0 * (v j).im)) =
        M i j * ((v i).re * (v j).im) - M i j * ((v i).im * (v j).re) := by
      intro i j; ring
    simp only [this, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => M i j * ((v i).im * (v j).re))]
    simp only [hs]
    have : ∀ x y : ι, M y x * ((v y).re * (v x).im) = M y x * ((v x).im * (v y).re) := by
      intro x y; ring
    simp only [this, sub_self]

theorem blockform {c : ℕ} (w x : Fin c → ℝ) (t N : ℝ) :
    (∑ a, w a * ∑ b, ((if a = b then (1 : ℝ) else 0) -
      t * ((if a = b then (1 : ℝ) else 0) - x a * x b / N ^ 2)) * w b) =
    (1 - t) * ∑ a, (w a) ^ 2 + t * (∑ a, x a * w a) ^ 2 / N ^ 2 := by
  rw [sq (∑ a, x a * w a), Finset.sum_mul_sum]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have e1 : ∀ a b : Fin c, w a * (t * (x a * x b / N ^ 2 * w b)) =
      t * (x a * w a * (x b * w b)) / N ^ 2 := by intro a b; ring
  simp only [e1]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e3 : ∀ a b : Fin c, t * (x a * (w a * (x b * w b))) / N ^ 2 =
      t * (x a * w a * (x b * w b)) / N ^ 2 := by intro a b; ring
  simp only [e3]
  have e4 : ∑ a, w a * (t * w a) = ∑ a, t * w a ^ 2 := by
    apply Finset.sum_congr rfl; intro a _; ring
  have e5 : ∑ a, w a * w a = ∑ a, w a ^ 2 := by
    apply Finset.sum_congr rfl; intro a _; ring
  rw [e4, e5]
  ring

theorem quadD {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) (v : Fin d × Fin c → ℝ) :
    star v ⬝ᵥ (OMA.S_mo_220018.blockD κ x *ᵥ v) =
      ∑ j, (if κ < OMA.S_mo_220018.blockNorm x j then
        (1 - κ / OMA.S_mo_220018.blockNorm x j) * ∑ a, (v (j, a)) ^ 2 +
          κ / OMA.S_mo_220018.blockNorm x j * (∑ a, x j a * v (j, a)) ^ 2 /
            OMA.S_mo_220018.blockNorm x j ^ 2 else 0) := by
  simp only [star_trivial, dotProduct, mulVec, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  have inner : ∀ a, (∑ j', ∑ b, OMA.S_mo_220018.blockD κ x (j, a) (j', b) * v (j', b)) =
      ∑ b, OMA.S_mo_220018.blockD κ x (j, a) (j, b) * v (j, b) := by
    intro a
    rw [Finset.sum_eq_single j]
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro b _
      simp [OMA.S_mo_220018.blockD, Ne.symm hj']
    · simp
  simp only [inner]
  by_cases hk : κ < OMA.S_mo_220018.blockNorm x j
  · rw [if_pos hk, ← blockform]
    simp [OMA.S_mo_220018.blockD, hk]
  · rw [if_neg hk]
    simp [OMA.S_mo_220018.blockD, hk]

theorem symmD {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ) :
    (OMA.S_mo_220018.blockD κ x).IsHermitian := by
  ext ⟨j, a⟩ ⟨j', b⟩
  simp only [conjTranspose_apply, star_trivial, OMA.S_mo_220018.blockD]
  by_cases h : j = j'
  · subst h
    by_cases hab : a = b
    · subst hab; rfl
    · simp only [true_and, Ne.symm hab, hab, if_false]
      split_ifs <;> ring
  · simp [h, Ne.symm h]

theorem blk_bounds {c : ℕ} (κ : ℝ) (hκ : 0 ≤ κ) (w x : Fin c → ℝ) (N : ℝ)
    (hN : N = Real.sqrt (∑ a, (x a) ^ 2)) (hk : κ < N) :
    0 ≤ (1 - κ / N) * ∑ a, (w a) ^ 2 + κ / N * (∑ a, x a * w a) ^ 2 / N ^ 2 ∧
    (1 - κ / N) * ∑ a, (w a) ^ 2 + κ / N * (∑ a, x a * w a) ^ 2 / N ^ 2 ≤ ∑ a, (w a) ^ 2 := by
  have hN0 : 0 < N := lt_of_le_of_lt hκ hk
  have ht1 : κ / N ≤ 1 := by rw [div_le_one hN0]; exact hk.le
  have ht0 : 0 ≤ κ / N := div_nonneg hκ hN0.le
  have hS : 0 ≤ ∑ a, (w a) ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hN2 : N ^ 2 = ∑ a, (x a) ^ 2 := by
    rw [hN, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x w
  have hP : (∑ a, x a * w a) ^ 2 / N ^ 2 ≤ ∑ a, (w a) ^ 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm, hN2]; exact cs
  constructor
  · have : 0 ≤ (∑ a, x a * w a) ^ 2 / N ^ 2 := by positivity
    have h1 : 0 ≤ 1 - κ / N := by linarith
    rw [mul_div_assoc]
    positivity
  · rw [mul_div_assoc]
    nlinarith

theorem psdD {d c : ℕ} (κ : ℝ) (hκ : 0 ≤ κ) (x : Fin d → Fin c → ℝ) :
    (OMA.S_mo_220018.blockD κ x).PosSemidef ∧ (1 - OMA.S_mo_220018.blockD κ x).PosSemidef := by
  constructor
  · refine .of_dotProduct_mulVec_nonneg (symmD κ x) fun v => ?_
    rw [quadD]
    apply Finset.sum_nonneg
    intro j _
    split_ifs with hk
    · exact (blk_bounds κ hκ (fun a => v (j, a)) (x j) _ rfl hk).1
    · exact le_rfl
  · refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · exact isHermitian_one.sub (symmD κ x)
    rw [sub_mulVec, one_mulVec, dotProduct_sub, quadD]
    have hvv : star v ⬝ᵥ v = ∑ j, ∑ a, (v (j, a)) ^ 2 := by
      simp only [star_trivial, dotProduct, Fintype.sum_prod_type, sq]
    rw [hvv, ← Finset.sum_sub_distrib]
    apply Finset.sum_nonneg
    intro j _
    split_ifs with hk
    · exact sub_nonneg.mpr (blk_bounds κ hκ (fun a => v (j, a)) (x j) _ rfl hk).2
    · simp only [sub_zero]; exact Finset.sum_nonneg fun a _ => sq_nonneg _

theorem herm_map {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hM : M.IsHermitian) : IsSelfAdjoint (M.map Complex.ofRealHom) := by
  have hs : ∀ i j, M i j = M j i := fun i j => by
    have := hM.apply i j; simpa using this.symm
  show (M.map Complex.ofRealHom)ᴴ = M.map Complex.ofRealHom
  ext i j; simp [conjTranspose_apply, hs i j]

section
open scoped Matrix.Norms.L2Operator

theorem spec_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (k : ℂ) (hk : k ∈ spectrum ℂ M) : k = (k.re : ℂ) ∧ 0 ≤ k.re := by
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  have hsa : IsSelfAdjoint M := hM.1
  have hre := hsa.mem_spectrum_eq_re hk
  refine ⟨hre, ?_⟩
  have : k.re ∈ spectrum ℝ M := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    rw [hre] at hk
    simpa using hk
  rw [hM.1.spectrum_real_eq_range_eigenvalues] at this
  obtain ⟨i, hi⟩ := this
  rw [← hi]; exact hM.eigenvalues_nonneg i

theorem sa_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι ℂ)
    (ha : IsSelfAdjoint a) (r : ℝ) (hr : 0 ≤ r) (h : ∀ k ∈ spectrum ℂ a, ‖k‖ ≤ r) :
    ‖a‖ ≤ r := by
  haveI : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
  have e := ha.spectralRadius_eq_nnnorm
  have : ‖a‖₊ ≤ r.toNNReal := by
    rw [← ENNReal.coe_le_coe, ← e]
    refine iSup₂_le fun k hk => ?_
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hr]
    exact h k hk
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hr] at this
  exact this

end

end OMA.W267b

namespace OMA.W267b
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem sa_aff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : IsSelfAdjoint M) :
    IsSelfAdjoint (algebraMap ℂ (Matrix ι ι ℂ) 2 * M + algebraMap ℂ (Matrix ι ι ℂ) (-1)) := by
  unfold IsSelfAdjoint at *
  rw [star_add, star_mul, hM, ← algebraMap_star_comm, ← algebraMap_star_comm,
    ← Algebra.commutes]
  congr 2 <;> simp

theorem part2 : ∀ (d c : ℕ), 0 < d → 0 < c →
      ∀ (κ : ℝ), 0 < κ → ∀ x : Fin d → Fin c → ℝ,
      (∀ j, OMA.S_mo_220018.blockNorm x j ≠ κ) →
      ∀ G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ,
      G.PosSemidef → (1-G).PosSemidef →
      ∀ R : ℝ, 0 ≤ R →
      (∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2*l-1| ≤ R) →
      ∀ z ∈ spectrum ℂ ((OMA.S_mo_220018.productAB κ x G).map Complex.ofRealHom),
        ‖2*z-1‖ ≤ R := by
  intro d c hd hc κ hκ x _ G hG _ R hR hRspec z hz
  haveI : Nonempty (Fin d × Fin c) := ⟨(⟨0, hd⟩, ⟨0, hc⟩)⟩
  haveI : CompleteSpace (Matrix (Fin d × Fin c) (Fin d × Fin c) ℂ) :=
    FiniteDimensional.complete ℂ _
  set φ := (Complex.ofRealHom).mapMatrix (m := Fin d × Fin c) with hφdef
  have hφ : ∀ M : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ,
      M.map Complex.ofRealHom = φ M := fun _ => rfl
  set D := OMA.S_mo_220018.blockD κ x with hDdef
  set A := algebraMap ℂ (Matrix (Fin d × Fin c) (Fin d × Fin c) ℂ) with hA
  rw [hφ] at hz hRspec
  have hz2 := (aff _ z 2 (-1) two_ne_zero).mp hz
  have hfac : A 2 * φ (OMA.S_mo_220018.productAB κ x G) + A (-1) =
      (A 2 * φ G + A (-1)) * (A 2 * φ D + A (-1)) := by
    simp only [OMA.S_mo_220018.productAB, map_add, map_mul, map_sub, map_one, map_neg,
      map_ofNat, hDdef]
    noncomm_ring
  rw [hfac] at hz2
  have hn := spectrum.norm_le_norm_of_mem hz2
  have hGsa : IsSelfAdjoint (φ G) := herm_map G hG.1
  have hpD := psdD κ hκ.le x
  have hDc : (φ D).PosSemidef := psd_transfer D hpD.1
  have h1Dc : (φ (1 - D)).PosSemidef := psd_transfer _ hpD.2
  have hDsa : IsSelfAdjoint (φ D) := hDc.1
  have hG' : ‖A 2 * φ G + A (-1)‖ ≤ R := by
    refine sa_norm_le _ (sa_aff _ hGsa) R hR ?_
    intro k hk
    have hμ := (aff (φ G) ((k + 1) / 2) 2 (-1) two_ne_zero).mpr
      (by rw [show 2 * ((k + 1) / 2) + -1 = k by ring]; exact hk)
    have hre := hGsa.mem_spectrum_eq_re hμ
    have hl : ((k + 1) / 2).re ∈ spectrum ℝ (φ G) := by
      rw [← spectrum.algebraMap_mem_iff ℂ]
      rw [hre] at hμ
      simpa using hμ
    have hb := hRspec _ hl
    have hk' : k = ((2 * ((k + 1) / 2).re - 1 : ℝ) : ℂ) := by
      push_cast
      rw [← hre]; ring
    rw [hk', Complex.norm_real, Real.norm_eq_abs]
    exact hb
  have hD' : ‖A 2 * φ D + A (-1)‖ ≤ 1 := by
    refine sa_norm_le _ (sa_aff _ hDsa) 1 zero_le_one ?_
    intro k hk
    have hμ := (aff (φ D) ((k + 1) / 2) 2 (-1) two_ne_zero).mpr
      (by rw [show 2 * ((k + 1) / 2) + -1 = k by ring]; exact hk)
    obtain ⟨hre, hnn⟩ := spec_psd _ hDc _ hμ
    have hμ1 := (aff (φ D) ((k + 1) / 2) (-1) 1 (by norm_num)).mp hμ
    have he : A (-1) * φ D + A 1 = φ (1 - D) := by
      simp only [map_sub, map_neg, map_one]; noncomm_ring
    rw [he] at hμ1
    obtain ⟨_, hnn1⟩ := spec_psd _ h1Dc _ hμ1
    have hk' : k = ((2 * ((k + 1) / 2).re - 1 : ℝ) : ℂ) := by
      push_cast
      rw [← hre]; ring
    have : (-1 * ((k + 1) / 2) + 1).re = 1 - ((k + 1) / 2).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.neg_re,
        Complex.neg_im, Complex.one_im]
      ring
    rw [this] at hnn1
    rw [hk', Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖2 * z - 1‖ = ‖2 * z + -1‖ := by rw [sub_eq_add_neg]
    _ ≤ ‖(A 2 * φ G + A (-1)) * (A 2 * φ D + A (-1))‖ := hn
    _ ≤ ‖A 2 * φ G + A (-1)‖ * ‖A 2 * φ D + A (-1)‖ := norm_mul_le _ _
    _ ≤ R * 1 := mul_le_mul hG' hD' (norm_nonneg _) hR
    _ = R := mul_one R

end OMA.W267b

theorem OMA.solution : type_of% @OMA.S_mo_220018.main :=
  ⟨OMA.W267.part1, OMA.W267b.part2⟩
