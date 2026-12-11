import OMAStatements.S_mo_60917

open Set Matrix
open scoped BigOperators

namespace OMA
namespace NetworkProjection

open S_mo_60917

private lemma unitFlow {m : ℕ} (x : Fin m → ℝ) :
    x ∈ flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1, 1] (fun _ => 1) ↔
      x ∈ stdSimplex ℝ (Fin m) := by
  classical
  change (_ = _ ∧ _) ↔ (∀ e, 0 ≤ x e) ∧ ∑ e, x e = 1
  have heq : (fun i e => (if i = (1 : Fin 2) then 1 else 0 : ℝ) -
      (if i = (0 : Fin 2) then 1 else 0) : Matrix (Fin 2) (Fin m) ℝ) *ᵥ x =
      ![-1, 1] ↔ ∑ e, x e = 1 := by
    constructor
    · intro h
      simpa [Matrix.mulVec, dotProduct] using congrFun h (1 : Fin 2)
    · intro h
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, h]
  rw [heq]
  constructor
  · exact fun h => ⟨fun e => (h.2 e).1, h.1⟩
  · rintro ⟨hp, hs⟩
    refine ⟨hs, fun e => ⟨hp e, ?_⟩⟩
    rw [← hs]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ e)

private lemma upper (d m : ℕ) (v : Fin m → Fin d → ℝ) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      L '' flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) =
        convexHull ℝ (range v) := by
  classical
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    ∑ e, (LinearMap.proj e : (Fin m → ℝ) →ₗ[ℝ] ℝ).smulRight (v e)
  have hL (x : Fin m → ℝ) : L x = ∑ e, x e • v e := by simp [L]
  refine ⟨L, ?_⟩
  have hflow : flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1,1] (fun _ => 1) =
      stdSimplex ℝ (Fin m) := Set.ext unitFlow
  rw [hflow]
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_convexHull_of_exists_fintype x v hx.1 hx.2 (by
      exact fun i => mem_range_self i) (hL x).symm
  · apply convexHull_min _ ((convex_stdSimplex ℝ (Fin m)).linear_image L)
    rintro _ ⟨e, rfl⟩
    refine ⟨Pi.single e 1, ?_, ?_⟩
    · exact ⟨fun i => by by_cases h : i = e <;> simp [h], by simp⟩
    · rw [hL]
      simp [Pi.single_apply, Finset.sum_ite_eq']

/-- The binary digits give each of the consecutive denominators. -/
private lemma binary (d k : ℕ) (hk : k < 2^d) :
    ∃ b : Fin d → ℝ, (∀ i, b i = 0 ∨ b i = 1) ∧
      ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * b i = k := by
  induction d generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [this]⟩
  | succ d ih =>
    have hk' : k / 2 < 2^d := by rw [pow_succ] at hk; omega
    obtain ⟨b, hb, hs⟩ := ih (k / 2) hk'
    refine ⟨Fin.cons ((k % 2 : ℕ) : ℝ) b, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        simpa using this
      · simpa using hb j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
        Fin.val_succ, pow_succ]
      rw [show (∑ i : Fin d, (2 : ℝ) ^ (i : ℕ) * 2 * b i) =
          2 * ∑ i : Fin d, (2 : ℝ) ^ (i : ℕ) * b i by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring, hs]
      exact_mod_cast (show k % 2 + 2 * (k / 2) = k by omega)

private lemma cubePoint {d : ℕ} (k : Fin (2^d)) :
    ∃ y, y ∈ cube d ∧ y.1 = 1 / ((2^d)^2 + (k : ℕ) : ℕ) ∧
      (∀ z ∈ cube d, ∀ w ∈ cube d, z + w = y + y → z = y ∧ w = y) := by
  obtain ⟨b, hb, hsum⟩ := binary d k k.isLt
  let a : ℝ := ((2^d)^2 : ℕ)
  let t : ℝ := 1 / (a + k)
  have ha : 0 < a + (k : ℕ) := by dsimp [a]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  let y : ℝ × (Fin d → ℝ) := (t, fun i => t * b i)
  have hcalc (r : ℝ) : a * r + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * (r * b i) =
      (a + k) * r := by
    rw [show (∑ i : Fin d, (2 : ℝ)^(i : ℕ) * (r * b i)) =
        r * ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * b i by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring, hsum]
    ring
  have htEq : (a + (k : ℕ)) * t = 1 := by dsimp [t]; field_simp
  refine ⟨y, ⟨?_, ?_⟩, by simp [y, t, a, Nat.cast_add], ?_⟩
  · intro i
    rcases hb i with hi | hi <;> simp [y, hi, ht.le]
  · change a * t + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * (t * b i) = 1
    rw [hcalc, htEq]
  · intro z hz w hw he
    have hfirst : z.1 + w.1 = t + t := congrArg Prod.fst he
    have hcoord (i : Fin d) : z.2 i + w.2 i = t * b i + t * b i :=
      congrArg (fun p : ℝ × (Fin d → ℝ) => p.2 i) he
    have hh (i : Fin d) : z.2 i = z.1 * b i ∧ w.2 i = w.1 * b i := by
      have hz' := hz.1 i
      have hw' := hw.1 i
      have he' := hcoord i
      rcases hb i with hi | hi <;> rw [hi] at he' ⊢ <;> simp at he' ⊢ <;>
        constructor <;> linarith [hz'.1, hz'.2, hw'.1, hw'.2]
    have huniq (p : ℝ × (Fin d → ℝ)) (hp : p ∈ cube d)
        (hp' : ∀ i, p.2 i = p.1 * b i) : p = y := by
      have h := hp.2
      change a * p.1 + ∑ i : Fin d, (2 : ℝ)^(i : ℕ) * p.2 i = 1 at h
      simp_rw [hp', hcalc] at h
      have hpt : p.1 = t := mul_left_cancel₀ ha.ne' (h.trans htEq.symm)
      exact Prod.ext hpt (funext fun i => (hp' i).trans (by rw [hpt]))
    exact ⟨huniq z hz (fun i => (hh i).1), huniq w hw (fun i => (hh i).2)⟩

/-- Consecutive reciprocals have a large common denominator. -/
private lemma consecutive {N D : ℕ} (hN : 2 ≤ N) (hD : 0 < D)
    (h : ∀ i : Fin N, ∃ z : ℤ, (D : ℝ) / ((N^2 + (i : ℕ) : ℕ) : ℝ) = z) :
    N^N < D := by
  have ascPos (a k : ℕ) (ha : 0 < a) : (0 : ℝ) < (a.ascFactorial k : ℕ) := by
    exact_mod_cast (Nat.pow_pos ha : 0 < a^k).trans_le (Nat.pow_succ_le_ascFactorial a k)
  have integral (k a : ℕ) (ha : 0 < a)
      (hi : ∀ i ≤ k, ∃ z : ℤ, (D : ℝ) / ((a + i : ℕ) : ℝ) = z) :
      ∃ z : ℤ, (D : ℝ) * k.factorial / (a.ascFactorial (k+1) : ℝ) = z := by
    induction k generalizing a with
    | zero => simpa [Nat.ascFactorial_succ] using hi 0 le_rfl
    | succ k ih =>
      obtain ⟨z, hz⟩ := ih a ha (fun i hi' => hi i (by omega))
      obtain ⟨w, hw⟩ := ih (a+1) (by omega) (fun i hi' => by
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hi (i+1) (by omega))
      let B : ℝ := (a.ascFactorial (k+2) : ℕ)
      let C : ℝ := (a.ascFactorial (k+1) : ℕ)
      let E : ℝ := ((a+1).ascFactorial (k+1) : ℕ)
      have hB : 0 < B := ascPos a (k+2) ha
      have h0 : B = ((a : ℝ) + k + 1) * C := by
        dsimp [B, C]
        rw [show k + 2 = (k+1).succ by omega, Nat.ascFactorial_succ]
        push_cast
        ring
      have h1 : B = a * E := by
        dsimp [B, E]
        exact_mod_cast (Nat.ascFactorial_succ.trans (Nat.succ_ascFactorial a (k+1)).symm :
          a.ascFactorial (k+2) = a * (a+1).ascFactorial (k+1))
      change (D : ℝ) * k.factorial / C = z at hz
      change (D : ℝ) * k.factorial / E = w at hw
      have hC : C ≠ 0 := by intro h; simp [h] at h0; linarith
      have hE : E ≠ 0 := by intro h; simp [h] at h1; linarith
      refine ⟨z-w, ?_⟩
      change (D : ℝ) * (k+1).factorial / B = ((z-w : ℤ) : ℝ)
      push_cast
      apply (div_eq_iff hB.ne').2
      have hz' := (div_eq_iff hC).1 hz
      have hw' := (div_eq_iff hE).1 hw
      calc
        _ = ((a : ℝ) + k + 1) * ((D : ℝ) * k.factorial) -
            (a : ℝ) * ((D : ℝ) * k.factorial) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
        _ = ((z : ℝ) - w) * B := by
          rw [sub_mul]
          congr 1
          · rw [hz', h0]; ring
          · rw [hw', h1]; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  let N := k+1
  obtain ⟨z, hz⟩ := integral k (N^2) (by dsimp [N]; positivity)
    (fun i hi => h ⟨i, by omega⟩)
  have ha : (0 : ℝ) < ((N^2).ascFactorial N : ℕ) :=
    ascPos (N^2) N (by dsimp [N]; positivity)
  have hpos : (0 : ℝ) < (D : ℝ) * k.factorial / ((N^2).ascFactorial N : ℕ) :=
    div_pos (by positivity) ha
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by
    have hz0 : (0 : ℤ) < z := by exact_mod_cast (hz ▸ hpos)
    exact_mod_cast (show (1 : ℤ) ≤ z by omega)
  have hleR : (((N^2).ascFactorial N : ℕ) : ℝ) ≤ (D : ℝ) * k.factorial := by
    have hh := (le_div_iff₀ ha).1 (hz ▸ hz1)
    simpa using hh
  have hle : (N^2).ascFactorial N ≤ D * k.factorial := by exact_mod_cast hleR
  have hfac : k.factorial ≤ N^k := k.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) _)
  have hc : N^(N+N) ≤ D * N^k := calc
    _ = (N^2)^N := by rw [← pow_mul]; congr 1; omega
    _ ≤ (N^2).ascFactorial N := Nat.pow_succ_le_ascFactorial _ _
    _ ≤ D * k.factorial := hle
    _ ≤ D * N^k := Nat.mul_le_mul_left _ hfac
  have hk : N+N = (N+1)+k := by dsimp [N]; omega
  rw [hk, pow_add] at hc
  have hlarge : N^(N+1) ≤ D := Nat.le_of_mul_le_mul_right hc (by dsimp [N]; positivity)
  exact (Nat.pow_lt_pow_right hN (by omega)).trans_le hlarge

/-- Independent columns have an invertible restriction to a set of rows.
adapted from `exists_row_minor` in wp-turan-s-brick-factory-problem.lean. -/
private lemma squareRows {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (h : Function.Injective A.mulVec) :
    ∃ r : κ ↪ ι, (A.submatrix r id).det ≠ 0 := by
  classical
  obtain ⟨ρ, r, hr, hspan, hind⟩ := exists_linearIndependent' ℝ A.row
  let : Fintype ρ := Fintype.ofInjective r hr
  have hc : Fintype.card ρ = Fintype.card κ := by
    rw [← finrank_span_eq_card hind, hspan, ← A.rank_eq_finrank_span_row,
      A.rank_eq_finrank_span_cols, finrank_span_eq_card (Matrix.mulVec_injective_iff.mp h)]
  let e : κ ≃ ρ := Fintype.equivOfCardEq hc.symm
  let R : κ ↪ ι := ⟨r ∘ e, hr.comp e.injective⟩
  refine ⟨R, ?_⟩
  have hi : LinearIndependent ℝ (A.submatrix R id).row :=
    hind.comp e e.injective
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hi)))

private lemma detBound {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (h : ∀ i j, |A i j| ≤ 1) :
    A.det.natAbs ≤ (Fintype.card κ).factorial := by
  have ha : |A.det| ≤ ((Fintype.card κ).factorial : ℤ) := by
    rw [Matrix.det_apply']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ σ : Equiv.Perm κ, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, abs_unit_intCast, one_mul, Finset.abs_prod]
        exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => h _ _)
      _ = _ := by simp [Fintype.card_perm]
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

private lemma smallDenominator {N : ℕ} {κ : Type} [Fintype κ]
    (hN : 2 ≤ N) (hκ : 4 * Fintype.card κ ≤ N)
    (A : Matrix (Fin N) κ ℤ) (hA : ∀ i j, |A i j| ≤ 1) (v : κ → ℝ)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 1 / ((N^2 + (i : ℕ) : ℕ) : ℝ)) :
    False := by
  classical
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let A' := A.map f
  obtain ⟨ρ, c, hc, hspan, hind⟩ := exists_linearIndependent' ℝ A'.col
  let : Fintype ρ := Fintype.ofInjective c hc
  let C : Matrix (Fin N) ρ ℤ := A.submatrix id c
  let C' := C.map f
  have hrange : LinearMap.range C'.mulVecLin = LinearMap.range A'.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    exact hspan
  have hCi : Function.Injective C'.mulVec := Matrix.mulVec_injective_iff.2 hind
  let a (i : Fin N) : ℕ := N^2 + i
  let y (i : Fin N) : ℝ := 1 / (a i : ℝ)
  have hv' : A' *ᵥ v = y := funext hv
  obtain ⟨x, hx⟩ : y ∈ LinearMap.range C'.mulVecLin := by
    rw [hrange]
    exact ⟨v, hv'⟩
  obtain ⟨r, hr⟩ := squareRows C' hCi
  let B : Matrix ρ ρ ℤ := C.submatrix r id
  let B' := f.mapMatrix B
  have hB : B'.det ≠ 0 := hr
  have hb : B.det ≠ 0 := by
    intro h
    apply hB
    rw [← f.map_det, h, map_zero]
  have hbmul : B' *ᵥ x = y ∘ r := by
    funext j
    exact congrFun hx (r j)
  let P : ℕ := ∏ j : ρ, a (r j)
  have hapos (i : Fin N) : 0 < a i := by dsimp [a]; positivity
  have hP : 0 < P := Finset.prod_pos fun _ _ => hapos _
  have hab (j : ρ) : a (r j) ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  let z (j : ρ) : ℤ := (P / a (r j) : ℕ)
  have hz (j : ρ) : (P : ℝ) * y (r j) = z j := by
    obtain ⟨k, hk⟩ := hab j
    have hap : a (r j) ≠ 0 := (hapos _).ne'
    have hap' : (a (r j) : ℝ) ≠ 0 := by exact_mod_cast hap
    simp only [y, z, hk, Nat.mul_div_cancel_left _ (hapos _), Nat.cast_mul, Int.cast_natCast]
    field_simp
  let w := B.adjugate *ᵥ z
  have hw (j : ρ) : (w j : ℝ) = (B.det : ℝ) * (P : ℝ) * x j := by
    change f (B.adjugate.mulVec z j) = _
    rw [f.map_mulVec]
    change (f.mapMatrix B.adjugate *ᵥ (fun j => (z j : ℝ))) j = _
    rw [f.map_adjugate]
    change (B'.adjugate *ᵥ (fun j => (z j : ℝ))) j = _
    simp_rw [← hz]
    change (B'.adjugate *ᵥ ((P : ℝ) • (y ∘ r))) j = _
    rw [← hbmul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← f.map_det]
    change (P : ℝ) * ((B.det : ℝ) * x j) = _
    ring
  have hInt (i : Fin N) : ((C *ᵥ w) i : ℝ) = (B.det : ℝ) * (P : ℝ) * y i := by
    change f ((C *ᵥ w) i) = _
    rw [f.map_mulVec]
    change (C' *ᵥ (fun j => (w j : ℝ))) i = _
    simp_rw [hw]
    change (C' *ᵥ (((B.det : ℝ) * (P : ℝ)) • x)) i = _
    rw [Matrix.mulVec_smul]
    exact congrArg (fun t : Fin N → ℝ => ((B.det : ℝ) * (P : ℝ)) * t i) hx
  let D : ℕ := B.det.natAbs * P
  have hD : 0 < D := Nat.mul_pos (Int.natAbs_pos.mpr hb) hP
  have hlarge := consecutive hN hD (fun i => by
    refine ⟨|(C *ᵥ w) i|, ?_⟩
    simp only [Int.cast_abs, hInt, abs_mul]
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P),
      abs_of_nonneg (show 0 ≤ y i by dsimp [y]; positivity)]
    simp only [D, a, y, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, div_eq_mul_inv, one_mul])
  have hcard : Fintype.card ρ ≤ Fintype.card κ := Fintype.card_le_of_injective c hc
  have hdet : B.det.natAbs ≤ N^(Fintype.card ρ) :=
    (detBound B (fun i j => hA (r i) (c j))).trans
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _))
  have hPbound : P ≤ (N^3)^(Fintype.card ρ) := by
    change P ≤ (N^3)^((Finset.univ : Finset ρ).card)
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro j _
    have hj := (r j).isLt
    dsimp [a]
    have hN2 : N ≤ N^2 := by nlinarith
    have hN3 : 2 * N^2 ≤ N^3 := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (N^2) hN]
    omega
  have hbound : D ≤ N^(4 * Fintype.card ρ) := calc
    _ ≤ N^(Fintype.card ρ) * (N^3)^(Fintype.card ρ) := Nat.mul_le_mul hdet hPbound
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  exact (not_lt_of_ge (hbound.trans (Nat.pow_le_pow_right (by omega) (by omega)))) hlarge

private def incidence {V E : Type} [DecidableEq V] (tail head : E → V) :
    Matrix V E ℤ :=
  fun i e => (if i = head e then 1 else 0) - (if i = tail e then 1 else 0)

private lemma signBound {a : ℤ} (h : a ∈ range (SignType.cast : SignType → ℤ)) :
    |a| ≤ 1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp

private lemma signRange {a : ℤ} (h : |a| ≤ 1) :
    a ∈ range (SignType.cast : SignType → ℤ) := by
  have : a = -1 ∨ a = 0 ∨ a = 1 := by have := abs_le.mp h; omega
  rcases this with rfl | rfl | rfl
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

/-- Expanding along a column with at most one nonzero entry proves total unimodularity. -/
private lemma incidenceTU {V E : Type} [DecidableEq V] (tail head : E → V) :
    (incidence tail head).IsTotallyUnimodular := by
  classical
  intro k
  induction k with
  | zero => intro f g _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    let A := (incidence tail head).submatrix f g
    have hsum (p : V) : (∑ i : Fin (k+1), (if f i = p then 1 else 0 : ℤ)) =
        if ∃ i, f i = p then 1 else 0 := by
      split_ifs with hp
      · obtain ⟨i, hi⟩ := hp
        rw [Fintype.sum_eq_single i]
        · simp [hi]
        · intro j hj
          simp [show f j ≠ p from fun h => hj (hf (h.trans hi.symm))]
      · push Not at hp
        simp [hp]
    by_cases hz : ∀ j, ∑ i, A i j = 0
    · refine ⟨0, ?_⟩
      change 0 = A.det
      symm
      by_contra hn
      have hdet : Aᵀ.det ≠ 0 := by simpa using hn
      have he : Aᵀ.mulVec (fun _ => (1 : ℤ)) = Aᵀ.mulVec 0 := by
        funext j
        simpa [Matrix.mulVec, dotProduct] using hz j
      have he' := congrFun (Matrix.mulVec_injective_of_det_ne_zero hdet he) 0
      norm_num at he'
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      have hneq : (if ∃ i, f i = head (g j) then 1 else 0 : ℤ) -
          (if ∃ i, f i = tail (g j) then 1 else 0 : ℤ) ≠ 0 := by
        simpa only [A, Matrix.submatrix_apply, incidence, Finset.sum_sub_distrib, hsum] using hj
      have hs : ∃ i, ∀ l, l ≠ i → A l j = 0 := by
        by_cases hh : ∃ i, f i = head (g j)
        · have ht : ¬ ∃ i, f i = tail (g j) := by
            intro ht
            simp [hh, ht] at hneq
          obtain ⟨i, hi⟩ := hh
          refine ⟨i, fun l hl => ?_⟩
          have hl' : f l ≠ head (g j) := fun h => hl (hf (h.trans hi.symm))
          simp [A, incidence, hl', show f l ≠ tail (g j) from fun h => ht ⟨l, h⟩]
        · have ht : ∃ i, f i = tail (g j) := by
            by_contra ht
            simp [hh, ht] at hneq
          obtain ⟨i, hi⟩ := ht
          refine ⟨i, fun l hl => ?_⟩
          have hl' : f l ≠ tail (g j) := fun h => hl (hf (h.trans hi.symm))
          simp [A, incidence, hl', show f l ≠ head (g j) from fun h => hh ⟨l, h⟩]
      obtain ⟨i, hi⟩ := hs
      change A.det ∈ range (SignType.cast : SignType → ℤ)
      apply signRange
      rw [Matrix.det_succ_column A j, Fintype.sum_eq_single i]
      · rw [abs_mul, abs_mul, abs_pow]
        have hij : |A i j| ≤ 1 := by
          dsimp [A, incidence]
          split_ifs <;> norm_num
        have hminor := signBound (ih (f ∘ i.succAbove) (g ∘ j.succAbove)
          (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective))
        change |(A.submatrix i.succAbove j.succAbove).det| ≤ 1 at hminor
        calc
          _ = |A i j| * |(A.submatrix i.succAbove j.succAbove).det| := by norm_num
          _ ≤ 1 * 1 := mul_le_mul hij hminor (abs_nonneg _) (by norm_num)
          _ = _ := by norm_num
      · intro l hl
        rw [hi l hl, mul_zero, zero_mul]

private lemma liftedPoint {d n m : ℕ} {tail head : Fin m → Fin n}
    {s : Fin n → ℝ} {u : Fin m → ℝ}
    {L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ))}
    (hL : cube d = L '' flow tail head s u)
    {y : ℝ × (Fin d → ℝ)} (hy : y ∈ cube d)
    (hv : ∀ z ∈ cube d, ∀ w ∈ cube d, z + w = y + y → z = y ∧ w = y) :
    ∃ x, x ∈ flow tail head s u ∧ L x = y ∧
      ∀ z ∈ flow tail head s u, ∀ w ∈ flow tail head s u, z + w = x + x → z = x := by
  let A : Matrix (Fin n) (Fin m) ℝ := fun i e =>
    (if i = head e then 1 else 0) - (if i = tail e then 1 else 0)
  let F : Set (Fin m → ℝ) := {x ∈ flow tail head s u | L x = y}
  have hF : F = Icc 0 u ∩ ({x | A.mulVec x = s} ∩ {x | L x = y}) := by
    ext x
    change (A.mulVec x = s ∧ (∀ e, 0 ≤ x e ∧ x e ≤ u e)) ∧ L x = y ↔
      (0 ≤ x ∧ x ≤ u) ∧ (A.mulVec x = s ∧ L x = y)
    simp only [Pi.le_def, Pi.zero_apply, forall_and]
    tauto
  have hcompact : IsCompact F := by
    rw [hF]
    apply isCompact_Icc.inter_right
    exact (isClosed_eq A.mulVecLin.continuous_of_finiteDimensional continuous_const).inter
      (isClosed_eq L.continuous_of_finiteDimensional continuous_const)
  obtain ⟨a, ha, hLa⟩ := hL ▸ hy
  obtain ⟨x, hx⟩ := hcompact.extremePoints_nonempty ⟨a, ha, hLa⟩
  refine ⟨x, hx.1.1, hx.1.2, ?_⟩
  intro z hz w hw he
  have hzw : L z = y ∧ L w = y := by
    apply hv (L z) (hL.symm ▸ mem_image_of_mem L hz) (L w) (hL.symm ▸ mem_image_of_mem L hw)
    simpa only [map_add, hx.1.2] using congrArg L he
  apply hx.2 (show z ∈ F from ⟨hz, hzw.1⟩) (show w ∈ F from ⟨hw, hzw.2⟩)
  have hm : midpoint ℝ z w = x := by
    rw [midpoint_eq_smul_add, he, ← two_smul ℝ x, smul_smul]
    norm_num
  rw [← hm]
  exact midpoint_mem_openSegment z w

private def endpoints {n m : ℕ} (tail head : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.image tail ∪ Finset.univ.image head

private def flowData {n m : ℕ} (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u : Fin m → ℝ) :
    (↥(endpoints tail head) ⊕ Fin m) → ℝ :=
  Sum.elim (s ∘ Subtype.val) u

/-- The equality and saturated bound rows of a flow vertex determine it uniquely. -/
private lemma activeInjective {n m : ℕ} (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u x : Fin m → ℝ) (hx : x ∈ flow tail head s u)
    (hv : ∀ z ∈ flow tail head s u, ∀ w ∈ flow tail head s u, z + w = x + x → z = x)
    (A : Matrix (↥(endpoints tail head) ⊕ Fin m) (Fin m) ℝ)
    (hA : ∀ i e, A (.inl i) e = (if i.val = head e then 1 else 0) -
      (if i.val = tail e then 1 else 0))
    (hB : ∀ i e, A (.inr i) e = if (x i = 0 ∨ x i = u i) ∧ i = e then 1 else 0) :
    Function.Injective A.mulVec := by
  classical
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
  intro q hq
  by_contra hn
  obtain ⟨e, _⟩ := Function.ne_iff.mp hn
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨e, Finset.mem_univ _⟩
  have hq0 (i : Fin m) (hi : x i = 0 ∨ x i = u i) : q i = 0 := by
    have h := congrFun hq (.inr i)
    simpa [Matrix.mulVec, dotProduct, hB, hi] using h
  let B : Matrix (Fin n) (Fin m) ℝ := fun i e =>
    (if i = head e then 1 else 0) - (if i = tail e then 1 else 0)
  have hBq : B *ᵥ q = 0 := by
    funext i
    by_cases hi : i ∈ endpoints tail head
    · have h := congrFun hq (.inl (⟨i, hi⟩ : ↥(endpoints tail head)))
      simpa [Matrix.mulVec, dotProduct, hA, B] using h
    · have ht (e : Fin m) : i ≠ tail e := fun h => hi (by
        rw [h]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hh (e : Fin m) : i ≠ head e := fun h => hi (by
        rw [h]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      simp [B, Matrix.mulVec, dotProduct, hh, ht]
  let δ (i : Fin m) : ℝ :=
    if x i = 0 ∨ x i = u i then 1 else min (x i) (u i - x i) / (|q i| + 1)
  have hδ (i : Fin m) : 0 < δ i := by
    dsimp [δ]
    split_ifs with hi
    · norm_num
    · have hb := hx.2 i
      push Not at hi
      exact div_pos (lt_min (lt_of_le_of_ne hb.1 (Ne.symm hi.1))
        (sub_pos.mpr (lt_of_le_of_ne hb.2 hi.2))) (by positivity)
  let ε := Finset.univ.inf' hne δ
  have hε : 0 < ε := (Finset.lt_inf'_iff _).2 (fun i _ => hδ i)
  have hεle (i : Fin m) : ε ≤ δ i := Finset.inf'_le _ (Finset.mem_univ i)
  have hStep (i : Fin m) : |ε * q i| ≤ x i ∧ |ε * q i| ≤ u i - x i := by
    by_cases hi : x i = 0 ∨ x i = u i
    · simpa [hq0 i hi, sub_nonneg] using hx.2 i
    · have h := hεle i
      simp only [δ, if_neg hi] at h
      have hh := (le_div_iff₀ (by positivity : 0 < |q i| + 1)).1 h
      rw [abs_mul, abs_of_pos hε]
      apply le_min_iff.mp
      linarith
  let z := x + ε • q
  let w := x - ε • q
  have hb : B.mulVec x = s := hx.1
  have hz : z ∈ flow tail head s u := by
    refine ⟨?_, ?_⟩
    · change B.mulVec (x + ε • q) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hBq, smul_zero, add_zero, hb]
    · intro i
      have hl := abs_le.mp (hStep i).1
      have hu := abs_le.mp (hStep i).2
      change 0 ≤ x i + ε * q i ∧ x i + ε * q i ≤ u i
      exact ⟨by linarith, by linarith⟩
  have hw : w ∈ flow tail head s u := by
    refine ⟨?_, ?_⟩
    · change B.mulVec (x - ε • q) = _
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBq, smul_zero, sub_zero, hb]
    · intro i
      have hl := abs_le.mp (hStep i).1
      have hu := abs_le.mp (hStep i).2
      change 0 ≤ x i - ε * q i ∧ x i - ε * q i ≤ u i
      exact ⟨by linarith, by linarith⟩
  have he : z + w = x + x := by dsimp [z, w]; abel
  have hh := hv z hz w hw he
  apply hn
  funext i
  have heq : x i + ε * q i = x i := congrFun hh i
  have h0 : ε * q i = 0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left hε.ne'

/-- The coordinates of a flow vertex are signed sums of supplies and capacities. -/
private lemma flowCoefficients {n m : ℕ} (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u x : Fin m → ℝ) (hx : x ∈ flow tail head s u)
    (hv : ∀ z ∈ flow tail head s u, ∀ w ∈ flow tail head s u, z + w = x + x → z = x) :
    ∃ C : Matrix (Fin m) (↥(endpoints tail head) ⊕ Fin m) ℤ,
      (∀ e j, |C e j| ≤ 1) ∧
      ∀ e, x e = ∑ j, (C e j : ℝ) * flowData tail head s u j := by
  classical
  let S := ↥(endpoints tail head) ⊕ Fin m
  let I : Matrix (↥(endpoints tail head)) (Fin m) ℤ :=
    (incidence tail head).submatrix Subtype.val id
  let K : Matrix (Fin m) (Fin m) ℤ := fun i e =>
    if (x i = 0 ∨ x i = u i) ∧ i = e then 1 else 0
  let A : Matrix S (Fin m) ℤ := Matrix.fromRows I K
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let A' := A.map f
  have hA : ∀ i e, A' (.inl i) e = (if i.val = head e then 1 else 0) -
      (if i.val = tail e then 1 else 0) := by
    intro i e
    change (((if i.val = head e then 1 else 0 : ℤ) -
      (if i.val = tail e then 1 else 0 : ℤ) : ℤ) : ℝ) = _
    split_ifs <;> norm_num
  have hK : ∀ i e, A' (.inr i) e = if (x i = 0 ∨ x i = u i) ∧ i = e then 1 else 0 := by
    intro i e
    change ((K i e : ℤ) : ℝ) = _
    simp [K, apply_ite]
  have hTU : A.IsTotallyUnimodular := by
    have hI : I.IsTotallyUnimodular := (incidenceTU tail head).submatrix _ _
    apply hI.fromRows_unitlike
    intro _ i
    by_cases hi : x i = 0 ∨ x i = u i
    · refine ⟨i, 1, funext fun j => ?_⟩
      by_cases h : i = j
      · subst j
        simp [K, hi]
      · simp [K, hi, h, Ne.symm h]
    · exact ⟨i, 0, funext fun j => by simp [K, hi]⟩
  let keep : S → Prop := Sum.elim (fun _ => True) (fun e => x e = u e)
  let b (i : S) : ℝ := if keep i then flowData tail head s u i else 0
  have hAx : A' *ᵥ x = b := by
    funext i
    cases i with
    | inl i =>
      simpa [Matrix.mulVec, dotProduct, hA, b, keep, flowData] using congrFun hx.1 i.val
    | inr i =>
      by_cases hu : x i = u i
      · simp [Matrix.mulVec, dotProduct, hK, hu, b, keep, flowData]
      · change (A' *ᵥ x) (.inr i) = if x i = u i then u i else 0
        rw [if_neg hu]
        by_cases h0 : x i = 0 <;> simp [Matrix.mulVec, dotProduct, hK, hu, h0]
  have hAi := activeInjective tail head s u x hx hv A' hA hK
  obtain ⟨r, hr⟩ := squareRows A' hAi
  let B : Matrix (Fin m) (Fin m) ℤ := A.submatrix r id
  let B' := f.mapMatrix B
  have hB : B'.det ≠ 0 := hr
  have hb : B.det ≠ 0 := by
    intro h
    apply hB
    dsimp [B']
    rw [← f.map_det, h, map_zero]
  have hBtu : B.IsTotallyUnimodular := hTU.submatrix _ _
  have hdetBound : |B.det| ≤ 1 :=
    signBound (((Matrix.isTotallyUnimodular_iff B).mp hBtu) m id id)
  have hdet : B.det = 1 ∨ B.det = -1 := by
    have := abs_le.mp hdetBound
    omega
  have hdetSq : (B.det : ℝ) * (B.det : ℝ) = 1 := by rcases hdet with h|h <;> simp [h]
  have hAdj : ∀ e j, |B.adjugate e j| ≤ 1 := by
    intro e j
    cases m with
    | zero => exact e.elim0
    | succ m =>
      rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow]
      simpa using signBound (((Matrix.isTotallyUnimodular_iff B).mp hBtu) m j.succAbove e.succAbove)
  let J (e j : Fin m) : ℤ := B.det * B.adjugate e j
  have hJ (e j : Fin m) : |J e j| ≤ 1 := by
    change |B.det * B.adjugate e j| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul hdetBound (hAdj e j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hBx : B' *ᵥ x = b ∘ r := by
    funext j
    exact congrFun hAx (r j)
  have ha : (f.mapMatrix B.adjugate) *ᵥ (b ∘ r) = (B.det : ℝ) • x := by
    rw [f.map_adjugate]
    change B'.adjugate *ᵥ (b ∘ r) = _
    rw [← hBx, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [show B'.det = (B.det : ℝ) from (f.map_det B).symm]
  have hsolve (e : Fin m) : (∑ j, (J e j : ℝ) * b (r j)) = x e := by
    simp only [J, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
    change (B.det : ℝ) * (((f.mapMatrix B.adjugate) *ᵥ (b ∘ r)) e) = _
    rw [ha]
    change (B.det : ℝ) * ((B.det : ℝ) * x e) = _
    rw [← mul_assoc, hdetSq, one_mul]
  let T (e : Fin m) : S → ℤ := Function.extend r (J e) fun _ => 0
  have hT (e : Fin m) (i : S) : |T e i| ≤ 1 := by
    by_cases hi : ∃ j, r j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa [T, r.injective.extend_apply] using hJ e j
    · simp [T, Function.extend_apply' _ _ _ hi]
  let C : Matrix (Fin m) S ℤ := fun e i => if keep i then T e i else 0
  refine ⟨C, fun e i => ?_, fun e => ?_⟩
  · dsimp [C]
    split_ifs
    · exact hT e i
    · norm_num
  rw [← hsolve e]
  symm
  calc
    _ = ∑ i : S, (T e i : ℝ) * b i := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : keep i <;> simp [C, b, hi]
    _ = ∑ i ∈ Finset.univ.map r, (T e i : ℝ) * b i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hi' : ¬ ∃ j, r j = i := by simpa using hi
      simp [T, Function.extend_apply' _ _ _ hi']
    _ = _ := by simp [Finset.sum_map, T, r.injective.extend_apply]

private lemma lower (d n m : ℕ) (hd : 0 < d)
    (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ)
    (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
    (hL : cube d = L '' flow tail head s u) : 2^d + 1 ≤ 12 * m^2 := by
  classical
  by_contra h
  have hnot : 12 * m^2 ≤ 2^d := by omega
  let N := 2^d
  have hN : 2 ≤ N := by
    dsimp [N]
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
  have hv (k : Fin N) : ∃ x, x ∈ flow tail head s u ∧
      (L x).1 = 1 / ((N^2 + (k : ℕ) : ℕ) : ℝ) ∧
      ∀ z ∈ flow tail head s u, ∀ w ∈ flow tail head s u, z + w = x + x → z = x := by
    obtain ⟨y, hy, hy1, hy2⟩ := cubePoint k
    obtain ⟨x, hx, hxy, hxe⟩ := liftedPoint hL hy hy2
    exact ⟨x, hx, (congrArg Prod.fst hxy).trans hy1, hxe⟩
  choose x hx hxy hxe using hv
  choose C hC hCx using fun k => flowCoefficients tail head s u (x k) (hx k) (hxe k)
  let S := ↥(endpoints tail head) ⊕ Fin m
  let κ := Fin m × S
  let A : Matrix (Fin N) κ ℤ := fun k ei => C k ei.1 ei.2
  let ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ (Fin d → ℝ)).comp L
  let weight (e : Fin m) : ℝ := ℓ (Pi.single e 1)
  let v (ei : κ) : ℝ := weight ei.1 * flowData tail head s u ei.2
  have hℓ (w : Fin m → ℝ) : ℓ w = ∑ e, weight e * w e := by
    have hw : ∑ e : Fin m, w e • Pi.single e (1 : ℝ) = w := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp
    conv_lhs => rw [← hw]
    simp [weight, mul_comm]
  have hv' (k : Fin N) :
      ∑ j, (A k j : ℝ) * v j = 1 / ((N^2 + (k : ℕ) : ℕ) : ℝ) := by
    rw [← hxy k]
    change _ = ℓ (x k)
    rw [Fintype.sum_prod_type, hℓ]
    apply Finset.sum_congr rfl
    intro e _
    rw [hCx, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [A, v]
    ring
  have hend : (endpoints tail head).card ≤ 2 * m := calc
    _ ≤ (Finset.univ.image tail).card + (Finset.univ.image head).card :=
      Finset.card_union_le _ _
    _ ≤ m + m := Nat.add_le_add (by simpa using Finset.card_image_le (s := Finset.univ) (f := tail))
      (by simpa using Finset.card_image_le (s := Finset.univ) (f := head))
    _ = _ := by omega
  have hκ : 4 * Fintype.card κ ≤ N := by
    have hc : Fintype.card κ = m * ((endpoints tail head).card + m) := by simp [κ, S]
    rw [hc]
    have hh := Nat.mul_le_mul_left m (show (endpoints tail head).card + m ≤ 3 * m by omega)
    dsimp [N] at *
    nlinarith
  exact smallDenominator hN hκ A (fun k j => hC k j.1 j.2) v hv'

end NetworkProjection

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_60917.main :=
  ⟨OMA.NetworkProjection.upper, OMA.NetworkProjection.lower⟩

