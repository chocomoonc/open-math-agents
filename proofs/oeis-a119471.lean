import OMAStatements.S_oeis_a119471

open Filter Polynomial Set
open scoped Topology

namespace OMA.A119471

open S_oeis_a119471

private theorem orbit_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ orbit t m := by
  induction m with
  | zero => simpa [orbit] using ht
  | succ m hm => simpa only [orbit] using add_nonneg hm (pow_nonneg hm (m + 2))

private theorem orbit_mono {t : ℝ} (ht : 0 ≤ t) : Monotone (orbit t) :=
  monotone_nat_of_le_succ fun m => by
    rw [orbit]
    exact le_add_of_nonneg_right (pow_nonneg (orbit_nonneg ht m) (m + 2))

private theorem orbit_continuous (m : ℕ) : Continuous (fun t => orbit t m) := by
  induction m with
  | zero => exact continuous_id
  | succ m hm => exact hm.add (hm.pow (m + 2))

private theorem orbit_zero (m : ℕ) : orbit 0 m = 0 := by
  induction m with
  | zero => rfl
  | succ m hm => simp [orbit, hm]

private theorem orbit_le_one_of_bounded {t C : ℝ} (ht : 0 ≤ t)
    (hbound : ∀ m, orbit t m ≤ C) (m : ℕ) : orbit t m ≤ 1 := by
  by_contra! hm
  have hgrowth (k : ℕ) : orbit t m + k ≤ orbit t (m + k) := by
    induction k with
    | zero => simp
    | succ k hk =>
        have h1 : 1 ≤ orbit t (m + k) :=
          hm.le.trans (orbit_mono ht (Nat.le_add_right m k))
        have hp : 1 ≤ orbit t (m + k) ^ (m + k + 2) := one_le_pow₀ h1
        have hrec : orbit t (m + k.succ) =
            orbit t (m + k) + orbit t (m + k) ^ (m + k + 2) := by
          rw [Nat.add_succ]
          rfl
        rw [hrec, Nat.cast_succ]
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt C
  linarith [hgrowth k, hbound (m + k), orbit_nonneg ht m]

private def stableStarts : Set ℝ := {t | 0 ≤ t ∧ ∀ m, orbit t m ≤ 1}

private theorem stableStarts_nonempty : stableStarts.Nonempty :=
  ⟨0, le_rfl, fun m => by rw [orbit_zero]; norm_num⟩

private theorem stableStarts_bdd : BddAbove stableStarts :=
  ⟨1, fun _ h => h.2 0⟩

private theorem stableStarts_closed : IsClosed stableStarts := by
  have hset : stableStarts = Ici 0 ∩ ⋂ m : ℕ, {t : ℝ | orbit t m ≤ 1} := by
    ext t
    simp [stableStarts]
  rw [hset]
  exact isClosed_Ici.inter (isClosed_iInter fun m =>
    isClosed_le (orbit_continuous m) continuous_const)

private theorem orbit_near_subunit_start {t L : ℝ} (ht : 0 ≤ t) (hL : L < 1)
    (hbound : ∀ m, orbit t m ≤ L) :
    ∃ t' > t, t' ∈ stableStarts := by
  obtain ⟨z, hLz, hz1⟩ := exists_between hL
  have hz : 0 < z := lt_of_le_of_lt ((orbit_nonneg ht 0).trans (hbound 0)) hLz
  have hden : 0 < 1 - z := sub_pos.mpr hz1
  have hpow : Tendsto (fun m : ℕ => z ^ m / (1 - z)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hz.le hz1).div_const (1 - z)
  obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds (sub_pos.mpr hLz))).exists
  have htN : orbit t N < z - z ^ N / (1 - z) := by
    have hN' : z ^ N / (1 - z) < z - L := hN
    linarith [hbound N]
  have hevent : {x : ℝ | orbit x N < z - z ^ N / (1 - z)} ∈ 𝓝 t :=
    (orbit_continuous N).continuousAt (gt_mem_nhds htN)
  obtain ⟨l, u, ⟨htl, htu⟩, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hevent
  obtain ⟨t', htt', ht'u⟩ := exists_between htu
  have ht' : 0 ≤ t' := ht.trans htt'.le
  have hstart : orbit t' N + z ^ N / (1 - z) ≤ z := by
    have h := hi (show t' ∈ Ioo l u from ⟨htl.trans htt', ht'u⟩)
    change orbit t' N < z - z ^ N / (1 - z) at h
    linarith
  have htail (k : ℕ) : orbit t' (N + k) + z ^ (N + k) / (1 - z) ≤ z := by
    induction k with
    | zero => simpa using hstart
    | succ k hk =>
        have hbase : orbit t' (N + k) ≤ z :=
          le_trans (le_add_of_nonneg_right (by positivity)) hk
        have hstep : orbit t' (N + k) ^ (N + k + 2) ≤ z ^ (N + k) := by
          calc
            _ ≤ z ^ (N + k + 2) := pow_le_pow_left₀ (orbit_nonneg ht' _) hbase _
            _ ≤ _ := by
              rw [pow_add]
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (pow_le_one₀ hz.le hz1.le : z ^ 2 ≤ 1)
                  (pow_nonneg hz.le (N + k))
        have hbudget :
            z ^ (N + k + 1) / (1 - z) + z ^ (N + k) = z ^ (N + k) / (1 - z) := by
          rw [pow_succ]
          field_simp
          ring
        rw [Nat.add_succ, orbit, Nat.succ_eq_add_one]
        linarith
  refine ⟨t', htt', ht', fun m => ?_⟩
  rcases le_total m N with hm | hm
  · have hle : orbit t' N ≤ z := le_trans (le_add_of_nonneg_right (by positivity)) hstart
    exact ((orbit_mono ht' hm).trans hle).trans hz1.le
  · have h := htail (m - N)
    rw [Nat.add_sub_of_le hm] at h
    exact (le_trans (le_add_of_nonneg_right (by positivity)) h).trans hz1.le

private theorem orbit_boundary (t : ℝ) (ht : IsGreatest stableStarts t) :
    Tendsto (orbit t) atTop (𝓝 1) := by
  have hb : BddAbove (range (orbit t)) := ⟨1, fun _ ⟨m, hm⟩ => hm ▸ ht.1.2 m⟩
  have hlim := tendsto_atTop_ciSup (orbit_mono ht.1.1) hb
  have hle : (⨆ m, orbit t m) ≤ 1 := ciSup_le ht.1.2
  have heq : (⨆ m, orbit t m) = 1 := by
    refine le_antisymm hle (le_of_not_gt ?_)
    intro hlt
    obtain ⟨t', htt', ht'⟩ :=
      orbit_near_subunit_start ht.1.1 hlt (fun m => le_ciSup hb m)
    exact (not_lt_of_ge (ht.2 ht')) htt'
  simpa only [heq] using hlim

private theorem divisible_X (m : ℕ) : (X : ℕ[X]) ∣ G m := by
  induction m with
  | zero => exact dvd_rfl
  | succ m hm =>
      rw [G]
      exact dvd_add hm (dvd_pow hm (by omega))

private theorem coeff_step_stable {m k : ℕ} (hk : k < m + 2) :
    (G (m + 1)).coeff k = (G m).coeff k := by
  have hdvd : (X : ℕ[X]) ^ (m + 2) ∣ (G m) ^ (m + 2) :=
    pow_dvd_pow_of_dvd (divisible_X m) (m + 2)
  have hzero := Polynomial.X_pow_dvd_iff.mp hdvd k hk
  rw [G, coeff_add, hzero, add_zero]

private theorem coeff_stable {m k : ℕ} (h : k ≤ m) : (G m).coeff k = a k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m h hm => exact (coeff_step_stable (by omega)).trans hm

private theorem coeff_bound (m k : ℕ) : (G m).coeff k ≤ a k := by
  by_cases h : k ≤ m
  · exact (coeff_stable h).le
  · have hmono : Monotone (fun t => (G t).coeff k) := monotone_nat_of_le_succ fun t => by
      rw [G, coeff_add]
      exact Nat.le_add_right _ _
    exact hmono (Nat.le_of_lt (lt_of_not_ge h))

private theorem orbit_eval (t : ℝ) (m : ℕ) : orbit t m = (G m).eval₂ (Nat.castRingHom ℝ) t := by
  induction m with
  | zero => simp [orbit, G]
  | succ m hm => simp only [orbit, G, eval₂_add, eval₂_pow, hm]

private noncomputable def term (t : ℝ) (k : ℕ) : ℝ := (a k : ℝ) * t ^ k

private theorem term_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ term t k := by
  unfold term
  positivity

private theorem prefix_le_orbit {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    (∑ k ∈ Finset.range m, term t k) ≤ orbit t m := by
  let d := max m ((G m).natDegree + 1)
  have hd : (G m).natDegree < d := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [orbit_eval, eval₂_eq_sum_range' (Nat.castRingHom ℝ) hd]
  calc
    (∑ k ∈ Finset.range m, term t k) =
        ∑ k ∈ Finset.range m, ((G m).coeff k : ℝ) * t ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff_stable (Nat.le_of_lt (Finset.mem_range.mp hk)), term]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left _ _)) (fun k _ _ => by positivity)

private theorem orbit_le_tsum {t : ℝ} (ht : 0 ≤ t) (hs : Summable (term t)) (m : ℕ) :
    orbit t m ≤ ∑' k, term t k := by
  rw [orbit_eval, eval₂_eq_sum, sum_def]
  calc
    _ ≤ ∑ k ∈ (G m).support, term t k := Finset.sum_le_sum fun k _ => by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
      change ((G m).coeff k : ℝ) ≤ (a k : ℝ)
      exact_mod_cast coeff_bound m k
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => term_nonneg ht k)

private theorem term_le_orbit {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    term t k ≤ orbit t (k + 1) :=
  (Finset.single_le_sum (f := term t) (fun j _ => term_nonneg ht j)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (prefix_le_orbit ht (k + 1))

private theorem summable_at_smaller {t x : ℝ} (ht : 0 ≤ t) (htx : t < x)
    (hx : BddAbove (range (term x))) : Summable (term t) := by
  obtain ⟨C, hC⟩ := hx
  have hx0 : 0 < x := ht.trans_lt htx
  let q := t / x
  have hq0 : 0 ≤ q := div_nonneg ht hx0.le
  have hq1 : q < 1 := (div_lt_iff₀ hx0).mpr (by simpa using htx)
  have hgeo : Summable (fun k : ℕ => C * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left C
  refine hgeo.of_nonneg_of_le (term_nonneg ht) (fun k => ?_)
  have hmul : x * q = t := by rw [mul_comm]; exact div_mul_cancel₀ _ hx0.ne'
  calc
    term t k = term x k * q ^ k := by
      simp only [term, mul_assoc, ← mul_pow, hmul]
    _ ≤ C * q ^ k := mul_le_mul_of_nonneg_right (hC (mem_range_self k)) (pow_nonneg hq0 k)

private theorem greatest_at_radius : IsGreatest stableStarts radius := by
  let B : Set ℝ := {t | 0 ≤ t ∧ BddAbove (range (term t))}
  let b := sSup stableStarts
  have hb : IsGreatest stableStarts b :=
    stableStarts_closed.isGreatest_csSup stableStarts_nonempty stableStarts_bdd
  have hsub : stableStarts ⊆ B := fun t ht =>
    ⟨ht.1, 1, fun _ ⟨k, hk⟩ => hk ▸ (term_le_orbit ht.1 k).trans (ht.2 (k + 1))⟩
  have hupper : b ∈ upperBounds B := by
    intro x hx
    by_contra! hxb
    obtain ⟨t, hbt, htx⟩ := exists_between hxb
    have ht : 0 ≤ t := hb.1.1.trans hbt.le
    have hs := summable_at_smaller ht htx hx.2
    have hst : t ∈ stableStarts := ⟨ht, orbit_le_one_of_bounded ht (orbit_le_tsum ht hs)⟩
    exact (not_lt_of_ge (hb.2 hst)) hbt
  have heq : radius = b := by
    change sSup B = b
    exact le_antisymm (csSup_le ⟨b, hsub hb.1⟩ hupper) (le_csSup ⟨b, hupper⟩ (hsub hb.1))
  simpa only [heq] using hb

private theorem solution : HasSum (fun k : ℕ => (a k : ℝ) * radius ^ k) 1 ∧
    Tendsto (orbit radius) atTop (𝓝 1) := by
  have hb := greatest_at_radius
  have horbit := orbit_boundary radius hb
  have hprefix (m : ℕ) : (∑ k ∈ Finset.range m, term radius k) ≤ 1 :=
    (prefix_le_orbit hb.1.1 m).trans (hb.1.2 m)
  have hs := summable_of_sum_range_le (term_nonneg hb.1.1) hprefix
  have hle : (∑' k, term radius k) ≤ 1 :=
    Real.tsum_le_of_sum_range_le (term_nonneg hb.1.1) hprefix
  have hge : 1 ≤ ∑' k, term radius k :=
    le_of_tendsto' horbit (orbit_le_tsum hb.1.1 hs)
  have heq := le_antisymm hle hge
  exact ⟨heq ▸ hs.hasSum, horbit⟩

end OMA.A119471

theorem OMA.solution : type_of% @OMA.S_oeis_a119471.main :=
  OMA.A119471.solution
