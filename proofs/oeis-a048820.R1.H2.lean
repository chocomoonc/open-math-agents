import OMAReductions.R_oeis_a048820_R1

/-!
# Proof of Step H2 of `oeis-a048820.R1`

Shows that for any `f` satisfying `IsMinkowskiQuestionMark f`, every fixed point
`x ∈ (0, 1/2)` lies in `(5/12, 3/7)`:
1. Compactness of `[0, 1]` and the Stern-Brocot functional equations imply
   `0 ≤ f t ≤ 1` for all `t ∈ [0, 1]`.
2. Iterating `L(t) = t / (1 + t)` gives `f(t / (1 + n * t)) = f t / 2^n`, ruling
   out fixed points in `(0, 1/3]`.
3. Two rational Stern-Brocot branches (`(1 + w)/(3 + 2w)` and
   `(2 + 3w)/(5 + 7w)`) rule out fixed points in `[1/3, 5/12]`.
4. Reflecting `u = x / (1 - x)` on `[3/7, 1/2)` reduces `f x = x` to
   `f v = 1 - 2x` with `v = (1 - 2x)/(1 - x) ∈ (0, 1/4]`, which forces
   `x ≥ 7/16`, then `x ≥ 29/64 > 4/9` (`v < 1/5`), contradicting `2^n ≥ 2(n+2)`
   for `n = ⌊1/v⌋₊ - 1 ≥ 4`.
-/

namespace OMA.ProofOeisA048820R1H2

open Set OMA.S_oeis_a048820

private lemma reflect_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩

private lemma left_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / (1 + t) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity [ht.1], (div_le_one (by linarith [ht.1])).mpr (by linarith)⟩

private lemma left_div (a b : ℝ) (hb : b ≠ 0) :
    (a / b) / (1 + a / b) = a / (b + a) := by
  rw [show 1 + a / b = (b + a) / b by rw [add_div, div_self hb],
    div_div_div_cancel_right₀ hb]

private lemma right_div (a b : ℝ) (hb : b ≠ 0) :
    1 / (2 - a / b) = b / (2 * b - a) := by
  rw [show 2 - a / b = (2 * b - a) / b by rw [sub_div, mul_div_cancel_right₀ _ hb],
    one_div_div]

private lemma right_branch {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 / (2 - t) ∈ Icc (0 : ℝ) 1 ∧ f (1 / (2 - t)) = (1 + f t) / 2 := by
  have hr : 1 - (1 - t) / (1 + (1 - t)) = 1 / (2 - t) := by
    have hden : 2 - t ≠ 0 := by linarith [ht.2]
    rw [show 1 + (1 - t) = 2 - t by ring]
    apply (eq_div_iff hden).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hden]
    ring
  have ht' := reflect_mem ht
  have hm := left_mem ht'
  rw [← hr]
  refine ⟨reflect_mem hm, ?_⟩
  rw [hf.2.2.2.1 _ hm, hf.2.2.2.2 _ ht', hf.2.2.2.1 _ ht]
  ring

private lemma lin_inv (a b c d x : ℝ)
    (hden : a * d - b * c ≠ 0) :
    let w := (d * x - b) / (a - c * x)
    a - c * x ≠ 0 →
      (b + a * w) / (d + c * w) = x := by
  intro w hax
  have hw_mul : w * (a - c * x) = d * x - b := div_mul_cancel₀ _ hax
  have hdw : d + c * w ≠ 0 := by
    intro h0
    have h1 : (d + c * w) * (a - c * x) = 0 := by rw [h0, zero_mul]
    have h2 : (d + c * w) * (a - c * x) = a * d - b * c := by
      calc (d + c * w) * (a - c * x)
          = d * (a - c * x) + c * (w * (a - c * x)) := by ring
        _ = d * (a - c * x) + c * (d * x - b) := by rw [hw_mul]
        _ = a * d - b * c := by ring
    exact hden (h2 ▸ h1)
  apply (div_eq_iff hdw).mpr
  have h3 : x * (d + c * w) * (a - c * x) = (b + a * w) * (a - c * x) := by
    calc x * (d + c * w) * (a - c * x)
        = x * d * (a - c * x) + x * c * (w * (a - c * x)) := by ring
      _ = x * d * (a - c * x) + x * c * (d * x - b) := by rw [hw_mul]
      _ = b * (a - c * x) + a * (d * x - b) := by ring
      _ = b * (a - c * x) + a * (w * (a - c * x)) := by rw [hw_mul]
      _ = (b + a * w) * (a - c * x) := by ring
  exact mul_right_cancel₀ hax h3.symm

private lemma iter_inv (k v : ℝ) (hd : 1 - k * v ≠ 0) :
    let t := v / (1 - k * v)
    t / (1 + k * t) = v := by
  intro t
  have ht_mul : t * (1 - k * v) = v := div_mul_cancel₀ _ hd
  have h1kt : (1 + k * t) * (1 - k * v) = 1 := by
    calc (1 + k * t) * (1 - k * v)
        = (1 - k * v) + k * (t * (1 - k * v)) := by ring
      _ = (1 - k * v) + k * v := by rw [ht_mul]
      _ = 1 := by ring
  have hden : 1 + k * t ≠ 0 := fun h0 => by rw [h0, zero_mul] at h1kt; norm_num at h1kt
  apply (div_eq_iff hden).mpr
  have h2 : v * (1 + k * t) * (1 - k * v) = t * (1 - k * v) := by
    rw [mul_assoc, h1kt, mul_one, ht_mul]
  exact mul_right_cancel₀ hd h2.symm

private lemma unit_bounds {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) :
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨hcont, _, h1, hsym, hleft⟩ := hf
  obtain ⟨xM, hxM, hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), by norm_num⟩ hcont
  have h1leM : 1 ≤ f xM := h1 ▸ hMax ⟨by norm_num, by norm_num⟩
  have hMle1 : f xM ≤ 1 := by
    by_cases hhalf : xM ≤ 1 / 2
    · let t := xM / (1 - xM)
      have hd : 0 < 1 - xM := by linarith [hxM.2]
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hxM.1 hd.le, (div_le_one hd).mpr (by linarith)⟩
      have heq : t / (1 + t) = xM := by simpa [t] using iter_inv 1 xM (by linarith)
      have hft : f t ≤ f xM := hMax ht
      have hrel : f xM = f t / 2 := by rw [← heq]; exact hleft t ht
      linarith
    · let y := 1 - xM
      have hy : y ∈ Icc (0 : ℝ) 1 := reflect_mem hxM
      have hyhalf : y ≤ 1 / 2 := by dsimp [y]; linarith
      let t := y / (1 - y)
      have hd : 0 < 1 - y := by linarith
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hy.1 hd.le, (div_le_one hd).mpr (by linarith)⟩
      have heq : t / (1 + t) = y := by simpa [t] using iter_inv 1 y (by linarith)
      have hfy : f y = 1 - f xM := hsym xM hxM
      have hft : 1 - f xM ≤ f t := by
        have h : f (1 - t) ≤ f xM := hMax (reflect_mem ht)
        have hs := hsym t ht
        linarith
      have hrel : f y = f t / 2 := by rw [← heq]; exact hleft t ht
      linarith
  intro x hx
  have hhi : f x ≤ 1 := (hMax hx).trans hMle1
  have hlo : 0 ≤ f x := by
    have h : f (1 - x) ≤ f xM := hMax (reflect_mem hx)
    linarith [h.trans hMle1, hsym x hx]
  exact ⟨hlo, hhi⟩

private lemma iter_left {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t / (1 + n * t) ∈ Icc (0 : ℝ) 1 ∧ f (t / (1 + n * t)) = f t / (2 : ℝ) ^ n := by
  induction n generalizing t with
  | zero => simp [ht]
  | succ n ih =>
    have hu := left_mem ht
    obtain ⟨hmem, hval⟩ := ih hu
    have h1t : 1 + t ≠ 0 := by linarith [ht.1]
    have hform : (t / (1 + t)) / (1 + (n : ℝ) * (t / (1 + t))) =
        t / (1 + (↑(n + 1) : ℝ) * t) := by
      have hden1 : 1 + (n : ℝ) * (t / (1 + t)) = (1 + ((n : ℝ) + 1) * t) / (1 + t) := by
        rw [show 1 + (n : ℝ) * (t / (1 + t)) = (1 + t + (n : ℝ) * t) / (1 + t) by
          rw [add_div, div_self h1t, mul_div_assoc]]
        congr 1
        ring
      rw [hden1, div_div_div_cancel_right₀ h1t]
      push_cast
      rfl
    rw [hform] at hmem hval
    refine ⟨hmem, ?_⟩
    rw [hval, hf.2.2.2.2 t ht, pow_succ]
    ring

private lemma half_bound_of_le_half {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) : f w ≤ 1 / 2 := by
  let s := w / (1 - w)
  have hd : 0 < 1 - w := by linarith
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hw0 hd.le, (div_le_one hd).mpr (by linarith)⟩
  have heq : s / (1 + s) = w := by simpa [s] using iter_inv 1 w (by linarith)
  have hfs := (unit_bounds hf s hs).2
  have hfw : f w = f s / 2 := by rw [← heq]; exact hf.2.2.2.2 s hs
  linarith

private lemma pow_two_gt_add_two (n : ℕ) (hn : 3 ≤ n) : n + 2 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

private lemma pow_two_ge_two_mul_add_two (n : ℕ) (hn : 4 ≤ n) : 2 * (n + 2) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

private lemma small_left_bound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {v : ℝ} (hv0 : 0 < v) (hv4 : v ≤ 1 / 4) :
    ∃ n : ℕ, 3 ≤ n ∧ (v < 1 / 5 → 4 ≤ n) ∧
      1 / ((n : ℝ) + 2) < v ∧ f v ≤ 1 / (2 : ℝ) ^ n := by
  let m := ⌊1 / v⌋₊
  have h4v : (4 : ℝ) ≤ 1 / v := (le_div_iff₀ hv0).mpr (by linarith)
  have hm4 : 4 ≤ m := Nat.le_floor h4v
  let n := m - 1
  have hn3 : 3 ≤ n := by dsimp [n]; omega
  have hmn : m = n + 1 := by dsimp [n]; omega
  have h5n : v < 1 / 5 → 4 ≤ n := by
    intro hv5
    have h5v : (5 : ℝ) ≤ 1 / v := (le_div_iff₀ hv0).mpr (by linarith)
    have hm5 : 5 ≤ m := Nat.le_floor h5v
    dsimp [n]
    omega
  have hfl_le : ((n : ℝ) + 1) ≤ 1 / v := by
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / v)
    change (m : ℝ) ≤ 1 / v at h
    rw [hmn] at h
    push_cast at h
    exact h
  have hfl_lt : 1 / v < (n : ℝ) + 2 := by
    have h := Nat.lt_floor_add_one (1 / v)
    change 1 / v < (m : ℝ) + 1 at h
    rw [hmn] at h
    push_cast at h
    linarith
  have hnv1 : ((n : ℝ) + 1) * v ≤ 1 := (le_div_iff₀ hv0).mp hfl_le
  have hv_gt : 1 / ((n : ℝ) + 2) < v := by
    have hn2pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ hn2pos]
    have := (div_lt_iff₀ hv0).mp hfl_lt
    linarith
  let t := v / (1 - (n : ℝ) * v)
  have hd : 0 < 1 - (n : ℝ) * v := by linarith
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hv0.le hd.le, (div_le_one hd).mpr (by linarith)⟩
  have heq : t / (1 + (n : ℝ) * t) = v := iter_inv (n : ℝ) v hd.ne'
  obtain ⟨_, hiter⟩ := iter_left hf n ht
  rw [heq] at hiter
  have hft1 := (unit_bounds hf t ht).2
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfv : f v ≤ 1 / (2 : ℝ) ^ n := by
    rw [hiter]
    exact div_le_div_of_nonneg_right hft1 hpow.le
  exact ⟨n, hn3, h5n, hv_gt, hfv⟩

private lemma branch_1_3_to_2_5 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    f ((1 + w) / (3 + 2 * w)) = (2 + f w) / 8 := by
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have h2w : 0 < 2 + w := by linarith [hw.1]
  have hu1 := left_mem hw
  have hfu1 := hf.2.2.2.2 w hw
  obtain ⟨hu2, hfu2⟩ := right_branch hf hu1
  have e1 : 1 / (2 - w / (1 + w)) = (1 + w) / (2 + w) := by
    rw [right_div _ _ h1w.ne', show 2 * (1 + w) - w = 2 + w by ring]
  rw [e1] at hu2 hfu2
  have hfu3 := hf.2.2.2.2 _ hu2
  have e2 : ((1 + w) / (2 + w)) / (1 + (1 + w) / (2 + w)) =
      (1 + w) / (3 + 2 * w) := by
    rw [left_div _ _ h2w.ne', show (2 + w) + (1 + w) = 3 + 2 * w by ring]
  rw [e2] at hfu3
  rw [hfu3, hfu2, hfu1]
  ring

private lemma branch_2_5_to_5_12 {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f)
    {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    f ((2 + 3 * w) / (5 + 7 * w)) = (12 + f w) / 32 := by
  have h1w : 0 < 1 + w := by linarith [hw.1]
  have h12w : 0 < 1 + 2 * w := by linarith [hw.1]
  have h23w : 0 < 2 + 3 * w := by linarith [hw.1]
  have h34w : 0 < 3 + 4 * w := by linarith [hw.1]
  have hu0 := left_mem hw
  have hfu0 := hf.2.2.2.2 w hw
  have hu1 := left_mem hu0
  have hfu1 := hf.2.2.2.2 _ hu0
  have e0 : (w / (1 + w)) / (1 + w / (1 + w)) = w / (1 + 2 * w) := by
    rw [left_div _ _ h1w.ne', show (1 + w) + w = 1 + 2 * w by ring]
  rw [e0] at hu1 hfu1
  obtain ⟨hu2, hfu2⟩ := right_branch hf hu1
  have e1 : 1 / (2 - w / (1 + 2 * w)) = (1 + 2 * w) / (2 + 3 * w) := by
    rw [right_div _ _ h12w.ne', show 2 * (1 + 2 * w) - w = 2 + 3 * w by ring]
  rw [e1] at hu2 hfu2
  obtain ⟨hu3, hfu3⟩ := right_branch hf hu2
  have e2 : 1 / (2 - (1 + 2 * w) / (2 + 3 * w)) = (2 + 3 * w) / (3 + 4 * w) := by
    rw [right_div _ _ h23w.ne', show 2 * (2 + 3 * w) - (1 + 2 * w) = 3 + 4 * w by ring]
  rw [e2] at hu3 hfu3
  have hfu4 := hf.2.2.2.2 _ hu3
  have e3 : ((2 + 3 * w) / (3 + 4 * w)) / (1 + (2 + 3 * w) / (3 + 4 * w)) =
      (2 + 3 * w) / (5 + 7 * w) := by
    rw [left_div _ _ h34w.ne', show (3 + 4 * w) + (2 + 3 * w) = 5 + 7 * w by ring]
  rw [e3] at hfu4
  rw [hfu4, hfu3, hfu2, hfu1, hfu0]
  ring

theorem prove_h2 : OMA.R_oeis_a048820_R1.H2 := by
  intro f hf x hx hfx
  obtain ⟨hx0, hx2⟩ := hx
  constructor
  · by_contra hle
    have hx512 : x ≤ 5 / 12 := not_lt.mp hle
    by_cases hc1 : x ≤ 1 / 4
    · obtain ⟨n, hn3, _, hv_gt, hfv⟩ := small_left_bound hf hx0 hc1
      have hlt : 1 / ((n : ℝ) + 2) < 1 / (2 : ℝ) ^ n := by linarith [hfx]
      have hn2pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hppos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hpow_lt : (2 : ℝ) ^ n < (n : ℝ) + 2 := by
        have := (div_lt_div_iff₀ hn2pos hppos).mp hlt
        linarith
      have hpow_gt : (n : ℝ) + 2 < (2 : ℝ) ^ n := by
        exact_mod_cast pow_two_gt_add_two n hn3
      linarith
    · by_cases hc2 : x ≤ 1 / 3
      · let t := x / (1 - 2 * x)
        have hd : 0 < 1 - 2 * x := by linarith
        have ht : t ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hx0.le hd.le, (div_le_one hd).mpr (by linarith)⟩
        obtain ⟨_, hiter⟩ := iter_left hf 2 ht
        have heq : t / (1 + (2 : ℕ) * t) = x := by
          simpa [t] using iter_inv 2 x hd.ne'
        rw [heq] at hiter
        have hft1 := (unit_bounds hf t ht).2
        norm_num at hiter
        linarith
      · by_cases hc3 : x ≤ 2 / 5
        · let w := (3 * x - 1) / (1 - 2 * x)
          have hd : 0 < 1 - 2 * x := by linarith
          have hw : w ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
          have heq : (1 + w) / (3 + 2 * w) = x := by
            have := lin_inv 1 1 2 3 x (by norm_num) hd.ne'
            simpa [w] using this
          have hval := branch_1_3_to_2_5 hf hw
          rw [heq] at hval
          by_cases hw2 : w ≤ 1 / 2
          · have hfw := half_bound_of_le_half hf hw.1 hw2
            linarith
          · have hx38 : 3 / 8 < x := by
              have : 1 / 2 < (3 * x - 1) / (1 - 2 * x) := not_le.mp hw2
              have := (lt_div_iff₀ hd).mp this
              linarith
            have hfw := (unit_bounds hf w hw).2
            linarith
        · let w := (5 * x - 2) / (3 - 7 * x)
          have hd : 0 < 3 - 7 * x := by linarith
          have hw : w ∈ Icc (0 : ℝ) 1 :=
            ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
          have heq : (2 + 3 * w) / (5 + 7 * w) = x := by
            have := lin_inv 3 2 7 5 x (by norm_num) hd.ne'
            simpa [w] using this
          have hval := branch_2_5_to_5_12 hf hw
          rw [heq] at hval
          by_cases hw2 : w ≤ 1 / 2
          · have hfw := half_bound_of_le_half hf hw.1 hw2
            linarith
          · have hx717 : 7 / 17 < x := by
              have : 1 / 2 < (5 * x - 2) / (3 - 7 * x) := not_le.mp hw2
              have := (lt_div_iff₀ hd).mp this
              linarith
            have hfw := (unit_bounds hf w hw).2
            linarith
  · by_contra hge
    have hx37 : 3 / 7 ≤ x := not_lt.mp hge
    have hd1 : 0 < 1 - x := by linarith
    let u := x / (1 - x)
    have hu : u ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx0.le hd1.le, (div_le_one hd1).mpr (by linarith)⟩
    have hxu : u / (1 + u) = x := by simpa [u] using iter_inv 1 x (by linarith)
    have hfx_u : f x = f u / 2 := by rw [← hxu]; exact hf.2.2.2.2 u hu
    let v := (1 - 2 * x) / (1 - x)
    have hv0 : 0 < v := div_pos (by linarith) hd1
    have hv4 : v ≤ 1 / 4 := (div_le_iff₀ hd1).mpr (by linarith)
    have hvIcc : v ∈ Icc (0 : ℝ) 1 := ⟨hv0.le, by linarith⟩
    have huv : 1 - v = u := by
      dsimp [u, v]
      apply (eq_div_iff hd1.ne').mpr
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hd1.ne']
      ring
    have hfu_v : f u = 1 - f v := by
      rw [← huv, hf.2.2.2.1 v hvIcc]
    have hfv_eq : f v = 1 - 2 * x := by linarith
    have hx716 : 7 / 16 ≤ x := by
      let t3 := v / (1 - 3 * v)
      have hd3 : 0 < 1 - 3 * v := by linarith
      have ht3 : t3 ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hv0.le hd3.le, (div_le_one hd3).mpr (by linarith)⟩
      obtain ⟨_, hit3⟩ := iter_left hf 3 ht3
      have heq3 : t3 / (1 + (3 : ℕ) * t3) = v := by
        simpa [t3] using iter_inv 3 v hd3.ne'
      rw [heq3] at hit3
      have hft3 := (unit_bounds hf t3 ht3).2
      norm_num at hit3
      linarith
    have hv29 : v ≤ 2 / 9 := (div_le_iff₀ hd1).mpr (by linarith)
    have hx49 : 4 / 9 < x := by
      let t3 := v / (1 - 3 * v)
      have hd3 : 0 < 1 - 3 * v := by linarith
      have ht3_le : t3 ≤ 2 / 3 := (div_le_iff₀ hd3).mpr (by linarith)
      have ht3 : t3 ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hv0.le hd3.le, by linarith⟩
      have hft3_le : f t3 ≤ 3 / 4 := by
        by_cases ht3_half : t3 ≤ 1 / 2
        · linarith [half_bound_of_le_half hf ht3.1 ht3_half]
        · have ht3_pos : 1 / 2 < t3 := not_le.mp ht3_half
          let s := (2 * t3 - 1) / t3
          have ht30 : 0 < t3 := by linarith
          have hs_le : s ≤ 1 / 2 := (div_le_iff₀ ht30).mpr (by linarith)
          have hs0 : 0 ≤ s := div_nonneg (by linarith) ht30.le
          have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, by linarith⟩
          obtain ⟨_, hrs⟩ := right_branch hf hsIcc
          have heqs : 1 / (2 - s) = t3 := by
            dsimp [s]
            rw [right_div _ _ ht30.ne', show 2 * t3 - (2 * t3 - 1) = 1 by ring, div_one]
          rw [heqs] at hrs
          linarith [half_bound_of_le_half hf hs0 hs_le]
      obtain ⟨_, hit3⟩ := iter_left hf 3 ht3
      have heq3 : t3 / (1 + (3 : ℕ) * t3) = v := by
        simpa [t3] using iter_inv 3 v hd3.ne'
      rw [heq3] at hit3
      norm_num at hit3
      linarith
    have hv5 : v < 1 / 5 := (div_lt_iff₀ hd1).mpr (by linarith)
    obtain ⟨n, _, h5n, hv_gt, hfv_le⟩ := small_left_bound hf hv0 hv4
    have hn4 : 4 ≤ n := h5n hv5
    have hfv_gt_half : v / 2 < f v := by
      have hv_def : v * (1 - x) = 1 - 2 * x := div_mul_cancel₀ _ hd1.ne'
      have : v * (1 / 2) < v * (1 - x) := mul_lt_mul_of_pos_left (by linarith) hv0
      linarith
    have h1_lt : 1 / (2 * ((n : ℝ) + 2)) < 1 / (2 : ℝ) ^ n := by
      have hhalf_gt : 1 / (2 * ((n : ℝ) + 2)) < v / 2 := by
        rw [mul_comm (2 : ℝ) ((n : ℝ) + 2), ← div_div]
        linarith
      linarith
    have h2n2pos : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
    have hppos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hpow_lt : (2 : ℝ) ^ n < 2 * ((n : ℝ) + 2) := by
      have := (div_lt_div_iff₀ h2n2pos hppos).mp h1_lt
      linarith
    have hpow_ge : 2 * ((n : ℝ) + 2) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast pow_two_ge_two_mul_add_two n hn4
    linarith

end OMA.ProofOeisA048820R1H2

theorem OMA.solution : OMA.R_oeis_a048820_R1.H2 :=
  OMA.ProofOeisA048820R1H2.prove_h2
