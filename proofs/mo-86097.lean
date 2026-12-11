import OMAStatements.S_mo_86097
import Mathlib

namespace OMA.S_mo_86097

private noncomputable def cesaroLim (a : cesaroSpace) : ℝ :=
  Classical.choose a.2

private lemma tendsto_cesaroLim (a : cesaroSpace) :
    Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop (nhds (cesaroLim a)) :=
  Classical.choose_spec a.2

private noncomputable def cesaroLimMap : cesaroSpace →ₗ[ℚ] ℝ where
  toFun := cesaroLim
  map_add' a b := by
    have hadd : (fun n => (cesaroMean (a + b).1 n : ℝ)) =
        fun n => (cesaroMean a.1 n : ℝ) + (cesaroMean b.1 n : ℝ) := by
      ext n
      simp [cesaroMean, Finset.sum_add_distrib, add_div]
    have h1 := tendsto_cesaroLim (a + b)
    have h2 : Filter.Tendsto (fun n => (cesaroMean (a + b).1 n : ℝ)) Filter.atTop
        (nhds (cesaroLim a + cesaroLim b)) := by
      rw [hadd]
      exact (tendsto_cesaroLim a).add (tendsto_cesaroLim b)
    exact tendsto_nhds_unique h1 h2
  map_smul' c a := by
    have hsmul : (fun n => (cesaroMean (c • a).1 n : ℝ)) =
        fun n => (c : ℝ) * (cesaroMean a.1 n : ℝ) := by
      ext n
      simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
    have h1 := tendsto_cesaroLim (c • a)
    have h2 : Filter.Tendsto (fun n => (cesaroMean (c • a).1 n : ℝ)) Filter.atTop
        (nhds ((c : ℝ) * cesaroLim a)) := by
      rw [hsmul]
      exact (tendsto_cesaroLim a).const_mul (c : ℝ)
    simpa [Rat.smul_def] using tendsto_nhds_unique h1 h2

private def invCesaro (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => b 0
  | n + 1 => ((n + 2 : ℕ) : ℚ) * b (n + 1) - ((n + 1 : ℕ) : ℚ) * b n

private lemma sum_invCesaro (b : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), invCesaro b k = ((n + 1 : ℕ) : ℚ) * b n := by
  induction n with
  | zero =>
    simp [invCesaro]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, invCesaro]
    ring

private lemma cesaroMean_invCesaro (b : ℕ → ℚ) (n : ℕ) :
    cesaroMean (invCesaro b) n = b n := by
  unfold cesaroMean
  rw [sum_invCesaro]
  have hne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma exists_rat_seq_tendsto (x : ℝ) :
    ∃ b : ℕ → ℚ, Filter.Tendsto (fun n => (b n : ℝ)) Filter.atTop (nhds x) := by
  refine ⟨fun n => (⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℚ) / ((n + 1 : ℕ) : ℚ), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfl_le : (⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * x :=
    Int.floor_le _
  have hfl_lt : ((n + 1 : ℕ) : ℝ) * x - 1 < (⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have hcast : (((⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℚ) / ((n + 1 : ℕ) : ℚ) : ℚ) : ℝ) =
      (⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hdiff : (⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) - x =
      ((⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) - ((n + 1 : ℕ) : ℝ) * x) / ((n + 1 : ℕ) : ℝ) := by
    field_simp
  have hbound : |(⌊((n + 1 : ℕ) : ℝ) * x⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) - x| <
      1 / ((n + 1 : ℕ) : ℝ) := by
    rw [hdiff, abs_div, abs_of_pos hn_pos, div_lt_div_iff_of_pos_right hn_pos, abs_lt]
    constructor <;> linarith
  have h1 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hNn : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le hn
    have h2 : 1 / ε < ((n + 1 : ℕ) : ℝ) := lt_trans hN hNn
    rwa [div_lt_iff₀ hε, mul_comm] at h2
  exact lt_trans hbound h1

private lemma cesaroLimMap_surjective : Function.Surjective cesaroLimMap := by
  intro x
  obtain ⟨b, hb⟩ := exists_rat_seq_tendsto x
  have ha : invCesaro b ∈ cesaroSpace := by
    refine ⟨x, ?_⟩
    simpa [cesaroMean_invCesaro] using hb
  refine ⟨⟨invCesaro b, ha⟩, ?_⟩
  have h1 := tendsto_cesaroLim ⟨invCesaro b, ha⟩
  have h2 : Filter.Tendsto (fun n => (cesaroMean (invCesaro b) n : ℝ)) Filter.atTop (nhds x) := by
    simpa [cesaroMean_invCesaro] using hb
  exact tendsto_nhds_unique h1 h2

private lemma ker_cesaroLimMap : LinearMap.ker cesaroLimMap = cesaroZeroSubmodule := by
  ext a
  simp only [LinearMap.mem_ker, cesaroLimMap, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h
    show Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop (nhds 0)
    simpa [h] using tendsto_cesaroLim a
  · intro h
    exact tendsto_nhds_unique (tendsto_cesaroLim a) h

private lemma null_le_cesaroZero : nullSeqSubmodule ≤ cesaroZeroSubmodule := by
  intro a ha
  change Filter.Tendsto (fun n => (a.1 n : ℝ)) Filter.atTop (nhds 0) at ha
  show Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop (nhds 0)
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / 2) (by linarith)
  set S : ℝ := ∑ k ∈ Finset.range N, |(a.1 k : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * S / ε)
  refine ⟨max N M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hcast : (cesaroMean a.1 n : ℝ) =
      (∑ k ∈ Finset.range (n + 1), (a.1 k : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
    simp [cesaroMean]
  rw [hcast, abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
  have hsplit : ∑ k ∈ Finset.range (n + 1), (a.1 k : ℝ) =
      (∑ k ∈ Finset.range N, (a.1 k : ℝ)) +
      (∑ k ∈ Finset.Ico N (n + 1), (a.1 k : ℝ)) := by
    rw [Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hnN)]
  have htail : |∑ k ∈ Finset.Ico N (n + 1), (a.1 k : ℝ)| ≤
      ((n + 1 - N : ℕ) : ℝ) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico N (n + 1), (a.1 k : ℝ)|
        ≤ ∑ k ∈ Finset.Ico N (n + 1), |(a.1 k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico N (n + 1), (ε / 2) := by
          apply Finset.sum_le_sum
          intro k hk
          have hkN : N ≤ k := (Finset.mem_Ico.mp hk).1
          have h := hN k hkN
          rw [Real.dist_eq, sub_zero] at h
          exact le_of_lt h
      _ = ((n + 1 - N : ℕ) : ℝ) * (ε / 2) := by
          simp [Finset.sum_const, Nat.card_Ico]
  have hhead : |∑ k ∈ Finset.range N, (a.1 k : ℝ)| ≤ S :=
    Finset.abs_sum_le_sum_abs _ _
  have hS : S < ((n + 1 : ℕ) : ℝ) * (ε / 2) := by
    have hMn : (M : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le hnM
    have h1 : 2 * S / ε < ((n + 1 : ℕ) : ℝ) := lt_trans hM hMn
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hle_n : ((n + 1 - N : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le (n + 1) N
  calc |∑ k ∈ Finset.range (n + 1), (a.1 k : ℝ)|
      ≤ |∑ k ∈ Finset.range N, (a.1 k : ℝ)| + |∑ k ∈ Finset.Ico N (n + 1), (a.1 k : ℝ)| := by
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ S + ((n + 1 - N : ℕ) : ℝ) * (ε / 2) := add_le_add hhead htail
    _ ≤ S + ((n + 1 : ℕ) : ℝ) * (ε / 2) := by
        gcongr
    _ < ((n + 1 : ℕ) : ℝ) * (ε / 2) + ((n + 1 : ℕ) : ℝ) * (ε / 2) := by
        linarith
    _ = ε * ((n + 1 : ℕ) : ℝ) := by ring

private lemma uncountable_nat_bool : Uncountable (ℕ → Bool) := by
  rw [← not_countable_iff]
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf g
  have hnn : f n n = g n := congrFun hn n
  simp [g] at hnn

private def altSeq (u : ℕ → Bool) (n : ℕ) : ℚ :=
  if n % 2 = 0 then
    if u (Nat.unpair (n / 2)).1 then 1 else 0
  else
    if u (Nat.unpair (n / 2)).1 then -1 else 0

private lemma sum_altSeq_even (u : ℕ → Bool) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), altSeq u k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add]
    have hdiv1 : (2 * m) / 2 = m := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    have hmod1 : (2 * m) % 2 = 0 := by omega
    have hmod2 : (2 * m + 1) % 2 ≠ 0 := by omega
    unfold altSeq
    rw [if_pos hmod1, if_neg hmod2, hdiv1, hdiv2]
    cases u (Nat.unpair m).1 <;> norm_num

private lemma altSeq_tendsto_zero (u : ℕ → Bool) :
    Filter.Tendsto (fun n => (cesaroMean (altSeq u) n : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hcast : (cesaroMean (altSeq u) n : ℝ) =
      ((∑ k ∈ Finset.range (n + 1), altSeq u k : ℚ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    simp [cesaroMean]
  rw [hcast, abs_div, abs_of_pos hn_pos]
  have hsum_le : |((∑ k ∈ Finset.range (n + 1), altSeq u k : ℚ) : ℝ)| ≤ 1 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by ring
      rw [h2m, Finset.sum_range_succ, sum_altSeq_even, zero_add]
      unfold altSeq
      split_ifs <;> norm_num
    · have h2m : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2m, sum_altSeq_even]
      norm_num
  have hdiv_lt : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ hn_pos]
    have hNn : (N : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_of_le hn
    have h1 : 1 / ε < ((n + 1 : ℕ) : ℝ) := lt_trans hN hNn
    rwa [div_lt_iff₀ hε, mul_comm] at h1
  calc |((∑ k ∈ Finset.range (n + 1), altSeq u k : ℚ) : ℝ)| / ((n + 1 : ℕ) : ℝ)
      ≤ 1 / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ < ε := hdiv_lt

private def altMem (u : ℕ → Bool) : cesaroSpace :=
  ⟨altSeq u, 0, altSeq_tendsto_zero u⟩

private lemma altMem_sub_not_cauchy {u v : ℕ → Bool} (huv : u ≠ v) :
    altMem u - altMem v ∉ cauchySubmodule := by
  intro hc
  rcases hc with ⟨L, hL⟩
  rw [Metric.tendsto_atTop] at hL
  obtain ⟨N, hN⟩ := hL (1 / 2) (by norm_num)
  have hne : ∃ i, u i ≠ v i := by
    by_contra h
    push Not at h
    exact huv (funext h)
  rcases hne with ⟨i, hi⟩
  set m : ℕ := Nat.pair i N
  have hmN : N ≤ m := Nat.right_le_pair i N
  have h1 := hN (2 * m) (by omega)
  have h2 := hN (2 * m + 1) (by omega)
  rw [Real.dist_eq] at h1 h2
  have hunp : (Nat.unpair m).1 = i := by simp [m, Nat.unpair_pair]
  have hval0 : ((altMem u - altMem v).1 (2 * m) : ℝ) =
      (if u i then 1 else 0) - (if v i then 1 else 0) := by
    change ((altSeq u (2 * m) - altSeq v (2 * m) : ℚ) : ℝ) = _
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    unfold altSeq
    rw [if_pos hmod, hdiv, hunp]
    cases u i <;> cases v i <;> norm_num
  have hval1 : ((altMem u - altMem v).1 (2 * m + 1) : ℝ) =
      (if u i then -1 else 0) - (if v i then -1 else 0) := by
    change ((altSeq u (2 * m + 1) - altSeq v (2 * m + 1) : ℚ) : ℝ) = _
    have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    unfold altSeq
    rw [if_neg hmod, hdiv, hunp]
    cases u i <;> cases v i <;> norm_num
  have hdiff : |((altMem u - altMem v).1 (2 * m) : ℝ) -
      ((altMem u - altMem v).1 (2 * m + 1) : ℝ)| = 2 := by
    rw [hval0, hval1]
    cases h_ui : u i <;> cases h_vi : v i
    · exact absurd (h_ui.trans h_vi.symm) hi
    · norm_num
    · norm_num
    · exact absurd (h_ui.trans h_vi.symm) hi
  have htri : |((altMem u - altMem v).1 (2 * m) : ℝ) -
      ((altMem u - altMem v).1 (2 * m + 1) : ℝ)| < 1 := by
    calc |((altMem u - altMem v).1 (2 * m) : ℝ) - ((altMem u - altMem v).1 (2 * m + 1) : ℝ)|
        = |(((altMem u - altMem v).1 (2 * m) : ℝ) - L) -
           (((altMem u - altMem v).1 (2 * m + 1) : ℝ) - L)| := by ring_nf
      _ ≤ |((altMem u - altMem v).1 (2 * m) : ℝ) - L| +
          |((altMem u - altMem v).1 (2 * m + 1) : ℝ) - L| := abs_sub _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  linarith

end OMA.S_mo_86097

theorem OMA.solution : type_of% @OMA.S_mo_86097.main := by
  open OMA.S_mo_86097 in
  have : Uncountable (ℕ → Bool) := uncountable_nat_bool
  refine ⟨?_, ?_, ?_⟩
  · let e1 := Submodule.quotEquivOfEq cesaroZeroSubmodule (LinearMap.ker cesaroLimMap)
      ker_cesaroLimMap.symm
    let e2 := LinearMap.quotKerEquivOfSurjective cesaroLimMap cesaroLimMap_surjective
    refine ⟨e1.trans e2, fun a => ?_⟩
    have heq : (e1.trans e2) (Submodule.Quotient.mk a) = cesaroLimMap a := rfl
    rw [heq]
    exact tendsto_cesaroLim a
  · let f : (cesaroSpace ⧸ nullSeqSubmodule) →ₗ[ℚ] ℝ :=
      Submodule.liftQ nullSeqSubmodule cesaroLimMap
        (by rw [ker_cesaroLimMap]; exact null_le_cesaroZero)
    refine ⟨f, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨a, ha⟩ := cesaroLimMap_surjective y
      exact ⟨Submodule.Quotient.mk a, ha⟩
    · have hinj : Function.Injective (fun u : ℕ → Bool =>
          (⟨Submodule.Quotient.mk (altMem u), by
            show f (Submodule.Quotient.mk (altMem u)) = 0
            change cesaroLimMap (altMem u) = 0
            exact tendsto_nhds_unique (tendsto_cesaroLim (altMem u))
              (altSeq_tendsto_zero u)⟩ : LinearMap.ker f)) := by
        intro u v huv
        by_contra hne
        have hq : (Submodule.Quotient.mk (altMem u) : cesaroSpace ⧸ nullSeqSubmodule) =
            Submodule.Quotient.mk (altMem v) := congrArg Subtype.val huv
        rw [Submodule.Quotient.eq] at hq
        have hc : altMem u - altMem v ∈ cauchySubmodule := ⟨0, hq⟩
        exact altMem_sub_not_cauchy hne hc
      exact hinj.uncountable
    · intro a
      exact tendsto_cesaroLim a
  · have hinj : Function.Injective (fun u : ℕ → Bool =>
        (Submodule.Quotient.mk (altMem u) : cesaroSpace ⧸ cauchySubmodule)) := by
      intro u v huv
      by_contra hne
      rw [Submodule.Quotient.eq] at huv
      exact altMem_sub_not_cauchy hne huv
    exact hinj.uncountable
