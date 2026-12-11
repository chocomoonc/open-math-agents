import OMAStatements.S_mo_393042
import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable def OMA.T_393042 {X : Type*} [MetricSpace X] (s : ℕ → X) (x₀ : X) (η : ℝ≥0∞) :
    ℕ → X → X
  | 0 => fun _ => x₀
  | N + 1 => fun x => by
    classical
    exact if edist x (s N) < η then s N else OMA.T_393042 s x₀ η N x

theorem OMA.Tmeas_393042 {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : ℕ → X) (x₀ : X) (η : ℝ≥0∞) (N : ℕ) : Measurable (OMA.T_393042 s x₀ η N) := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    classical
    simp only [OMA.T_393042]
    refine Measurable.ite ?_ measurable_const ih
    exact measurableSet_lt (continuous_id.edist continuous_const).measurable measurable_const

theorem OMA.Tmem_393042 {X : Type*} [MetricSpace X] (s : ℕ → X) (x₀ : X) (η : ℝ≥0∞)
    (N : ℕ) (x : X) :
    OMA.T_393042 s x₀ η N x ∈ insert x₀ (s '' (Finset.range N : Set ℕ)) := by
  induction N with
  | zero => simp [OMA.T_393042]
  | succ N ih =>
    classical
    simp only [OMA.T_393042]
    split_ifs
    · exact Or.inr ⟨N, by simp, rfl⟩
    · rcases ih with h | ⟨k, hk, hk'⟩
      · exact Or.inl h
      · exact Or.inr ⟨k, by simp at hk ⊢; omega, hk'⟩

theorem OMA.Tbound_393042 {X : Type*} [MetricSpace X] (s : ℕ → X) (x₀ : X) (η : ℝ≥0∞)
    (N : ℕ) (x : X) :
    edist x (OMA.T_393042 s x₀ η N x) ≤
      η + ({y | ∀ k < N, η ≤ edist y (s k)} : Set X).indicator (fun y => edist y x₀) x := by
  induction N with
  | zero => simp [OMA.T_393042]
  | succ N ih =>
    classical
    simp only [OMA.T_393042]
    split_ifs with h
    · exact le_trans h.le le_self_add
    · refine le_trans ih (add_le_add le_rfl ?_)
      by_cases hx : x ∈ ({y | ∀ k < N, η ≤ edist y (s k)} : Set X)
      · have hx' : x ∈ ({y | ∀ k < N + 1, η ≤ edist y (s k)} : Set X) := by
          intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact hx k hk
          · exact not_lt.1 h
        rw [indicator_of_mem hx, indicator_of_mem hx']
      · rw [indicator_of_notMem hx]; positivity

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hmom
  constructor
  · intro h
    have hε : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
      simp
    choose F π hmap hF hcost using fun n : ℕ => h _ (hε n)
    set D : Set X := ⋃ n, ((F n : Finset X) : Set X) with hD
    refine ⟨closure D, isClosed_closure, ?_, ?_⟩
    · exact (Set.countable_iUnion (fun n => (F n).countable_toSet)).isSeparable.closure
    · rw [ae_iff]
      have hsub : {x | ¬ x ∈ closure D} ⊆ ⋃ k : ℕ, {x | ((k : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x D} := by
        intro x hx
        simp only [mem_setOf_eq] at hx
        rw [Metric.mem_closure_iff_infEDist_zero] at hx
        have hpos : 0 < Metric.infEDist x D := pos_iff_ne_zero.2 hx
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hx
        refine mem_iUnion.2 ⟨k, ?_⟩
        simp only [mem_setOf_eq]
        calc ((k : ℝ≥0∞) + 1)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
          _ < _ := hk
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      set δ : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹ with hδ
      have hδ0 : δ ≠ 0 := by simp [hδ]
      have hδtop : δ ≠ ⊤ := by simp [hδ]
      have hbound : ∀ n : ℕ, μ {x | δ < Metric.infEDist x D} ≤ δ⁻¹ * ((n : ℝ≥0∞) + 1)⁻¹ := by
        intro n
        set V : Set X := {x | δ < Metric.infEDist x ((F n : Finset X) : Set X)} with hV
        have hVm : MeasurableSet V :=
          (isOpen_lt continuous_const Metric.continuous_infEDist).measurableSet
        have h1 : {x | δ < Metric.infEDist x D} ⊆ V := by
          intro x hx
          simp only [mem_setOf_eq, hV] at hx ⊢
          exact lt_of_lt_of_le hx (Metric.infEDist_anti (subset_iUnion (fun n => ((F n : Finset X) : Set X)) n))
        set A : Set (X × X) := Prod.fst ⁻¹' V ∩ {p | p.2 ∈ ((F n : Finset X) : Set X)} with hA
        have hAm : MeasurableSet A :=
          (measurable_fst hVm).inter (measurable_snd ((F n).finite_toSet.measurableSet))
        have h2 : μ V = π n A := by
          rw [← hmap n, Measure.map_apply measurable_fst hVm, hA, measure_inter_conull]
          exact hF n
        have h3 : δ * π n A ≤ ∫⁻ p, edist p.1 p.2 ∂(π n) := by
          rw [← lintegral_indicator_const hAm]
          apply lintegral_mono
          intro p
          by_cases hp : p ∈ A
          · rw [indicator_of_mem hp]
            obtain ⟨hp1, hp2⟩ := hp
            exact le_trans (le_of_lt hp1) (Metric.infEDist_le_edist_of_mem hp2)
          · rw [indicator_of_notMem hp]; positivity
        calc μ {x | δ < Metric.infEDist x D} ≤ μ V := measure_mono h1
          _ = π n A := h2
          _ = δ⁻¹ * (δ * π n A) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hδ0 hδtop, one_mul]
          _ ≤ δ⁻¹ * ((n : ℝ≥0∞) + 1)⁻¹ := by
            gcongr
            exact le_trans h3 (hcost n).le
      have hlim : Tendsto (fun n : ℕ => δ⁻¹ * ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
          have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
          refine this.congr (fun n => ?_)
          simp
        have := ENNReal.Tendsto.const_mul h0 (Or.inr (ENNReal.inv_ne_top.2 hδ0))
        simpa using this
      exact le_antisymm (ge_of_tendsto' hlim hbound) (by positivity)
  · rintro ⟨S, hSc, hSs, hSμ⟩ ε hε
    obtain ⟨c, hcc, hSc'⟩ := hSs
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hSμ.exists
      exact ⟨x, hx⟩
    have hcne : c.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      obtain ⟨x, hx⟩ := hSne
      have := hSc' hx
      rw [hc, closure_empty] at this
      exact this
    obtain ⟨s, rfl⟩ := hcc.exists_eq_range hcne
    set η : ℝ≥0∞ := min (ε / 2) 1 with hη
    have hη0 : 0 < η := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
    have hηtop : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set B : ℕ → Set X := fun N => {y | ∀ k < N, η ≤ edist y (s k)} with hB
    have hBm : ∀ N, MeasurableSet (B N) := by
      intro N
      have : B N = ⋂ k ∈ Finset.range N, {y | η ≤ edist y (s k)} := by
        ext y; simp [hB]
      rw [this]
      exact Finset.measurableSet_biInter _ fun k _ =>
        measurableSet_le measurable_const (continuous_id.edist continuous_const).measurable
    have hfm : Measurable fun y : X => edist y x₀ := (continuous_id.edist continuous_const).measurable
    have hlim : Tendsto (fun N => ∫⁻ y, (B N).indicator (fun y => edist y x₀) y ∂μ) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0)
        (fun y => edist y x₀) (fun N => hfm.indicator (hBm N))
        (fun N => Eventually.of_forall fun y => indicator_le_self _ _ y) hmom.ne ?_
      · simpa using this
      · filter_upwards [hSμ] with y hy
        have hy' := hSc' hy
        rw [EMetric.mem_closure_iff] at hy'
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hy' η hη0
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop k] with N hN
        rw [indicator_of_notMem]
        simp only [hB, mem_setOf_eq, not_forall, not_le]
        exact ⟨k, hN, hk⟩
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).exists
    set T := OMA.T_393042 s x₀ η N with hT
    have hTm : Measurable T := OMA.Tmeas_393042 s x₀ η N
    classical
    refine ⟨insert x₀ ((Finset.range N).image s), μ.map (fun x => (x, T x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst (measurable_id'.prodMk hTm)]
      exact Measure.map_id
    · rw [ae_map_iff (measurable_id'.prodMk hTm).aemeasurable]
      · refine Eventually.of_forall fun x => ?_
        have := OMA.Tmem_393042 s x₀ η N x
        simpa using this
      · exact measurable_snd (Finset.finite_toSet _).measurableSet
    · calc ∫⁻ p, edist p.1 p.2 ∂(μ.map fun x => (x, T x))
          ≤ ∫⁻ x, edist x (T x) ∂μ := lintegral_map_le _ _
        _ ≤ ∫⁻ x, (η + (B N).indicator (fun y => edist y x₀) x) ∂μ :=
          lintegral_mono fun x => OMA.Tbound_393042 s x₀ η N x
        _ = η + ∫⁻ x, (B N).indicator (fun y => edist y x₀) x ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_of_le_of_lt hηtop (min_le_left _ _) hN
        _ = ε := ENNReal.add_halves ε
