import OMAStatements.S_mo_411951
import Mathlib

namespace OMA.P411951

abbrev Γ := Lex (ℤ × ℤ)
abbrev K := HahnSeries Γ ℚ
noncomputable abbrev v : AddValuation K (WithTop Γ) := HahnSeries.addVal Γ ℚ
noncomputable abbrev A : Subring K := (v.toValuation).integer

lemma memA (x : K) : x ∈ A ↔ x = 0 ∨ 0 ≤ x.order := by
  show 0 ≤ v x ↔ _
  by_cases hx : x = 0
  · simp [hx]
  · rw [HahnSeries.addVal_apply_of_ne hx]
    simp [hx]

lemma fst_mono {g h : Γ} (hgh : g ≤ h) : (ofLex g).1 ≤ (ofLex h).1 := by
  rcases Prod.Lex.le_iff.mp hgh with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma nonneg_of_fst {g : Γ} (h : 1 ≤ (ofLex g).1) : 0 ≤ g := by
  apply Prod.Lex.le_iff.mpr
  left
  show (0 : ℤ) < (ofLex g).1
  omega

lemma fst_add (g h : Γ) : (ofLex (g + h)).1 = (ofLex g).1 + (ofLex h).1 := rfl

noncomputable def s (g : Γ) : K := HahnSeries.single g (1 : ℚ)

lemma s_ne (g : Γ) : s g ≠ 0 := by simp [s]

lemma s_order (g : Γ) : (s g).order = g := HahnSeries.order_single one_ne_zero

lemma s_mul (g h : Γ) : s g * s h = s (g + h) := by
  simp [s, HahnSeries.single_mul_single]

lemma s_mem {g : Γ} (hg : 0 ≤ g) : s g ∈ A := (memA _).mpr (Or.inr (by rw [s_order]; exact hg))

noncomputable def P1 : Ideal A where
  carrier := {x | (x : K) = 0 ∨ 1 ≤ (ofLex (x : K).order).1}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    show ((x : K) + y) = 0 ∨ 1 ≤ (ofLex ((x : K) + y).order).1
    by_cases hxy : (x : K) + y = 0
    · exact Or.inl hxy
    right
    have hm := HahnSeries.min_order_le_order_add hxy
    rcases hx with hx | hx
    · simp only [hx, zero_add] at hxy ⊢
      rcases hy with hy | hy
      · exact absurd hy hxy
      · exact hy
    rcases hy with hy | hy
    · simp only [hy, add_zero]; exact hx
    rcases min_choice (x : K).order (y : K).order with e | e
    · rw [e] at hm; exact hx.trans (fst_mono hm)
    · rw [e] at hm; exact hy.trans (fst_mono hm)
  smul_mem' := by
    intro c x hx
    show ((c : K) * x) = 0 ∨ 1 ≤ (ofLex ((c : K) * x).order).1
    by_cases hc : (c : K) = 0
    · left; simp [hc]
    rcases hx with hx | hx
    · left; simp [hx]
    have hx0 : (x : K) ≠ 0 := by
      intro h0; rw [h0] at hx; simp at hx
    right
    rw [HahnSeries.order_mul hc hx0, fst_add]
    have := ((memA _).mp c.2).resolve_left hc
    have := fst_mono this
    simp only [ofLex_zero, Prod.fst_zero] at this
    omega

lemma P1_prime : P1.IsPrime where
  ne_top' := by
    intro h
    have h1 : (1 : A) ∈ P1 := h ▸ Submodule.mem_top
    rcases h1 with h1 | h1
    · simp at h1
    · simp at h1
  mem_or_mem' := by
    intro x y hxy
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hx, hy⟩ := hcon
    have hx' : ¬ ((x : K) = 0 ∨ 1 ≤ (ofLex (x : K).order).1) := hx
    have hy' : ¬ ((y : K) = 0 ∨ 1 ≤ (ofLex (y : K).order).1) := hy
    rw [not_or] at hx' hy'
    have hxy' : ((x : K) * y) = 0 ∨ 1 ≤ (ofLex ((x : K) * y).order).1 := hxy
    have hx0 := fst_mono (((memA _).mp x.2).resolve_left hx'.1)
    have hy0 := fst_mono (((memA _).mp y.2).resolve_left hy'.1)
    simp only [ofLex_zero, Prod.fst_zero] at hx0 hy0
    rcases hxy' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hx'.1 h
      · exact hy'.1 h
    · rw [HahnSeries.order_mul hx'.1 hy'.1, fst_add] at h
      omega

lemma g01_nonneg : (0 : Γ) ≤ toLex ((0 : ℤ), (1 : ℤ)) :=
  Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, by simp⟩)

noncomputable def a : A := ⟨s (toLex (0, 1)), s_mem g01_nonneg⟩

lemma a_not_unit : ¬ IsUnit a := by
  rintro ⟨u, hu⟩
  have h1 : (a : K) * ((u⁻¹ : Aˣ) : A) = 1 := by
    rw [← hu]; exact congrArg Subtype.val u.mul_inv
  have hc0 : (((u⁻¹ : Aˣ) : A) : K) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h1' : s (toLex (0, 1)) * (((u⁻¹ : Aˣ) : A) : K) = 1 := h1
  have ho := congrArg HahnSeries.order h1'
  rw [HahnSeries.order_mul (s_ne _) hc0, HahnSeries.order_one] at ho
  have hc := ((memA _).mp (((u⁻¹ : Aˣ) : A)).2).resolve_left hc0
  rw [s_order] at ho
  have : (((u⁻¹ : Aˣ) : A) : K).order = - toLex ((0 : ℤ), (1 : ℤ)) := by
    exact eq_neg_of_add_eq_zero_right ho
  rw [this] at hc
  have := Prod.Lex.le_iff.mp hc
  simp at this

lemma a_not_mem : a ∉ P1 := by
  rintro (h | h)
  · exact s_ne _ h
  · change 1 ≤ (ofLex (s (toLex (0, 1))).order).1 at h
    rw [s_order] at h
    simp at h

lemma bot_lt_P1 : (⊥ : Ideal A) < P1 := by
  rw [bot_lt_iff_ne_bot]
  intro h
  have hb : (⟨s (toLex (1, 0)), s_mem (nonneg_of_fst (by simp))⟩ : A) ∈ P1 :=
    Or.inr (by change 1 ≤ (ofLex (s (toLex (1, 0))).order).1; rw [s_order]; simp)
  rw [h, Ideal.mem_bot] at hb
  exact s_ne _ (congrArg Subtype.val hb)

lemma P1_le {Q : Ideal A} (haQ : a ∈ Q) : P1 ≤ Q := by
  intro x hx
  rcases hx with hx | hx
  · have : x = 0 := Subtype.ext hx
    rw [this]; exact Q.zero_mem
  have hx0 : (x : K) ≠ 0 := by
    intro h0; rw [h0] at hx; simp at hx
  have hcm : (x : K) * s (toLex (0, -1)) ∈ A := by
    apply (memA _).mpr; right
    apply nonneg_of_fst
    rw [HahnSeries.order_mul hx0 (s_ne _), fst_add, s_order]
    simpa using hx
  have : x = a * ⟨_, hcm⟩ := by
    apply Subtype.ext
    change (x : K) = s (toLex (0, 1)) * ((x : K) * s (toLex (0, -1)))
    rw [mul_comm, mul_assoc, s_mul]
    have : (toLex ((0 : ℤ), (-1 : ℤ)) + toLex ((0 : ℤ), (1 : ℤ)) : Γ) = 0 := by
      apply ofLex.injective; simp
    rw [this]
    simp [s]
  rw [this]
  exact Q.mul_mem_right _ haQ

lemma height_ge (Q : Ideal A) [Q.IsPrime] (haQ : a ∈ Q) : 2 ≤ Q.height := by
  have := P1_prime
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime bot_lt_P1
  have h2 := Ideal.height_add_one_le_of_lt_of_isPrime
    (lt_of_le_of_ne (P1_le haQ) (fun e => a_not_mem (e ▸ haQ)))
  calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ (⊥ : Ideal A).height + 1 + 1 := by gcongr; exact zero_le
    _ ≤ P1.height + 1 := by gcongr
    _ ≤ Q.height := h2

end OMA.P411951

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411951.main) := by
  intro h
  let A₀ : Subalgebra ℤ OMA.P411951.A := Algebra.adjoin ℤ {OMA.P411951.a}
  have hA₀ : A₀.FG := ⟨{OMA.P411951.a}, by simp [A₀]⟩
  let a₀ : A₀ := ⟨OMA.P411951.a, Algebra.subset_adjoin rfl⟩
  let I₀ : Ideal A₀ := Ideal.span {a₀}
  have hI₀ : I₀.FG := ⟨{a₀}, by simp [I₀]⟩
  have hmap : I₀.map A₀.val.toRingHom = Ideal.span {OMA.P411951.a} := by
    simp [I₀, Ideal.map_span, a₀]
  have hne : I₀.map A₀.val.toRingHom ≠ ⊤ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_top]
    exact OMA.P411951.a_not_unit
  have hht : 2 ≤ (I₀.map A₀.val.toRingHom).height := by
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun Q hQ => ?_
    have := hQ.1.1
    apply OMA.P411951.height_ge Q
    apply hQ.1.2
    rw [hmap]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨S, hS, hSfg, hS2⟩ := h OMA.P411951.A A₀ hA₀ I₀ hI₀ hne hht
  have : Algebra.FiniteType ℤ S := (Subalgebra.fg_iff_finiteType S).mp hSfg
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have hmapS : I₀.map (Subalgebra.inclusion hS).toRingHom =
      Ideal.span {Subalgebra.inclusion hS a₀} := by
    simp [I₀, Ideal.map_span]
  have hnu : ¬ IsUnit (Subalgebra.inclusion hS a₀) := by
    intro hu
    exact OMA.P411951.a_not_unit (hu.map S.val)
  have hle := Ideal.height_span_singleton_le_one hnu
  rw [hmapS] at hS2
  have := hS2.trans hle
  norm_num at this

