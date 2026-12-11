import OMAStatements.S_mo_483588
import Mathlib

namespace OMA.MO483588

/-- The free group on two generators. -/
abbrev F := FreeGroup (Fin 2)

/-- Signed generators. -/
abbrev St := Fin 2 × Bool

/-- Vertices: tree vertices `inl g` and one vertex `inr (g, s)` for the tree edge `g -- g * s`. -/
abbrev V := F ⊕ (F × Fin 2)

/-- The group element of a signed generator. -/
def stp (x : St) : F := if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

/-- The inverse signed generator. -/
def iv (x : St) : St := (x.1, !x.2)

/-- Weights of signed generators in `ZMod 5`. -/
def e (x : St) : ZMod 5 := if x.2 then ((x.1 : ℕ) : ZMod 5) + 1 else -(((x.1 : ℕ) : ZMod 5) + 1)

/-- The homomorphism `a ↦ 1`, `b ↦ 2` to `ZMod 5`. -/
def hh : F →* Multiplicative (ZMod 5) :=
  FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (((i : ℕ) : ZMod 5) + 1))

/-- Additive version of `hh`. -/
def H (g : F) : ZMod 5 := Multiplicative.toAdd (hh g)

theorem H_mul (g k : F) : H (g * k) = H g + H k := by
  simp [H]

theorem H_one : H 1 = 0 := by simp [H]

theorem H_stp (x : St) : H (stp x) = e x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [H, stp, e, hh]

theorem e_ne_zero : ∀ x : St, e x ≠ 0 := by decide
theorem e_inj : ∀ x y : St, e x = e y → x = y := by decide
theorem e_add : ∀ x y : St, e x + e y = 0 → y = iv x := by decide
theorem e_pos : ∀ s t : Fin 2, e (s, true) + e (t, true) ≠ 0 := by decide

theorem stp_iv (x : St) : stp (iv x) = (stp x)⁻¹ := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [stp, iv]

theorem iv_iv (x : St) : iv (iv x) = x := by
  obtain ⟨i, b⟩ := x
  cases b <;> simp [iv]

theorem stp_ne_one (x : St) : stp x ≠ 1 := by
  intro h
  have := H_stp x
  rw [h, H_one] at this
  exact e_ne_zero x this.symm

theorem stp_inj (x y : St) (h : stp x = stp y) : x = y := by
  apply e_inj
  rw [← H_stp, ← H_stp, h]

theorem stp_true (s : Fin 2) : stp (s, true) = FreeGroup.of s := by simp [stp]

/-- The colouring: tree vertices by `H`, an edge vertex by the endpoint farther from the root. -/
noncomputable def col : V → ZMod 5
  | .inl g => H g
  | .inr (g, s) =>
      if (FreeGroup.toWord g).getLast? = some (s, false) then H g else H (g * stp (s, true))

/-- The generating relation of the graph. -/
def R : V → V → Prop
  | .inl g, .inl g' => (∃ x, g' = g * stp x) ∨ ∃ x y, g' = g * stp x * stp y
  | .inr (g, s), .inl k => ∃ y, y ≠ (s, true) ∧ k = g * stp y
  | .inl _, .inr _ => False
  | .inr (g, s), .inr (g', t) =>
      g = g' ∨ g = g' * stp (t, true) ∨ g * stp (s, true) = g' * stp (t, true)

/-- The graph. -/
def Γ : SimpleGraph V := SimpleGraph.fromRel R

theorem last_lemma (g : F) (s : Fin 2)
    (h : (FreeGroup.toWord g).getLast? ≠ some (s, false)) :
    (FreeGroup.toWord (g * stp (s, true))).getLast? = some (s, true) := by
  have hred : FreeGroup.IsReduced (FreeGroup.toWord g ++ [(s, true)]) := by
    unfold FreeGroup.IsReduced
    refine List.IsChain.append FreeGroup.isReduced_toWord (List.isChain_singleton _) ?_
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    intro h1
    simp only [Option.mem_def] at hx
    by_contra h2
    apply h
    rw [hx]
    obtain ⟨x1, x2⟩ := x
    simp only at h1 h2
    subst h1
    cases x2 <;> simp_all
  rw [stp_true, FreeGroup.toWord_mul, FreeGroup.toWord_of, hred.reduce_eq]
  simp

theorem col_ne : ∀ u v : V, R u v → u ≠ v → col u ≠ col v := by
  intro u v hR hne
  rcases u with g | ⟨g, s⟩ <;> rcases v with g' | ⟨g', t⟩
  · rcases hR with ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · intro h
      simp only [col, H_mul, H_stp] at h
      exact e_ne_zero x (by linear_combination -h)
    · intro h
      simp only [col, H_mul, H_stp] at h
      have h0 : e x + e y = 0 := by linear_combination -h
      have hy := e_add x y h0
      apply hne
      rw [hy, stp_iv]
      simp
  · exact hR.elim
  · obtain ⟨y, hy, rfl⟩ := hR
    intro h
    simp only [col, H_mul, H_stp] at h
    split_ifs at h
    · exact e_ne_zero y (by linear_combination -h)
    · exact hy (e_inj _ _ (by linear_combination -h))
  · rcases hR with rfl | rfl | hR
    · have hst : s ≠ t := by
        intro hst
        apply hne
        rw [hst]
      intro h
      simp only [col, H_mul, H_stp] at h
      split_ifs at h with h1 h2 h2
      · rw [h1] at h2
        simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h2
        exact hst h2
      · exact e_ne_zero (t, true) (by linear_combination -h)
      · exact e_ne_zero (s, true) (by linear_combination h)
      · have := e_inj _ _ (add_left_cancel h)
        simp only [Prod.mk.injEq, and_true] at this
        exact hst this
    · intro h
      simp only [col, H_mul, H_stp] at h
      split_ifs at h with h1 h2 h2
      · exact e_ne_zero (t, true) (by linear_combination h)
      · have h3 := last_lemma g' t h2
        rw [h1] at h3
        simp at h3
      · exact e_pos t s (by linear_combination h)
      · exact e_ne_zero (s, true) (by linear_combination h)
    · have hH : H g + e (s, true) = H g' + e (t, true) := by
        rw [← H_stp, ← H_stp, ← H_mul, ← H_mul, hR]
      intro h
      simp only [col, H_mul, H_stp] at h
      split_ifs at h with h1 h2 h2
      · have hst : (s, true) = (t, true) := e_inj _ _ (by linear_combination hH - h)
        simp only [Prod.mk.injEq, and_true] at hst
        subst hst
        apply hne
        rw [mul_right_cancel hR]
      · exact e_ne_zero (s, true) (by linear_combination hH - h)
      · exact e_ne_zero (t, true) (by linear_combination h - hH)
      · have h3 := last_lemma g s h1
        have h4 := last_lemma g' t h2
        rw [hR, h4] at h3
        simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h3
        subst h3
        apply hne
        rw [mul_right_cancel hR]

theorem adj_iff (u v : V) : Γ.Adj u v ↔ u ≠ v ∧ (R u v ∨ R v u) := by
  simp [Γ, SimpleGraph.fromRel_adj]

theorem col_proper (u v : V) (h : Γ.Adj u v) : col u ≠ col v := by
  rw [adj_iff] at h
  rcases h with ⟨hne, h | h⟩
  · exact col_ne u v h hne
  · exact (col_ne v u h hne.symm).symm

theorem colorable5 : Γ.Colorable 5 :=
  ⟨SimpleGraph.Coloring.mk (α := Fin 5) col (fun {u v} h => col_proper u v h)⟩

theorem adj_step (g : F) (x : St) : Γ.Adj (.inl g) (.inl (g * stp x)) := by
  rw [adj_iff]
  refine ⟨?_, Or.inl (Or.inl ⟨x, rfl⟩)⟩
  intro h
  have h1 : g = g * stp x := Sum.inl.inj h
  exact stp_ne_one x (by simpa using h1.symm)

theorem adj_two (g : F) (x y : St) (hxy : x ≠ y) :
    Γ.Adj (.inl (g * stp x)) (.inl (g * stp y)) := by
  rw [adj_iff]
  refine ⟨?_, Or.inl (Or.inr ⟨iv x, y, ?_⟩)⟩
  · intro h
    have h1 : g * stp x = g * stp y := Sum.inl.inj h
    exact hxy (stp_inj x y (mul_left_cancel h1))
  · rw [stp_iv]
    simp

theorem adj_q (g : F) (s : Fin 2) (y : St) (hy : y ≠ (s, true)) :
    Γ.Adj (.inr (g, s)) (.inl (g * stp y)) := by
  rw [adj_iff]
  exact ⟨by simp, Or.inl ⟨y, hy, rfl⟩⟩

/-- The closed neighbourhood of a tree vertex is rainbow in every proper colouring. -/
theorem clique_inj {n : ℕ} (c : V → Fin n) (hc : ∀ u v, Γ.Adj u v → c u ≠ c v) (g : F) :
    Function.Injective (fun o : Option St =>
      match o with
      | none => c (.inl g)
      | some x => c (.inl (g * stp x))) := by
  intro a b hab
  rcases a with _ | x <;> rcases b with _ | y
  · rfl
  · exact absurd hab (hc _ _ (adj_step g y))
  · exact absurd hab.symm (hc _ _ (adj_step g x))
  · by_contra hne
    have hxy : x ≠ y := fun h => hne (by rw [h])
    exact hc _ _ (adj_two g x y hxy) hab

theorem not_colorable4 : ¬ Γ.Colorable 4 := by
  rintro ⟨C⟩
  have hinj := clique_inj (n := 4) C (fun u v h => C.valid h) 1
  have := Fintype.card_le_of_injective _ hinj
  simp at this

theorem chrom : Γ.chromaticNumber = ((5 : ℕ) : ℕ∞) := by
  have := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := Γ) (n := 4)).mpr
    ⟨colorable5, not_colorable4⟩
  rw [this]
  norm_num

theorem reach_inl (g : F) : ∀ k : F, Γ.Reachable (.inl k) (.inl (k * g)) := by
  induction g using FreeGroup.induction_on with
  | C1 => intro k; simp
  | of x =>
    intro k
    have := adj_step k (x, true)
    rw [stp_true] at this
    exact this.reachable
  | inv_of x _ =>
    intro k
    have := adj_step k (x, false)
    simp only [stp] at this
    exact this.reachable
  | mul x y hx hy =>
    intro k
    have h1 := hx k
    have h2 := hy (k * x)
    rw [mul_assoc] at h2
    exact h1.trans h2

theorem reach_all (v : V) : Γ.Reachable (.inl 1) v := by
  rcases v with g | ⟨g, s⟩
  · simpa using reach_inl g 1
  · have h1 : Γ.Reachable (.inl 1) (.inl (g * stp (s, false))) := by
      simpa using reach_inl (g * stp (s, false)) 1
    exact h1.trans (adj_q g s (s, false) (by simp)).symm.reachable

theorem connected : Γ.Connected := by
  have : Nonempty V := ⟨.inl 1⟩
  exact ⟨fun u v => (reach_all u).symm.trans (reach_all v)⟩

/-- Left translation of the vertex set. -/
def tr (k : F) : V ≃ V :=
  Equiv.sumCongr (Equiv.mulLeft k) (Equiv.prodCongr (Equiv.mulLeft k) (Equiv.refl _))

theorem R_tr (k : F) (u v : V) : R (tr k u) (tr k v) ↔ R u v := by
  rcases u with g | ⟨g, s⟩ <;> rcases v with g' | ⟨g', t⟩ <;> simp [R, tr, mul_assoc]

/-- Left translation as a graph automorphism. -/
def Lt (k : F) : Γ ≃g Γ where
  toEquiv := tr k
  map_rel_iff' := by
    intro u v
    rw [adj_iff, adj_iff, R_tr, R_tr]
    simp

theorem Lt_inl (k g : F) : Lt k (.inl g) = .inl (k * g) := rfl
theorem Lt_inr (k g : F) (s : Fin 2) : Lt k (.inr (g, s)) = .inr (k * g, s) := rfl

theorem orbits : ∃ S : Finset V, ∀ v, ∃ φ : Γ ≃g Γ, ∃ s ∈ S, φ s = v := by
  refine ⟨{.inl 1, .inr (1, 0), .inr (1, 1)}, ?_⟩
  intro v
  rcases v with g | ⟨g, s⟩
  · exact ⟨Lt g, .inl 1, by simp, by simp [Lt_inl]⟩
  · refine ⟨Lt g, .inr (1, s), ?_, by simp [Lt_inr]⟩
    fin_cases s <;> simp

/-- Group coordinate of a vertex. -/
def pr : V → F
  | .inl g => g
  | .inr (g, _) => g

/-- Tag of a vertex. -/
def tg : V → Option (Fin 2)
  | .inl _ => none
  | .inr (_, s) => some s

/-- Rebuild a vertex from its coordinate and tag. -/
def mk : F → Option (Fin 2) → V
  | g, none => .inl g
  | g, some s => .inr (g, s)

theorem mk_pr_tg (v : V) : mk (pr v) (tg v) = v := by
  rcases v with g | ⟨g, s⟩ <;> rfl

/-- Optional step. -/
def po : Option St → F
  | none => 1
  | some x => stp x

theorem R_near (u v : V) (h : R u v) : ∃ x y : Option St, pr v = pr u * po x * po y := by
  rcases u with g | ⟨g, s⟩ <;> rcases v with g' | ⟨g', t⟩
  · rcases h with ⟨x, rfl⟩ | ⟨x, y, rfl⟩
    · exact ⟨some x, none, by simp [pr, po]⟩
    · exact ⟨some x, some y, by simp [pr, po]⟩
  · exact h.elim
  · obtain ⟨y, _, rfl⟩ := h
    exact ⟨some y, none, by simp [pr, po]⟩
  · rcases h with rfl | rfl | h
    · exact ⟨none, none, by simp [pr, po]⟩
    · refine ⟨some (iv (t, true)), none, ?_⟩
      simp [pr, po, stp_iv]
    · refine ⟨some (s, true), some (iv (t, true)), ?_⟩
      simp only [pr, po, stp_iv]
      rw [h]
      simp

theorem near_symm (a b : F) (h : ∃ x y : Option St, b = a * po x * po y) :
    ∃ x y : Option St, a = b * po x * po y := by
  obtain ⟨x, y, rfl⟩ := h
  refine ⟨y.map iv, x.map iv, ?_⟩
  rcases x with _ | x <;> rcases y with _ | y <;> simp [po, stp_iv]

theorem adj_near (u v : V) (h : Γ.Adj u v) : ∃ x y : Option St, pr v = pr u * po x * po y := by
  rw [adj_iff] at h
  rcases h with ⟨_, h | h⟩
  · exact R_near u v h
  · exact near_symm _ _ (R_near v u h)

theorem valence : ∃ D : ℕ, ∀ v, (Γ.neighborSet v).encard ≤ D := by
  refine ⟨Fintype.card (Option St × Option St × Option (Fin 2)), ?_⟩
  intro u
  have hsub : Γ.neighborSet u ⊆
      (fun p : Option St × Option St × Option (Fin 2) =>
        mk (pr u * po p.1 * po p.2.1) p.2.2) '' Set.univ := by
    intro v hv
    obtain ⟨x, y, hxy⟩ := adj_near u v hv
    refine ⟨(x, y, tg v), Set.mem_univ _, ?_⟩
    simp only
    rw [← hxy, mk_pr_tg]
  calc (Γ.neighborSet u).encard ≤ _ := Set.encard_le_encard hsub
    _ ≤ (Set.univ : Set (Option St × Option St × Option (Fin 2))).encard :=
        Set.encard_image_le _ _
    _ = _ := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]

/-- The edge vertex of the tree edge leaving `g` in direction `x`. -/
def Q (g : F) (x : St) : V := if x.2 then .inr (g, x.1) else .inr (g * stp x, x.1)

theorem Q_true (g : F) (s : Fin 2) : Q g (s, true) = .inr (g, s) := rfl
theorem Q_false (g : F) (s : Fin 2) : Q g (s, false) = .inr (g * stp (s, false), s) := rfl

theorem Q_iv (g : F) (x : St) : Q (g * stp x) (iv x) = Q g x := by
  obtain ⟨s, b⟩ := x
  cases b
  · show Q (g * stp (s, false)) (s, true) = Q g (s, false)
    rw [Q_true, Q_false]
  · show Q (g * stp (s, true)) (s, false) = Q g (s, true)
    rw [Q_true, Q_false]
    simp [stp]

theorem Q_Lt (k g : F) (x : St) : Lt k (Q g x) = Q (k * g) x := by
  obtain ⟨s, b⟩ := x
  cases b
  · rw [Q_false, Q_false, Lt_inr, mul_assoc]
  · rw [Q_true, Q_true, Lt_inr]

theorem Q_adj (g : F) (x y : St) (hxy : x ≠ y) : Γ.Adj (Q g x) (Q g y) := by
  obtain ⟨s, b⟩ := x
  obtain ⟨t, b'⟩ := y
  rw [adj_iff]
  cases b <;> cases b'
  · have hst : s ≠ t := by
      rintro rfl
      exact hxy rfl
    rw [Q_false, Q_false]
    refine ⟨?_, Or.inl (Or.inr (Or.inr ?_))⟩
    · intro h
      exact hst (Prod.mk.inj (Sum.inr.inj h)).2
    · simp [stp]
  · rw [Q_false, Q_true]
    refine ⟨?_, Or.inr (Or.inr (Or.inl ?_))⟩
    · intro h
      have h1 := (Prod.mk.inj (Sum.inr.inj h)).1
      exact stp_ne_one (s, false) (by simpa using h1)
    · simp [stp]
  · rw [Q_true, Q_false]
    refine ⟨?_, Or.inl (Or.inr (Or.inl ?_))⟩
    · intro h
      have h1 := (Prod.mk.inj (Sum.inr.inj h)).1
      exact stp_ne_one (t, false) (by simpa using h1.symm)
    · simp [stp]
  · have hst : s ≠ t := by
      rintro rfl
      exact hxy rfl
    rw [Q_true, Q_true]
    refine ⟨?_, Or.inl (Or.inl rfl)⟩
    intro h
    exact hst (Prod.mk.inj (Sum.inr.inj h)).2

theorem dich (c : V → Fin 5) (hc : ∀ u v, Γ.Adj u v → c u ≠ c v) (g : F) (s : Fin 2) :
    c (.inr (g, s)) = c (.inl g) ∨ c (.inr (g, s)) = c (.inl (g * stp (s, true))) := by
  have hinj := clique_inj c hc g
  have hbij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  obtain ⟨o, ho⟩ := hbij.2 (c (.inr (g, s)))
  rcases o with _ | x
  · left
    exact ho.symm
  · by_cases hx : x = (s, true)
    · right
      subst hx
      exact ho.symm
    · exact absurd ho.symm (hc _ _ (adj_q g s x hx))

theorem dichQ (c : V → Fin 5) (hc : ∀ u v, Γ.Adj u v → c u ≠ c v) (g : F) (x : St) :
    c (Q g x) = c (.inl g) ∨ c (Q g x) = c (.inl (g * stp x)) := by
  obtain ⟨s, b⟩ := x
  cases b
  · rw [Q_false]
    rcases dich c hc (g * stp (s, false)) s with h | h
    · right
      exact h
    · left
      rw [h]
      simp [stp]
  · rw [Q_true]
    exact dich c hc g s

open MeasureTheory in
theorem no_measure [MeasurableSpace (V → Fin 5)] [BorelSpace (V → Fin 5)]
    (μ : Measure (V → Fin 5)) (h1 : μ Set.univ = 1)
    (h0 : μ {c | ∃ u v, Γ.Adj u v ∧ c u = c v} = 0)
    (hinv : ∀ φ : Γ ≃g Γ, μ.map (fun c => c ∘ φ) = μ) : False := by
  set N : Set (V → Fin 5) := {c | ∃ u v, Γ.Adj u v ∧ c u = c v} with hN
  let U : F → St → Set (V → Fin 5) := fun g x => {c | c (Q g x) = c (.inl g)}
  have hUm : ∀ g x, MeasurableSet (U g x) := fun g x =>
    (isClosed_eq (continuous_apply (Q g x)) (continuous_apply (Sum.inl g))).measurableSet
  have hproper : ∀ c, c ∉ N → ∀ u v, Γ.Adj u v → c u ≠ c v := by
    intro c hc u v huv heq
    exact hc ⟨u, v, huv, heq⟩
  have htr : ∀ g x, μ (U g x) = μ (U 1 x) := by
    intro g x
    have hm : Measurable (fun c : V → Fin 5 => c ∘ Lt g) :=
      (continuous_pi fun v => continuous_apply (Lt g v)).measurable
    have hpre : U g x = (fun c : V → Fin 5 => c ∘ Lt g) ⁻¹' (U 1 x) := by
      ext c
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Function.comp_apply, Q_Lt, Lt_inl, mul_one]
    rw [hpre, ← Measure.map_apply hm (hUm 1 x), hinv (Lt g)]
  have hcov : ∀ x, 1 ≤ μ (U 1 x) + μ (U 1 (iv x)) := by
    intro x
    have hsub : (Set.univ : Set (V → Fin 5)) ⊆ (N ∪ U 1 x) ∪ U (stp x) (iv x) := by
      intro c _
      by_cases hc : c ∈ N
      · exact Or.inl (Or.inl hc)
      · rcases dichQ c (hproper c hc) 1 x with h | h
        · exact Or.inl (Or.inr h)
        · right
          have hq := Q_iv 1 x
          rw [one_mul] at hq
          show c (Q (stp x) (iv x)) = c (.inl (stp x))
          rw [hq, h, one_mul]
    calc (1 : ENNReal) = μ Set.univ := h1.symm
      _ ≤ μ ((N ∪ U 1 x) ∪ U (stp x) (iv x)) := measure_mono hsub
      _ ≤ μ (N ∪ U 1 x) + μ (U (stp x) (iv x)) := measure_union_le _ _
      _ ≤ (μ N + μ (U 1 x)) + μ (U (stp x) (iv x)) := by
          gcongr
          exact measure_union_le _ _
      _ = μ (U 1 x) + μ (U 1 (iv x)) := by
          rw [h0, zero_add, htr (stp x) (iv x)]
  have hdisj : ∀ x y : St, x ≠ y → μ (U 1 x ∩ U 1 y) = 0 := by
    intro x y hxy
    refine measure_mono_null ?_ h0
    rintro c ⟨hx, hy⟩
    exact ⟨Q 1 x, Q 1 y, Q_adj 1 x y hxy, hx.trans hy.symm⟩
  have hsum : ∑ x : St, μ (U 1 x) ≤ 1 := by
    have h := measure_biUnion_finset₀ (μ := μ) (s := (Finset.univ : Finset St))
      (f := fun x => U 1 x)
      (fun x _ y _ hxy => hdisj x y hxy) (fun x _ => (hUm 1 x).nullMeasurableSet)
    rw [← h, ← h1]
    exact measure_mono (Set.subset_univ _)
  have h2 : (2 : ENNReal) ≤ 1 := by
    calc (2 : ENNReal) = 1 + 1 := by norm_num
      _ ≤ (μ (U 1 (0, true)) + μ (U 1 (iv (0, true)))) +
          (μ (U 1 (1, true)) + μ (U 1 (iv (1, true)))) := add_le_add (hcov _) (hcov _)
      _ = ∑ x : St, μ (U 1 x) := by
          rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, Fintype.sum_bool]
          simp only [iv, Bool.not_true]
      _ ≤ 1 := hsum
  norm_num at h2

end OMA.MO483588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro h
  obtain ⟨μ, h1, h0, hinv⟩ := h OMA.MO483588.V OMA.MO483588.Γ 5 OMA.MO483588.connected
    OMA.MO483588.chrom OMA.MO483588.valence OMA.MO483588.orbits
  exact @OMA.MO483588.no_measure (borel _) (@BorelSpace.mk _ _ (borel _) rfl) μ h1 h0 hinv
