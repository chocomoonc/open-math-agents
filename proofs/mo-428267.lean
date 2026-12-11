import OMAStatements.S_mo_428267
import Mathlib

open OMA.S_mo_428267

namespace OMA
namespace Baumslag

/- The permutations a and c satisfy c⁻¹ac = a². To realize c as b⁻¹ab,
   match each c-orbit with an a-orbit and choose corresponding points. -/
private abbrev P := ℚ × ℤ
private def aShift (n : ℤ) (x : P) : P := (x.1 + n, x.2)
private def cShift (n : ℤ) (x : P) : P := (x.1 / (2 : ℚ)^n, x.2 + n)
private def cLabel (x : P) : ℚ := x.1 * (2 : ℚ)^x.2
private def aLabel (x : P) : P := (x.1 - ⌊x.1⌋, x.2)

private lemma aShift_add (m n : ℤ) (x : P) :
    aShift m (aShift n x) = aShift (m+n) x := by
  apply Prod.ext
  · simp [aShift]; ring
  · rfl

private lemma cShift_add (m n : ℤ) (x : P) :
    cShift m (cShift n x) = cShift (m+n) x := by
  ext <;> simp [cShift, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), div_div] <;> ring

private lemma aLabel_shift (n : ℤ) (x : P) : aLabel (aShift n x) = aLabel x := by
  ext <;> simp [aLabel, aShift, Int.floor_add_intCast]

private lemma cLabel_shift (n : ℤ) (x : P) : cLabel (cShift n x) = cLabel x := by
  dsimp [cLabel, cShift]
  rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  field_simp

private lemma aLabel_eq {x y : P} (h : aLabel x = aLabel y) : ∃ n, aShift n x = y := by
  have hs : (aLabel x).2 = (aLabel y).2 := congrArg Prod.snd h
  refine ⟨⌊y.1⌋ - ⌊x.1⌋, Prod.ext ?_ hs⟩
  have hh := congrArg Prod.fst h
  change x.1 - (⌊x.1⌋ : ℚ) = y.1 - (⌊y.1⌋ : ℚ) at hh
  dsimp [aShift]
  push_cast
  linarith

private lemma cLabel_eq {x y : P} (h : cLabel x = cLabel y) : ∃ n, cShift n x = y := by
  refine ⟨y.2-x.2, Prod.ext ?_ (by simp [cShift])⟩
  dsimp [cLabel] at h
  dsimp [cShift]
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  apply (div_eq_iff (by positivity)).2
  rw [← mul_div_assoc, ← h]
  field_simp

private lemma aShift_inj (x : P) : Function.Injective (fun n => aShift n x) := by
  intro i j h
  have hh := congrArg Prod.fst h
  simp [aShift] at hh
  exact hh

private lemma cShift_inj (x : P) : Function.Injective (fun n => cShift n x) := by
  intro i j h
  simpa [cShift] using congrArg Prod.snd h

private def aPerm : Equiv.Perm P where
  toFun := aShift 1
  invFun := aShift (-1)
  left_inv x := by simp [aShift]
  right_inv x := by simp [aShift]

private def cPerm : Equiv.Perm P where
  toFun := cShift 1
  invFun := cShift (-1)
  left_inv x := by simp [cShift]
  right_inv x := by simp [cShift]

private lemma aPerm_zpow (n : ℤ) (x : P) : (aPerm ^ n) x = aShift n x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp [aShift]
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, ← aShift_add]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, sub_eq_add_neg, ← aShift_add]
    rfl

private lemma cPerm_zpow (n : ℤ) (x : P) : (cPerm ^ n) x = cShift n x := by
  induction n using Int.induction_on generalizing x with
  | zero => simp [cShift]
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, ← cShift_add]
    rfl
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, sub_eq_add_neg, ← cShift_add]
    rfl

/-- A finite matching between orbits, with one pair of corresponding points per match. -/
private structure Patch where
  edges : Set (P × P)
  finite : edges.Finite
  left {e f} : e ∈ edges → f ∈ edges → cLabel e.1 = cLabel f.1 → e = f
  right {e f} : e ∈ edges → f ∈ edges → aLabel e.2 = aLabel f.2 → e = f

private def Patch.empty : Patch := ⟨∅, Set.finite_empty, by simp, by simp⟩
private def Patch.C (p : Patch) : Set ℚ := (fun e => cLabel e.1) '' p.edges
private def Patch.A (p : Patch) : Set P := (fun e => aLabel e.2) '' p.edges

private def Patch.insert (p : Patch) (x y : P) (hx : cLabel x ∉ p.C)
    (hy : aLabel y ∉ p.A) : Patch where
  edges := Set.insert (x,y) p.edges
  finite := p.finite.insert _
  left he hf h := by
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · rfl
    · exact (hx ⟨_, hf, h.symm⟩).elim
    · exact (hx ⟨_, he, h⟩).elim
    · exact p.left he hf h
  right he hf h := by
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · rfl
    · exact (hy ⟨_, hf, h.symm⟩).elim
    · exact (hy ⟨_, he, h⟩).elim
    · exact p.right he hf h

private def Graph (s : Set (P × P)) (x y : P) : Prop :=
  ∃ e ∈ s, ∃ n : ℤ, cShift n e.1 = x ∧ aShift n e.2 = y

private lemma graph_edge {s : Set (P × P)} {x y : P} (h : (x,y) ∈ s) :
    Graph s x y := ⟨_, h, 0, by simp [cShift], by simp [aShift]⟩

private lemma graph_mono {s t : Set (P × P)} (h : s ⊆ t) {x y : P} :
    Graph s x y → Graph t x y := by
  rintro ⟨e, he, n, hx, hy⟩
  exact ⟨e, h he, n, hx, hy⟩

private lemma graph_shift {s : Set (P × P)} {x y : P} (h : Graph s x y) :
    Graph s (cPerm x) (aPerm y) := by
  obtain ⟨e, he, n, rfl, rfl⟩ := h
  exact ⟨e, he, 1+n, (cShift_add ..).symm, (aShift_add ..).symm⟩

/- Under a common translation, each c-orbit label is an injective affine function
   of the translation parameter. Two distinct points give distinct functions. -/
private lemma freshC (p : Patch) (x y : P) (hxy : x ≠ y) :
    ∃ n : ℤ, cLabel (aShift n x) ∉ p.C ∧ cLabel (aShift n y) ∉ p.C ∧
      cLabel (aShift n x) ≠ cLabel (aShift n y) := by
  have inj (z : P) : Function.Injective (fun n : ℤ => cLabel (aShift n z)) := by
    intro m n h
    change (z.1 + (m : ℚ)) * (2 : ℚ)^z.2 = (z.1 + (n : ℚ)) * (2 : ℚ)^z.2 at h
    exact_mod_cast add_left_cancel (mul_right_cancel₀ (by positivity) h)
  let bad : Set ℤ := {n | cLabel (aShift n x) = cLabel (aShift n y)}
  have hb : bad.Finite := by
    apply Set.Subsingleton.finite
    intro m hm n hn
    change (x.1 + (m : ℚ)) * (2 : ℚ)^x.2 = (y.1 + (m : ℚ)) * (2 : ℚ)^y.2 at hm
    change (x.1 + (n : ℚ)) * (2 : ℚ)^x.2 = (y.1 + (n : ℚ)) * (2 : ℚ)^y.2 at hn
    by_cases h : x.2 = y.2
    · rw [h] at hm
      exact (hxy (Prod.ext (add_right_cancel (mul_right_cancel₀ (by positivity) hm)) h)).elim
    · have hp : (2 : ℚ)^x.2 - (2 : ℚ)^y.2 ≠ 0 :=
        sub_ne_zero.mpr (fun e => h (zpow_right_injective₀ (by norm_num) (by norm_num) e))
      have he : ((m : ℚ) - n) * ((2 : ℚ)^x.2 - (2 : ℚ)^y.2) = 0 := by
        linear_combination hm - hn
      exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp)
  have hc : p.C.Finite := p.finite.image _
  obtain ⟨n, hn⟩ := (((hc.preimage (inj x).injOn).union
    (hc.preimage (inj y).injOn)).union hb).exists_notMem
  exact ⟨n, fun h => hn (Or.inl (Or.inl h)), fun h => hn (Or.inl (Or.inr h)),
    fun h => hn (Or.inr h)⟩

/- A large common c-shift moves both points to unused levels and shrinks their
   horizontal separation below 1. Distinct points then lie in distinct a-orbits. -/
private lemma freshA (p : Patch) (x y : P) (hxy : x ≠ y) :
    ∃ n : ℤ, aLabel (cShift n x) ∉ p.A ∧ aLabel (cShift n y) ∉ p.A ∧
      aLabel (cShift n x) ≠ aLabel (cShift n y) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |y.1 - x.1|
  have hp : (N : ℚ) < (2 : ℚ)^N := by exact_mod_cast N.lt_two_pow_self
  let used : Set ℤ := Prod.snd '' p.A
  have hf : used.Finite := (p.finite.image _).image _
  have fz (z : P) : ({n : ℕ | z.2 + n ∈ used}).Finite :=
    hf.preimage (f := fun n : ℕ => z.2 + (n : ℤ)) (fun u _ v _ h => by
      change z.2 + (u : ℤ) = z.2 + (v : ℤ) at h
      omega)
  obtain ⟨n, hb⟩ := (((fz x).union (fz y)).union (Set.finite_Iio N)).exists_notMem
  have hn : N ≤ n := le_of_not_gt (fun h => hb (Or.inr h))
  refine ⟨n, ?_, ?_, ?_⟩
  · intro h
    exact hb (Or.inl (Or.inl ⟨_, h, rfl⟩))
  · intro h
    exact hb (Or.inl (Or.inr ⟨_, h, rfl⟩))
  · intro h
    obtain ⟨k, hk⟩ := aLabel_eq h
    have hs := congrArg Prod.snd hk
    have hxy2 : x.2 = y.2 := by
      change x.2 + (n : ℤ) = y.2 + n at hs
      omega
    have hd : (y.1 - x.1) / (2 : ℚ)^n = (k : ℚ) := by
      have hh := congrArg Prod.fst hk
      change x.1 / (2 : ℚ)^(n : ℤ) + (k : ℚ) = y.1 / (2 : ℚ)^(n : ℤ) at hh
      rw [zpow_natCast] at hh
      rw [sub_div]
      linarith
    have hbound : |y.1 - x.1| < (2 : ℚ)^n :=
      (hN.trans hp).trans_le (pow_le_pow_right₀ (by norm_num) hn)
    have hsmall : |(k : ℚ)| < 1 := by
      rw [← hd, abs_div, abs_of_pos (by positivity : 0 < (2 : ℚ)^n)]
      exact (div_lt_one (by positivity)).2 hbound
    have hk0 : k = 0 := by
      have hh := abs_lt.mp hsmall
      have hlow : (-1 : ℤ) < k := by exact_mod_cast hh.1
      have hhigh : k < (1 : ℤ) := by exact_mod_cast hh.2
      omega
    rw [hk0, Int.cast_zero, div_eq_zero_iff] at hd
    exact hxy (Prod.ext (sub_eq_zero.mp (hd.resolve_right (by positivity))).symm hxy2)

private lemma Patch.two (p : Patch) {x y u v : P} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ q : Patch, p.edges ⊆ q.edges ∧ ∃ n m : ℤ,
      Graph q.edges (aShift n x) (cShift m u) ∧
      Graph q.edges (aShift n y) (cShift m v) := by
  obtain ⟨n, hx, hy, hxy'⟩ := freshC p x y hxy
  obtain ⟨m, hu, hv, huv'⟩ := freshA p u v huv
  let q := p.insert (aShift n x) (cShift m u) hx hu
  have hy' : cLabel (aShift n y) ∉ q.C := by
    rintro ⟨e, he, hh⟩
    rcases he with rfl | he
    · exact hxy' hh
    · exact hy ⟨_, he, hh⟩
  have hv' : aLabel (cShift m v) ∉ q.A := by
    rintro ⟨e, he, hh⟩
    rcases he with rfl | he
    · exact huv' hh
    · exact hv ⟨_, he, hh⟩
  let r := q.insert (aShift n y) (cShift m v) hy' hv'
  exact ⟨r, fun _ h => Or.inr (Or.inr h), n, m, graph_edge (Or.inr (Or.inl rfl)),
    graph_edge (Or.inl rfl)⟩

private def origin : P := (0, 0)
private def other : P := (0, 1)
private lemma origin_ne : origin ≠ other := by decide

private lemma Patch.coverLeft (p : Patch) (x : P) :
    ∃ q : Patch, p.edges ⊆ q.edges ∧ ∃ y, Graph q.edges x y := by
  by_cases hx : cLabel x ∈ p.C
  · obtain ⟨e, he, hl⟩ := hx
    obtain ⟨n, hn⟩ := cLabel_eq hl
    exact ⟨p, Set.Subset.rfl, aShift n e.2, e, he, n, hn, rfl⟩
  · obtain ⟨n, hy, -, -⟩ := freshA p origin other origin_ne
    exact ⟨p.insert x (cShift n origin) hx hy, fun _ h => Or.inr h, _, graph_edge (Or.inl rfl)⟩

private lemma Patch.coverRight (p : Patch) (y : P) :
    ∃ q : Patch, p.edges ⊆ q.edges ∧ ∃ x, Graph q.edges x y := by
  by_cases hy : aLabel y ∈ p.A
  · obtain ⟨e, he, hl⟩ := hy
    obtain ⟨n, hn⟩ := aLabel_eq hl
    exact ⟨p, Set.Subset.rfl, cShift n e.1, e, he, n, rfl, hn⟩
  · obtain ⟨n, hx, -, -⟩ := freshC p origin other origin_ne
    exact ⟨p.insert (aShift n origin) y hx hy, fun _ h => Or.inr h, _, graph_edge (Or.inl rfl)⟩

private lemma Graph.functional {s : Set (P × P)}
    (hl : ∀ {e f}, e ∈ s → f ∈ s → cLabel e.1 = cLabel f.1 → e = f)
    {x y z : P} (hy : Graph s x y) (hz : Graph s x z) : y = z := by
  obtain ⟨e, he, n, hen, rfl⟩ := hy
  obtain ⟨f, hf, m, hfm, rfl⟩ := hz
  have hh := congrArg cLabel (hen.trans hfm.symm)
  rw [cLabel_shift, cLabel_shift] at hh
  have hef := hl he hf hh
  subst f
  rw [cShift_inj e.1 (hen.trans hfm.symm)]

private lemma Graph.coinjective {s : Set (P × P)}
    (hr : ∀ {e f}, e ∈ s → f ∈ s → aLabel e.2 = aLabel f.2 → e = f)
    {x y z : P} (hx : Graph s x z) (hy : Graph s y z) : x = y := by
  obtain ⟨e, he, n, rfl, hen⟩ := hx
  obtain ⟨f, hf, m, rfl, hfm⟩ := hy
  have hh := congrArg aLabel (hen.trans hfm.symm)
  rw [aLabel_shift, aLabel_shift] at hh
  have hef := hr he hf hh
  subst f
  rw [aShift_inj e.2 (hen.trans hfm.symm)]

private lemma realize (p : ℕ → Patch) (hp : ∀ n, (p n).edges ⊆ (p (n+1)).edges)
    (hleft : ∀ x, ∃ n y, Graph (p n).edges x y)
    (hright : ∀ y, ∃ n x, Graph (p n).edges x y) :
    ∃ b : Equiv.Perm P, (∀ x, b (cPerm x) = aPerm (b x)) ∧
      ∀ n x y, Graph (p n).edges x y → b x = y := by
  let s := ⋃ i, (p i).edges
  have mono : Monotone (fun i => (p i).edges) := monotone_nat_of_le_succ hp
  have hs (i : ℕ) : (p i).edges ⊆ s := Set.subset_iUnion (fun j => (p j).edges) i
  have together {e f : P × P} (he : e ∈ s) (hf : f ∈ s) :
      ∃ i, e ∈ (p i).edges ∧ f ∈ (p i).edges := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hf
    exact ⟨max i j, mono (le_max_left ..) hi, mono (le_max_right ..) hj⟩
  have hl {e f} (he : e ∈ s) (hf : f ∈ s) (h : cLabel e.1 = cLabel f.1) : e = f := by
    obtain ⟨i, hie, hif⟩ := together he hf
    exact (p i).left hie hif h
  have hr {e f} (he : e ∈ s) (hf : f ∈ s) (h : aLabel e.2 = aLabel f.2) : e = f := by
    obtain ⟨i, hie, hif⟩ := together he hf
    exact (p i).right hie hif h
  have htotal (x : P) : ∃ y, Graph s x y := by
    obtain ⟨i, y, h⟩ := hleft x
    exact ⟨y, graph_mono (hs i) h⟩
  let f (x : P) := (htotal x).choose
  have hf (x : P) : Graph s x (f x) := (htotal x).choose_spec
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      exact Graph.coinjective hr (hf x) (h ▸ hf y)
    · intro y
      obtain ⟨i, x, h⟩ := hright y
      exact ⟨x, Graph.functional hl (hf x) (graph_mono (hs i) h)⟩
  let b := Equiv.ofBijective f hbij
  have eq {x y : P} (h : Graph s x y) : b x = y := Graph.functional hl (hf x) h
  exact ⟨b, fun x => eq (graph_shift (hf x)), fun i _ _ h => eq (graph_mono (hs i) h)⟩

private def aGen : G := PresentedGroup.of 0
private def bGen : G := PresentedGroup.of 1
private def cGen : G := bGen⁻¹ * aGen * bGen

private lemma c_conj : cPerm⁻¹ * aPerm * cPerm = aPerm * aPerm := by
  apply Equiv.ext
  intro x
  change cShift (-1) (aShift 1 (cShift 1 x)) = aShift 1 (aShift 1 x)
  apply Prod.ext
  · norm_num [cShift, aShift]; ring
  · simp [cShift, aShift]

private lemma b_conj (b : Equiv.Perm P) (hb : ∀ x, b (cPerm x) = aPerm (b x)) :
    b⁻¹ * aPerm * b = cPerm := by
  have h : b * cPerm = aPerm * b := Equiv.ext hb
  calc
    b⁻¹ * aPerm * b = b⁻¹ * (aPerm * b) := mul_assoc ..
    _ = cPerm := by rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

private def genPerm (b : Equiv.Perm P) (i : Fin 2) : Equiv.Perm P :=
  if i = 0 then aPerm else b

private def act (b : Equiv.Perm P) (hb : ∀ x, b (cPerm x) = aPerm (b x)) :
    G →* Equiv.Perm P :=
  PresentedGroup.toGroup (f := genPerm b) (by
    intro w hw
    have h : w = rel := Set.mem_singleton_iff.mp hw
    subst w
    simp only [rel, map_mul, map_inv, FreeGroup.lift_apply_of, genPerm,
      if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [b_conj b hb]
    have hc : aPerm⁻¹ * cPerm⁻¹ * aPerm * cPerm = aPerm := by
      calc
        _ = aPerm⁻¹ * (cPerm⁻¹ * aPerm * cPerm) := by group
        _ = aPerm := by rw [c_conj]; group
    rw [hc, inv_mul_cancel])

@[simp] private lemma act_a (b hb) : act b hb aGen = aPerm := by
  simp [act, aGen, genPerm]

@[simp] private lemma act_b (b hb) : act b hb bGen = b := by
  simp [act, bGen, genPerm, show (1 : Fin 2) ≠ 0 by decide]

@[simp] private lemma act_c (b hb) : act b hb cGen = cPerm := by
  simp only [cGen, map_mul, map_inv, act_a, act_b]
  exact b_conj b hb

private def word (n m : ℤ) : G := cGen ^ (-m) * bGen * aGen ^ n

private lemma word_action (b hb) (n m : ℤ) {x y : P}
    (h : b (aShift n x) = cShift m y) : act b hb (word n m) x = y := by
  simp only [word, map_mul, map_zpow, act_a, act_b, act_c, Equiv.Perm.mul_apply,
    aPerm_zpow, cPerm_zpow, h, cShift_add, neg_add_cancel]
  simp [cShift]

/- The word sends the origin to whichever of the two targets the new match selects. -/
private def Separates (p : Patch) (X : Subgroup G) : Prop :=
  ∃ n m : ℤ,
    (word n m ∈ X → Graph p.edges (aShift n origin) (cShift m other)) ∧
    (word n m ∉ X → Graph p.edges (aShift n origin) (cShift m origin))

private lemma Patch.separate (p : Patch) (X : Subgroup G) :
    ∃ q : Patch, p.edges ⊆ q.edges ∧ Separates q X := by
  obtain ⟨n, hn, -, -⟩ := freshC p origin other origin_ne
  obtain ⟨m, ho, ht, -⟩ := freshA p origin other origin_ne
  by_cases h : word n m ∈ X
  · exact ⟨p.insert _ _ hn ht, fun _ e => Or.inr e, n, m,
      fun _ => graph_edge (Or.inl rfl), fun hn => (hn h).elim⟩
  · exact ⟨p.insert _ _ hn ho, fun _ e => Or.inr e, n, m,
      fun hn => (h hn).elim, fun _ => graph_edge (Or.inl rfl)⟩

private def MovesPair (p : Patch) (x y u v : P) : Prop :=
  x ≠ y → u ≠ v → ∃ n m : ℤ,
    Graph p.edges (aShift n x) (cShift m u) ∧ Graph p.edges (aShift n y) (cShift m v)

private def Ready (p : Patch) (x y u v : P) (X : Subgroup G) : Prop :=
  (∃ z, Graph p.edges x z) ∧ (∃ z, Graph p.edges z x) ∧
  MovesPair p x y u v ∧ Separates p X

private lemma Patch.advance (p : Patch) (x y u v : P) (X : Subgroup G) :
    ∃ q : Patch, p.edges ⊆ q.edges ∧ Ready q x y u v X := by
  obtain ⟨p₁, h₁, z, hz⟩ := p.coverLeft x
  obtain ⟨p₂, h₂, w, hw⟩ := p₁.coverRight x
  have two : ∃ p₃ : Patch, p₂.edges ⊆ p₃.edges ∧ MovesPair p₃ x y u v := by
    by_cases h : x ≠ y ∧ u ≠ v
    · obtain ⟨p₃, h₃, ht⟩ := p₂.two h.1 h.2
      exact ⟨p₃, h₃, fun _ _ => ht⟩
    · exact ⟨p₂, Set.Subset.rfl, fun hxy huv => (h ⟨hxy, huv⟩).elim⟩
  obtain ⟨p₃, h₃, ht⟩ := two
  obtain ⟨q, hq, hs⟩ := p₃.separate X
  have h₂q := h₃.trans hq
  refine ⟨q, h₁.trans (h₂.trans h₂q), ⟨z, graph_mono (h₂.trans h₂q) hz⟩,
    ⟨w, graph_mono h₂q hw⟩, ?_, hs⟩
  intro hxy huv
  obtain ⟨n, m, hx, hy⟩ := ht hxy huv
  exact ⟨n, m, graph_mono hq hx, graph_mono hq hy⟩

private def stabilizer (ρ : G →* Equiv.Perm P) : Subgroup G where
  carrier := {g | ρ g origin = origin}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change ρ g origin = origin at hg
    change ρ h origin = origin at hh
    change ρ (g * h) origin = origin
    simp [Equiv.Perm.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    change ρ g origin = origin at hg
    change ρ g⁻¹ origin = origin
    rw [map_inv]
    change (ρ g).symm origin = origin
    exact (Equiv.symm_apply_eq _).2 hg.symm

/- If an overgroup moves the origin at all, two-transitivity makes its orbit
   of the origin the whole set, so the overgroup is the whole group. -/
private lemma stabilizer_maximal (ρ : G →* Equiv.Perm P)
    (ht : ∀ {x y u v : P}, x ≠ y → u ≠ v → ∃ g : G, ρ g x = u ∧ ρ g y = v)
    (X : Subgroup G) (hX : X ≠ ⊤) (hle : stabilizer ρ ≤ X) :
    X = stabilizer ρ := by
  classical
  by_contra hne
  have hn : ¬ X ≤ stabilizer ρ := fun h => hne (le_antisymm h hle)
  obtain ⟨g, hg⟩ := not_forall.mp (show ¬ ∀ g : G, g ∈ X → g ∈ stabilizer ρ from hn)
  obtain ⟨hg, hmove⟩ := Classical.not_imp.mp hg
  change ρ g origin ≠ origin at hmove
  apply hX
  apply top_unique
  intro k _
  by_cases hk : ρ k origin = origin
  · exact hle hk
  · obtain ⟨s, hs₁, hs₂⟩ := ht hmove.symm (fun e => hk e.symm)
    have hs : s ∈ X := hle hs₁
    have hsg : s * g ∈ X := X.mul_mem hs hg
    have hgk : (s * g)⁻¹ * k ∈ stabilizer ρ := by
      change ρ ((s * g)⁻¹ * k) origin = origin
      rw [map_mul, Equiv.Perm.mul_apply, map_inv]
      change (ρ (s * g)).symm (ρ k origin) = origin
      apply (Equiv.symm_apply_eq _).2
      simpa [Equiv.Perm.mul_apply] using hs₂.symm
    have hmem := X.mul_mem hsg (hle hgk)
    have hcancel : (s * g) * ((s * g)⁻¹ * k) = k := by group
    rwa [hcancel] at hmem

end Baumslag
end OMA

open OMA.Baumslag in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428267.main) := by
  rintro ⟨X, hX, hdom⟩
  obtain ⟨enum, hEnum⟩ := exists_surjective_nat (P × P × P × P)
  let step (i : ℕ) (p : Patch) :=
    p.advance (enum i).1 (enum i).2.1 (enum i).2.2.1 (enum i).2.2.2 (X i)
  let patches : ℕ → Patch := Nat.rec Patch.empty (fun i p => (step i p).choose)
  have hext (i : ℕ) : (patches i).edges ⊆ (patches (i+1)).edges :=
    (step i (patches i)).choose_spec.1
  have hready (i : ℕ) : Ready (patches (i+1))
      (enum i).1 (enum i).2.1 (enum i).2.2.1 (enum i).2.2.2 (X i) :=
    (step i (patches i)).choose_spec.2
  have hleft (x : P) : ∃ n y, Graph (patches n).edges x y := by
    obtain ⟨i, hi⟩ := hEnum (x, x, x, x)
    have h := hready i
    rw [hi] at h
    obtain ⟨y, hy⟩ := h.1
    exact ⟨i+1, y, hy⟩
  have hright (x : P) : ∃ n y, Graph (patches n).edges y x := by
    obtain ⟨i, hi⟩ := hEnum (x, x, x, x)
    have h := hready i
    rw [hi] at h
    obtain ⟨y, hy⟩ := h.2.1
    exact ⟨i+1, y, hy⟩
  obtain ⟨b, hb, hfit⟩ := realize patches hext hleft hright
  let ρ := act b hb
  have ht {x y u v : P} (hxy : x ≠ y) (huv : u ≠ v) :
      ∃ g : G, ρ g x = u ∧ ρ g y = v := by
    obtain ⟨i, hi⟩ := hEnum (x, y, u, v)
    have h := hready i
    rw [hi] at h
    obtain ⟨n, m, hn, hm⟩ := h.2.2.1 hxy huv
    exact ⟨word n m, word_action b hb n m (hfit (i+1) _ _ hn),
      word_action b hb n m (hfit (i+1) _ _ hm)⟩
  have hproper : stabilizer ρ ≠ ⊤ := by
    intro he
    have ha : aGen ∈ stabilizer ρ := he.symm ▸ Subgroup.mem_top aGen
    change act b hb aGen origin = origin at ha
    rw [act_a] at ha
    have hh := congrArg Prod.fst ha
    norm_num [aPerm, aShift, origin] at hh
  obtain ⟨i, hi⟩ := hdom (stabilizer ρ) hproper
  have eq := stabilizer_maximal ρ @ht (X i) (hX i) hi
  obtain ⟨n, m, hyes, hno⟩ := (hready i).2.2.2
  by_cases h : word n m ∈ X i
  · have hmem : word n m ∈ stabilizer ρ := eq ▸ h
    have hfix : ρ (word n m) origin = origin := hmem
    have hmove := word_action b hb n m (x := origin) (y := other) (hfit (i+1) _ _ (hyes h))
    exact origin_ne (hfix.symm.trans hmove)
  · have hfix := word_action b hb n m (x := origin) (y := origin) (hfit (i+1) _ _ (hno h))
    apply h
    rw [eq]
    exact hfix
