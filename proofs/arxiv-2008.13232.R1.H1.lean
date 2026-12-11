-- Credit: @longvvy
import OMAReductions.R_arxiv_2008_13232_R1
import Mathlib

namespace Arxiv200813232H1

open OMA.S_arxiv_2008_13232

/-! ### Part 1: `PrescribedShift [k, 1, 1, 1, 1, 1, k] 0` via `SymmetricRanks [1, 1, 1, 1, 1]` -/

def flip6 (i : Vertex [1, 1, 1, 1, 1]) : Vertex [1, 1, 1, 1, 1] :=
  ⟨5 - i.val, by change 5 - i.val < 6; have hi : i.val < 6 := i.isLt; omega⟩

lemma flip6_invol (i : Vertex [1, 1, 1, 1, 1]) : flip6 (flip6 i) = i := by
  ext; dsimp [flip6]; omega

lemma flip6_inj : Function.Injective flip6 := fun _ _ h => by
  have := congrArg flip6 h
  simpa [flip6_invol] using this

def dualMidIdeal (A : FenceIdeal [1, 1, 1, 1, 1]) : FenceIdeal [1, 1, 1, 1, 1] := by
  refine ⟨A.1ᶜ.image flip6, ?_⟩
  intro j x y
  dsimp only
  intro hs hx hy
  have hj5 : j.val < 5 := j.isLt
  have htake : ([1, 1, 1, 1, 1].take j.val).sum = j.val := by
    fin_cases j <;> rfl
  have hget : [1, 1, 1, 1, 1].get j = 1 := by
    fin_cases j <;> rfl
  rw [htake] at hs hx
  rw [hget] at hx
  have hxj : x.val = j.val := by omega
  have hyj : y.val = j.val + 1 := by omega
  have hmem : ∀ z : Vertex [1, 1, 1, 1, 1], z ∈ A.1ᶜ.image flip6 ↔ flip6 z ∉ A.1 := by
    intro z
    rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [flip6_invol]
      exact (Finset.mem_compl.mp hw)
    · intro hnot
      exact ⟨flip6 z, Finset.mem_compl.mpr hnot, flip6_invol z⟩
  have hA := A.2 ⟨4 - j.val, by simp; omega⟩ (flip6 y) (flip6 x)
  have htake' : ([1, 1, 1, 1, 1].take (4 - j.val)).sum = 4 - j.val := by
    fin_cases j <;> rfl
  have hget' : [1, 1, 1, 1, 1].get ⟨4 - j.val, by simp; omega⟩ = 1 := by
    fin_cases j <;> rfl
  dsimp only at hA
  rw [htake'] at hA
  rw [hget'] at hA
  have hfx : (flip6 y).val = 4 - j.val := by dsimp [flip6]; omega
  have hfy : (flip6 x).val = (4 - j.val) + 1 := by dsimp [flip6]; omega
  have hA' := hA (by omega) (by omega) (by omega)
  split_ifs with hjpar
  · intro hyin
    rw [hmem] at hyin ⊢
    intro hxin
    apply hyin
    have hpar' : (4 - j.val) % 2 = 0 := by omega
    simp only [hpar', ↓reduceIte] at hA'
    exact hA' hxin
  · intro hxin
    rw [hmem] at hxin ⊢
    intro hyin
    apply hxin
    have hpar' : (4 - j.val) % 2 = 1 := by omega
    simp only [hpar', Nat.one_ne_zero, ↓reduceIte] at hA'
    exact hA' hyin

lemma dualMidIdeal_invol (A : FenceIdeal [1, 1, 1, 1, 1]) :
    dualMidIdeal (dualMidIdeal A) = A := by
  ext z
  dsimp [dualMidIdeal]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Finset.mem_compl, Finset.mem_image] at hw
    by_contra hz
    exact hw ⟨flip6 w, Finset.mem_compl.mpr hz, flip6_invol w⟩
  · intro hz
    refine ⟨flip6 z, ?_, flip6_invol z⟩
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨u, hu, hu2⟩
    rw [Finset.mem_compl] at hu
    have := congrArg flip6 hu2
    rw [flip6_invol, flip6_invol] at this
    exact hu (by rw [this]; exact hz)

lemma card_dualMidIdeal (A : FenceIdeal [1, 1, 1, 1, 1]) :
    (dualMidIdeal A).1.card = 6 - A.1.card := by
  dsimp [dualMidIdeal]
  rw [Finset.card_image_of_injective _ flip6_inj, Finset.card_compl]
  have h6 : Fintype.card (Vertex [1, 1, 1, 1, 1]) = 6 := by decide
  rw [h6]

lemma symmetricRanks_mid : SymmetricRanks [1, 1, 1, 1, 1] := by
  dsimp [SymmetricRanks, rankCount]
  intro m hm
  refine Set.ncard_congr (fun A _ => dualMidIdeal A) ?_ ?_ ?_
  · intro A hA
    change (dualMidIdeal A).1.card = 6 - m
    rw [card_dualMidIdeal, show A.1.card = m from hA]
  · intro A B _ _ h
    have := congrArg dualMidIdeal h
    simpa [dualMidIdeal_invol] using this
  · intro B hB
    refine ⟨dualMidIdeal B, ?_, dualMidIdeal_invol B⟩
    change (dualMidIdeal B).1.card = m
    rw [card_dualMidIdeal, show B.1.card = 6 - m from hB]
    omega

lemma prescribedShift_seven (k : ℕ) (_hk : 1 ≤ k) :
    PrescribedShift [k, 1, 1, 1, 1, 1, k] 0 := by
  simp only [PrescribedShift, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.one_ne_zero,
    ↓reduceIte, Nat.reduceMod, List.headD_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.getD_some, gt_iff_lt, lt_self_iff_false, List.drop_succ_cons, List.drop_zero,
    List.dropLast]
  exact Or.inl ⟨symmetricRanks_mid, trivial⟩

/-! ### Part 2: Encoding `FenceIdeal [k, 1, 1, 1, 1, 1, k]` as `(a, mask, b)` -/

def maskBit (m i : ℕ) : Bool := (m / 2 ^ i) % 2 == 1

def maskCard (m : ℕ) : ℕ :=
  (if maskBit m 0 then 1 else 0) + (if maskBit m 1 then 1 else 0) +
  (if maskBit m 2 then 1 else 0) + (if maskBit m 3 then 1 else 0) +
  (if maskBit m 4 then 1 else 0) + (if maskBit m 5 then 1 else 0)

def isMidMask (m : ℕ) : Bool :=
  m < 64 &&
  (!maskBit m 0 || maskBit m 1) &&
  (!maskBit m 2 || maskBit m 1) &&
  (!maskBit m 2 || maskBit m 3) &&
  (!maskBit m 4 || maskBit m 3) &&
  (!maskBit m 4 || maskBit m 5)

def maskSub (m₁ m₂ : ℕ) : Bool :=
  (!maskBit m₁ 0 || maskBit m₂ 0) &&
  (!maskBit m₁ 1 || maskBit m₂ 1) &&
  (!maskBit m₁ 2 || maskBit m₂ 2) &&
  (!maskBit m₁ 3 || maskBit m₂ 3) &&
  (!maskBit m₁ 4 || maskBit m₂ 4) &&
  (!maskBit m₁ 5 || maskBit m₂ 5)

def ofMask (m : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 => maskBit m i.val = true

def toMask (M : Finset (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ M then 1 else 0) + (if (1 : Fin 6) ∈ M then 2 else 0) +
  (if (2 : Fin 6) ∈ M then 4 else 0) + (if (3 : Fin 6) ∈ M then 8 else 0) +
  (if (4 : Fin 6) ∈ M then 16 else 0) + (if (5 : Fin 6) ∈ M then 32 else 0)

lemma maskBit_toMask (M : Finset (Fin 6)) (i : Fin 6) :
    maskBit (toMask M) i.val = decide (i ∈ M) := by
  let b0 := decide ((0 : Fin 6) ∈ M)
  let b1 := decide ((1 : Fin 6) ∈ M)
  let b2 := decide ((2 : Fin 6) ∈ M)
  let b3 := decide ((3 : Fin 6) ∈ M)
  let b4 := decide ((4 : Fin 6) ∈ M)
  let b5 := decide ((5 : Fin 6) ∈ M)
  have hb0 : ((0 : Fin 6) ∈ M) ↔ b0 = true := by simp [b0]
  have hb1 : ((1 : Fin 6) ∈ M) ↔ b1 = true := by simp [b1]
  have hb2 : ((2 : Fin 6) ∈ M) ↔ b2 = true := by simp [b2]
  have hb3 : ((3 : Fin 6) ∈ M) ↔ b3 = true := by simp [b3]
  have hb4 : ((4 : Fin 6) ∈ M) ↔ b4 = true := by simp [b4]
  have hb5 : ((5 : Fin 6) ∈ M) ↔ b5 = true := by simp [b5]
  have hall : ∀ (x0 x1 x2 x3 x4 x5 : Bool) (j : Fin 6),
      maskBit ((if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) +
        (if x3 then 8 else 0) + (if x4 then 16 else 0) + (if x5 then 32 else 0)) j.val =
      (match j with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5) := by
    decide
  have heq : toMask M = (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) := by
    simp only [toMask, b0, b1, b2, b3, b4, b5, decide_eq_true_eq]
  rw [heq, hall]
  fin_cases i <;> rfl

lemma toMask_lt (M : Finset (Fin 6)) : toMask M < 64 := by
  dsimp [toMask]
  split_ifs <;> omega

lemma ofMask_toMask (M : Finset (Fin 6)) : ofMask (toMask M) = M := by
  ext i
  simp [ofMask, maskBit_toMask]

lemma toMask_ofMask {m : ℕ} (hm : m < 64) : toMask (ofMask m) = m := by
  have hall : ∀ n : Fin 64,
      (if maskBit n.val 0 then 1 else 0) + (if maskBit n.val 1 then 2 else 0) +
      (if maskBit n.val 2 then 4 else 0) + (if maskBit n.val 3 then 8 else 0) +
      (if maskBit n.val 4 then 16 else 0) + (if maskBit n.val 5 then 32 else 0) = n.val := by
    decide
  simpa [toMask, ofMask] using hall ⟨m, hm⟩

lemma maskCard_ofMask {m : ℕ} (hm : m < 64) : maskCard m = (ofMask m).card := by
  have hall : ∀ n : Fin 64,
      maskCard n.val = (Finset.univ.filter fun i : Fin 6 => maskBit n.val i.val = true).card := by
    intro n
    fin_cases n <;> decide
  exact hall ⟨m, hm⟩

lemma maskSub_iff {m₁ m₂ : ℕ} :
    maskSub m₁ m₂ = true ↔ ofMask m₁ ⊆ ofMask m₂ := by
  simp only [maskSub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Finset.subset_iff, ofMask, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i hi
    fin_cases i
    · exact h0.resolve_left (by simp [hi])
    · exact h1.resolve_left (by simp [hi])
    · exact h2.resolve_left (by simp [hi])
    · exact h3.resolve_left (by simp [hi])
    · exact h4.resolve_left (by simp [hi])
    · exact h5.resolve_left (by simp [hi])
  · intro h
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases hi : maskBit m₁ 0 = true; exact Or.inr (@h 0 hi); exact Or.inl (by simp [hi])
    · by_cases hi : maskBit m₁ 1 = true; exact Or.inr (@h 1 hi); exact Or.inl (by simp [hi])
    · by_cases hi : maskBit m₁ 2 = true; exact Or.inr (@h 2 hi); exact Or.inl (by simp [hi])
    · by_cases hi : maskBit m₁ 3 = true; exact Or.inr (@h 3 hi); exact Or.inl (by simp [hi])
    · by_cases hi : maskBit m₁ 4 = true; exact Or.inr (@h 4 hi); exact Or.inl (by simp [hi])
    · by_cases hi : maskBit m₁ 5 = true; exact Or.inr (@h 5 hi); exact Or.inl (by simp [hi])

lemma maskSub_refl (m : ℕ) : maskSub m m = true := by
  rw [maskSub_iff]

lemma maskSub_trans {m₁ m₂ m₃ : ℕ} (h12 : maskSub m₁ m₂ = true) (h23 : maskSub m₂ m₃ = true) :
    maskSub m₁ m₃ = true := by
  rw [maskSub_iff] at h12 h23 ⊢
  exact h12.trans h23

def validCode (k a m b : ℕ) : Bool :=
  isMidMask m && (a ≤ k) && (b ≤ k) &&
  (!maskBit m 0 || (a == k)) && (maskBit m 5 || (b == 0))

def codeSize (a m b : ℕ) : ℕ := a + maskCard m + b

def codeLe (u v : ℕ × ℕ × ℕ) : Bool :=
  (u.1 ≤ v.1) && maskSub u.2.1 v.2.1 && (u.2.2 ≤ v.2.2)

lemma codeLe_refl (u : ℕ × ℕ × ℕ) : codeLe u u = true := by
  simp [codeLe, maskSub_refl]

lemma codeLe_trans {u v w : ℕ × ℕ × ℕ} (huv : codeLe u v = true) (hvw : codeLe v w = true) :
    codeLe u w = true := by
  simp only [codeLe, Bool.and_eq_true, decide_eq_true_eq] at huv hvw ⊢
  exact ⟨⟨huv.1.1.trans hvw.1.1, maskSub_trans huv.1.2 hvw.1.2⟩, huv.2.trans hvw.2⟩

abbrev Code (k : ℕ) := {u : ℕ × ℕ × ℕ // validCode k u.1 u.2.1 u.2.2 = true}

lemma seven_sum (k : ℕ) : ([k, 1, 1, 1, 1, 1, k] : List ℕ).sum = 2 * k + 5 := by
  simp; ring

private lemma vertex_lt {k : ℕ} (x : Vertex [k, 1, 1, 1, 1, 1, k]) : x.val < 2 * k + 6 := by
  have hlt : ([k, 1, 1, 1, 1, 1, k] : List ℕ).sum + 1 = 2 * k + 6 := by rw [seven_sum]
  exact lt_of_lt_of_eq x.isLt hlt

def decodeSet {k : ℕ} (u : ℕ × ℕ × ℕ) : Finset (Vertex [k, 1, 1, 1, 1, 1, k]) :=
  Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
    x.val < u.1 ∨
    (k ≤ x.val ∧ x.val < k + 6 ∧ maskBit u.2.1 (x.val - k) = true) ∨
    (k + 6 ≤ x.val ∧ x.val < k + 6 + u.2.2)

lemma decodeSet_isIdeal {k : ℕ} {u : ℕ × ℕ × ℕ} (hu : validCode k u.1 u.2.1 u.2.2 = true) :
    IsFenceIdeal [k, 1, 1, 1, 1, 1, k] (decodeSet u) := by
  simp only [validCode, isMidMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at hu
  rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm64, h01⟩, h21⟩, h23⟩, h43⟩, h45⟩, ha⟩, hb⟩, h0a⟩, h5b⟩
  intro ⟨j, hj⟩ x y
  dsimp only
  intro hs hx hy
  dsimp only [List.length_cons, List.length_nil] at hj
  match j with
  | 0 =>
    simp only [List.take_zero, List.sum_nil, List.get_eq_getElem, List.getElem_cons_zero,
      Nat.zero_mod, ↓reduceIte] at hs hx ⊢
    intro hyin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyin ⊢
    rcases hyin with hy1 | ⟨hyk, -, hym⟩ | ⟨hyk6, -⟩
    · left; omega
    · have hyk' : y.val = k := by omega
      have hsub : y.val - k = 0 := by omega
      rw [hsub] at hym
      have haeq := h0a.resolve_left (by simp [hym])
      left; omega
    · omega
  | 1 =>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero, Nat.one_mod,
      Nat.one_ne_zero, ↓reduceIte] at hs hx ⊢
    intro hxin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxin ⊢
    right; left
    refine ⟨by omega, by omega, ?_⟩
    have hyk : y.val - k = 1 := by omega
    rw [hyk]
    rcases hxin with h1 | ⟨-, -, hm0⟩ | ⟨h3, -⟩
    · omega
    · rw [show x.val - k = 0 by omega] at hm0
      exact h01.resolve_left (by simp [hm0])
    · omega
  | 2 =>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero, Nat.mod_self,
      ↓reduceIte] at hs hx ⊢
    intro hyin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyin ⊢
    right; left
    refine ⟨by omega, by omega, ?_⟩
    have hxk : x.val - k = 1 := by omega
    have hyk : y.val - k = 2 := by omega
    rw [hxk]
    rcases hyin with h1 | ⟨-, -, hm2⟩ | ⟨h3, -⟩
    · omega
    · rw [hyk] at hm2
      exact h21.resolve_left (by simp [hm2])
    · omega
  | 3 =>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMod,
      Nat.one_ne_zero, ↓reduceIte] at hs hx ⊢
    intro hxin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxin ⊢
    right; left
    refine ⟨by omega, by omega, ?_⟩
    have hxk : x.val - k = 2 := by omega
    have hyk : y.val - k = 3 := by omega
    rw [hyk]
    rcases hxin with h1 | ⟨-, -, hm2⟩ | ⟨h3, -⟩
    · omega
    · rw [hxk] at hm2
      exact h23.resolve_left (by simp [hm2])
    · omega
  | 4 =>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMod,
      ↓reduceIte] at hs hx ⊢
    intro hyin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyin ⊢
    right; left
    refine ⟨by omega, by omega, ?_⟩
    have hxk : x.val - k = 3 := by omega
    have hyk : y.val - k = 4 := by omega
    rw [hxk]
    rcases hyin with h1 | ⟨-, -, hm4⟩ | ⟨h3, -⟩
    · omega
    · rw [hyk] at hm4
      exact h43.resolve_left (by simp [hm4])
    · omega
  | 5 =>
    simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero,
      List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceMod,
      Nat.one_ne_zero, ↓reduceIte] at hs hx ⊢
    intro hxin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hxin ⊢
    right; left
    refine ⟨by omega, by omega, ?_⟩
    have hxk : x.val - k = 4 := by omega
    have hyk : y.val - k = 5 := by omega
    rw [hyk]
    rcases hxin with h1 | ⟨-, -, hm4⟩ | ⟨h3, -⟩
    · omega
    · rw [hxk] at hm4
      exact h45.resolve_left (by simp [hm4])
    · omega
  | 6 =>
    have htake6 : ([k, 1, 1, 1, 1, 1, k].take 6).sum = k + 5 := by simp
    have hget6 : ∀ h : 6 < [k, 1, 1, 1, 1, 1, k].length, [k, 1, 1, 1, 1, 1, k].get ⟨6, h⟩ = k := fun _ => rfl
    simp only [show (6 : ℕ) % 2 = 0 from rfl, ↓reduceIte] at hs hx ⊢
    rw [htake6] at hs hx
    rw [hget6 hj] at hx
    intro hyin
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hyin ⊢
    rcases hyin with h1 | ⟨-, hyk6, -⟩ | ⟨hyk6, hyb⟩
    · omega
    · omega
    · by_cases hxk5 : x.val = k + 5
      · right; left
        refine ⟨by omega, by omega, ?_⟩
        rw [show x.val - k = 5 by omega]
        rcases h5b with hm5 | hb0
        · exact hm5
        · omega
      · right; right
        omega
  | j + 7 => exfalso; omega

def decodeIdeal {k : ℕ} (c : Code k) : FenceIdeal [k, 1, 1, 1, 1, 1, k] :=
  ⟨decodeSet c.1, decodeSet_isIdeal c.2⟩

def midFinset {k : ℕ} (A : Finset (Vertex [k, 1, 1, 1, 1, 1, k])) : Finset (Fin 6) :=
  Finset.univ.filter fun i : Fin 6 =>
    (⟨k + i.val, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A

def encodeCode {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k]) : ℕ × ℕ × ℕ :=
  let a := (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k).card
  let b := (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val).card
  (a, toMask (midFinset A.1), b)

private lemma fence_left_prefix {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k])
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k)
    (hjmem : (⟨j, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A.1) :
    (⟨i, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simpa using hjmem
  | succ d ih =>
    apply ih (by omega) (by omega)
    have hA := A.2 0 ⟨i + d, by rw [seven_sum]; omega⟩ ⟨i + d + 1, by rw [seven_sum]; omega⟩
    dsimp only at hA
    simp only [List.take_zero, List.sum_nil, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Nat.zero_mod, ↓reduceIte] at hA
    exact hA (Nat.zero_le _) (by omega) trivial hjmem

private lemma fence_right_prefix {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k])
    {i j : ℕ} (hi : k + 5 ≤ i) (hij : i ≤ j) (hj : j < 2 * k + 6)
    (hjmem : (⟨j, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A.1) :
    (⟨i, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simpa using hjmem
  | succ d ih =>
    apply ih (by omega) (by omega)
    have hA := A.2 6 ⟨i + d, by rw [seven_sum]; omega⟩ ⟨i + d + 1, by rw [seven_sum]; omega⟩
    have htake : ([k, 1, 1, 1, 1, 1, k].take 6).sum = k + 5 := by simp
    have hget : [k, 1, 1, 1, 1, 1, k].get (6 : Fin 7) = k := rfl
    dsimp only at hA
    rw [show (6 : Fin 7).val = 6 from rfl, htake, hget] at hA
    simp only [Nat.reduceMod, ↓reduceIte] at hA
    exact hA (by omega) (by omega) trivial hjmem

private lemma prefix_filter_card {n a : ℕ} (S : Finset (Fin n)) (ha : a ≤ n)
    (hdown : ∀ (i j : ℕ) (_ : i ≤ j) (hj : j < a), (⟨j, by omega⟩ : Fin n) ∈ S → (⟨i, by omega⟩ : Fin n) ∈ S) :
    (∀ x : Fin n, x.val < a → (x ∈ S ↔ x.val < (S.filter fun z => z.val < a).card)) := by
  let T := S.filter fun z : Fin n => z.val < a
  have hT_down : ∀ x y : Fin n, x.val ≤ y.val → y ∈ T → x ∈ T := by
    intro x y hxy hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨?_, lt_of_le_of_lt hxy hy.2⟩
    simpa using hdown x.val y.val hxy hy.2 hy.1
  have hcard_lt : ∀ m : ℕ, m ≤ n →
      (Finset.univ.filter fun z : Fin n => z.val < m).card = m := by
    intro m hm
    refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_ |>.trans (Finset.card_range m)
    · intro z hz; exact Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro y hy
      have hym := Finset.mem_range.mp hy
      exact ⟨⟨y, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym⟩, rfl⟩
  have hT_eq : T = Finset.univ.filter fun x : Fin n => x.val < T.card := by
    by_cases hfull : T.card = a
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfull]
      constructor
      · intro hx; exact (Finset.mem_filter.mp hx).2
      · intro hxa
        by_contra hnot
        let U := Finset.univ.filter fun z : Fin n => z.val < a
        have hsub : T ⊆ U.erase x := by
          intro z hz
          refine Finset.mem_erase.mpr ⟨fun hzx => hnot (hzx ▸ hz), ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        have hxU : x ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hxU, hcard_lt a ha] at hle
        omega
    · have hle : T.card < a := by
        have hsub : T ⊆ Finset.univ.filter fun z : Fin n => z.val < a :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have := (Finset.card_le_card hsub).trans_eq (hcard_lt a ha)
        omega
      let x0 : Fin n := ⟨T.card, by omega⟩
      have hx0_not : x0 ∉ T := by
        intro hx0
        have hsub : (Finset.univ.filter fun z : Fin n => z.val < T.card + 1) ⊆ T := by
          intro z hz
          have hzt := (Finset.mem_filter.mp hz).2
          exact hT_down z x0 (by dsimp [x0]; omega) hx0
        have := Finset.card_le_card hsub
        rw [hcard_lt (T.card + 1) (by omega)] at this
        omega
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hge
        have : x0.val ≤ x.val := by dsimp [x0]; omega
        exact hx0_not (hT_down x0 x this hx)
      · intro hx
        by_contra hnot
        have hsub : T ⊆ Finset.univ.filter fun z : Fin n => z.val < T.card := by
          intro z hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          have hzx : x.val ≤ z.val := by omega
          exact hnot (hT_down x z hzx hz)
        have hsub_ne : T ⊂ Finset.univ.filter fun z : Fin n => z.val < T.card :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnot (by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩
        have := Finset.card_lt_card hsub_ne
        rw [hcard_lt T.card (by omega)] at this
        omega
  intro x hxa
  have hxT : x ∈ T ↔ x ∈ S := by simp [T, hxa]
  rw [← hxT, hT_eq]
  simp [T]

private lemma suffix_filter_card {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k]) :
    ∀ x : Vertex [k, 1, 1, 1, 1, 1, k], k + 6 ≤ x.val →
      (x ∈ A.1 ↔ x.val < k + 6 + (A.1.filter fun z => k + 6 ≤ z.val).card) := by
  let S' : Finset (Fin k) := Finset.univ.filter fun y : Fin k =>
    (⟨k + 6 + y.val, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) ∈ A.1
  have hS'_down : ∀ y₁ y₂ : Fin k, y₁.val ≤ y₂.val → y₂ ∈ S' → y₁ ∈ S' := by
    intro y₁ y₂ hy hy2
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hy2 ⊢
    exact fence_right_prefix A (by omega) (by omega) (by omega) hy2
  have hS'_card : S'.card = (A.1.filter fun z => k + 6 ≤ z.val).card := by
    refine Finset.card_bij (fun y _ => ⟨k + 6 + y.val, by rw [seven_sum]; omega⟩) ?_ ?_ ?_
    · intro y hy
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hy, by omega⟩
    · intro y₁ _ y₂ _ h
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro z hz
      rw [Finset.mem_filter] at hz
      have hzk := vertex_lt z
      refine ⟨⟨z.val - (k + 6), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · convert hz.1 using 1; ext; dsimp; omega
      · ext; dsimp; omega
  have hpref : ∀ y : Fin k, y ∈ S' ↔ y.val < S'.card := by
    have h0 := prefix_filter_card S' le_rfl (fun i j hij hj hjmem => by
      have : (⟨i, by omega⟩ : Fin k).val ≤ (⟨j, hj⟩ : Fin k).val := hij
      exact hS'_down _ _ this hjmem)
    intro y
    have h1 := h0 y y.isLt
    rw [Finset.filter_true_of_mem (fun z _ => z.isLt)] at h1
    exact h1
  intro x hxk
  have hxk2 := vertex_lt x
  let y : Fin k := ⟨x.val - (k + 6), by omega⟩
  have hxy : (⟨k + 6 + y.val, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) = x := by
    ext; dsimp [y]; omega
  have hyS : y ∈ S' ↔ x ∈ A.1 := by
    simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, hxy]
  rw [← hyS, hpref y, hS'_card]
  dsimp [y]
  omega

lemma encodeCode_valid {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k]) :
    validCode k (encodeCode A).1 (encodeCode A).2.1 (encodeCode A).2.2 = true := by
  dsimp only [encodeCode]
  set M := midFinset A.1
  set a := (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k).card
  set b := (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val).card
  have ha_le : a ≤ k := by
    have hsub : (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k) ⊆
        Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k).card = k := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_ |>.trans (Finset.card_range k)
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro _ _ _ _ h; exact Fin.ext h
      · intro y hy; exact ⟨⟨y, by rw [seven_sum]; have := Finset.mem_range.mp hy; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hy⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans_eq hcard
  have hb_le : b ≤ k := by
    have hsub : (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val) ⊆
        Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hcard : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val).card = k := by
      refine Finset.card_bij (fun x _ => x.val - (k + 6)) ?_ ?_ ?_ |>.trans (Finset.card_range k)
      · intro x hx
        have hxk := (Finset.mem_filter.mp hx).2
        have hlt := vertex_lt x
        exact Finset.mem_range.mpr (by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        exact Fin.ext (by omega)
      · intro y hy
        have hyk := Finset.mem_range.mp hy
        exact ⟨⟨k + 6 + y, by rw [seven_sum]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    exact (Finset.card_le_card hsub).trans_eq hcard
  have hrel : ∀ (j : Fin 5), (j.val % 2 = 0 → (⟨j.val, by omega⟩ : Fin 6) ∈ M → (⟨j.val + 1, by omega⟩ : Fin 6) ∈ M) ∧
      (j.val % 2 = 1 → (⟨j.val + 1, by omega⟩ : Fin 6) ∈ M → (⟨j.val, by omega⟩ : Fin 6) ∈ M) := by
    intro j
    have htake : ([k, 1, 1, 1, 1, 1, k].take (j.val + 1)).sum = k + j.val := by
      rcases j with ⟨j, hj⟩
      interval_cases j <;> simp
    have hget : [k, 1, 1, 1, 1, 1, k].get ⟨j.val + 1, by simp; omega⟩ = 1 := by
      fin_cases j <;> rfl
    have hA := A.2 ⟨j.val + 1, by simp; omega⟩
      ⟨k + j.val, by rw [seven_sum]; omega⟩ ⟨k + j.val + 1, by rw [seven_sum]; omega⟩
    dsimp only at hA
    rw [htake, hget] at hA
    have hA' := hA le_rfl (by omega) rfl
    constructor
    · intro hp hjmem
      simp only [M, midFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem ⊢
      have hpar : (j.val + 1) % 2 = 1 := by omega
      simp only [hpar, Nat.one_ne_zero, ↓reduceIte] at hA'
      convert hA' hjmem using 1; ext; dsimp; omega
    · intro hp hjmem
      simp only [M, midFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hjmem ⊢
      have hpar : (j.val + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte] at hA'
      convert hA' (by convert hjmem using 1; ext; dsimp; omega) using 1
  have h01 := (hrel 0).1 rfl
  have h21 := (hrel 1).2 rfl
  have h23 := (hrel 2).1 rfl
  have h43 := (hrel 3).2 rfl
  have h45 := (hrel 4).1 rfl
  have h0a : (0 : Fin 6) ∈ M → a = k := by
    intro h0
    simp only [M, midFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, add_zero] at h0
    have hall : ∀ x : Vertex [k, 1, 1, 1, 1, 1, k], x.val < k → x ∈ A.1 := by
      intro x hx
      have := fence_left_prefix A (by omega : x.val ≤ k) le_rfl h0
      convert this
    have hsub : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k) =
        A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < k := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun hx => ⟨hall x hx, hx⟩, fun h => h.2⟩
    dsimp [a]
    rw [← hsub]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_ |>.trans (Finset.card_range k)
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro y hy; exact ⟨⟨y, by rw [seven_sum]; have := Finset.mem_range.mp hy; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hy⟩, rfl⟩
  have h5b : (5 : Fin 6) ∉ M → b = 0 := by
    intro h5
    simp only [M, midFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h5
    have hnone : ∀ x : Vertex [k, 1, 1, 1, 1, 1, k], k + 6 ≤ x.val → x ∉ A.1 := by
      intro x hx hxin
      have hlt := vertex_lt x
      exact h5 (fence_right_prefix A (by omega) (by omega) hlt (by convert hxin))
    have hempty : (A.1.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => k + 6 ≤ x.val) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨h1, h2⟩; exact hnone x h2 h1
    exact Finset.card_eq_zero.mpr hempty
  simp only [validCode, isMidMask, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq]
  simp only [show maskBit (toMask M) 0 = decide ((0 : Fin 6) ∈ M) from maskBit_toMask M 0,
    show maskBit (toMask M) 1 = decide ((1 : Fin 6) ∈ M) from maskBit_toMask M 1,
    show maskBit (toMask M) 2 = decide ((2 : Fin 6) ∈ M) from maskBit_toMask M 2,
    show maskBit (toMask M) 3 = decide ((3 : Fin 6) ∈ M) from maskBit_toMask M 3,
    show maskBit (toMask M) 4 = decide ((4 : Fin 6) ∈ M) from maskBit_toMask M 4,
    show maskBit (toMask M) 5 = decide ((5 : Fin 6) ∈ M) from maskBit_toMask M 5]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨toMask_lt M, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ha_le⟩, hb_le⟩, ?_⟩, ?_⟩
  · by_cases h : (0 : Fin 6) ∈ M; exact Or.inr (h01 h); exact Or.inl h
  · by_cases h : (2 : Fin 6) ∈ M; exact Or.inr (h21 h); exact Or.inl h
  · by_cases h : (2 : Fin 6) ∈ M; exact Or.inr (h23 h); exact Or.inl h
  · by_cases h : (4 : Fin 6) ∈ M; exact Or.inr (h43 h); exact Or.inl h
  · by_cases h : (4 : Fin 6) ∈ M; exact Or.inr (h45 h); exact Or.inl h
  · by_cases h : (0 : Fin 6) ∈ M; exact Or.inr (h0a h); exact Or.inl h
  · by_cases h : (5 : Fin 6) ∈ M; exact Or.inl h; exact Or.inr (h5b h)

def encodeIdeal {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k]) : Code k :=
  ⟨encodeCode A, encodeCode_valid A⟩

lemma decodeSet_encodeCode {k : ℕ} (A : FenceIdeal [k, 1, 1, 1, 1, 1, k]) :
    decodeSet (encodeCode A) = A.1 := by
  have hval := encodeCode_valid A
  simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩ := hval
  ext x
  have hlt := vertex_lt x
  rw [decodeSet, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  dsimp only [encodeCode] at ha hb ⊢
  by_cases hx1 : x.val < k
  · have hpref := prefix_filter_card A.1 (by rw [seven_sum]; omega : k ≤ ([k, 1, 1, 1, 1, 1, k] : List ℕ).sum + 1)
      (fun i j hij hj hjmem => fence_left_prefix A hij (by omega) hjmem) x hx1
    constructor
    · rintro (h | ⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hpref.mpr h
      · omega
      · omega
    · intro hxA; exact Or.inl (hpref.mp hxA)
  · by_cases hx2 : x.val < k + 6
    · have hk6 : x.val - k < 6 := by omega
      let i : Fin 6 := ⟨x.val - k, hk6⟩
      have hix : (⟨k + i.val, by rw [seven_sum]; omega⟩ : Vertex [k, 1, 1, 1, 1, 1, k]) = x := by
        ext; dsimp [i]; omega
      constructor
      · rintro (h | ⟨-, -, hm⟩ | ⟨h1, -⟩)
        · omega
        · rw [show x.val - k = i.val from rfl, maskBit_toMask] at hm
          simp only [decide_eq_true_eq, midFinset, Finset.mem_filter, Finset.mem_univ, true_and, hix] at hm
          exact hm
        · omega
      · intro hxA
        right; left
        refine ⟨by omega, hx2, ?_⟩
        rw [show x.val - k = i.val from rfl, maskBit_toMask]
        simp only [decide_eq_true_eq, midFinset, Finset.mem_filter, Finset.mem_univ, true_and, hix]
        exact hxA
    · have hsuf := suffix_filter_card A x (by omega)
      constructor
      · rintro (h | ⟨-, h2, -⟩ | ⟨-, h2⟩)
        · omega
        · omega
        · exact hsuf.mpr h2
      · intro hxA; exact Or.inr (Or.inr ⟨by omega, hsuf.mp hxA⟩)

lemma encodeCode_decodeSet {k : ℕ} {u : ℕ × ℕ × ℕ} (hu : validCode k u.1 u.2.1 u.2.2 = true) :
    encodeCode ⟨decodeSet u, decodeSet_isIdeal hu⟩ = u := by
  simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm64, -⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩
  have ha_eq : (decodeSet (k := k) u |>.filter fun x => x.val < k).card = u.1 := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_ |>.trans (Finset.card_range u.1)
    · intro x hx
      rw [Finset.mem_filter] at hx
      simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx.1 with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Finset.mem_range.mpr h1
      · omega
      · omega
    · intro _ _ _ _ h; exact Fin.ext h
    · intro y hy
      have hyu := Finset.mem_range.mp hy
      refine ⟨⟨y, by rw [seven_sum]; omega⟩, Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩, rfl⟩
      simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inl hyu
  have hb_eq : (decodeSet (k := k) u |>.filter fun x => k + 6 ≤ x.val).card = u.2.2 := by
    refine Finset.card_bij (fun x _ => x.val - (k + 6)) ?_ ?_ ?_ |>.trans (Finset.card_range u.2.2)
    · intro x hx
      rw [Finset.mem_filter] at hx
      simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx.1 with h1 | ⟨-, h2, -⟩ | ⟨-, h2⟩
      · omega
      · omega
      · exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro y hy
      have hyu := Finset.mem_range.mp hy
      refine ⟨⟨k + 6 + y, by rw [seven_sum]; omega⟩, Finset.mem_filter.mpr ⟨?_, by dsimp; omega⟩, by dsimp; omega⟩
      simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hM_eq : midFinset (decodeSet (k := k) u) = ofMask u.2.1 := by
    ext i
    simp only [midFinset, Finset.mem_filter, Finset.mem_univ, true_and, decodeSet, ofMask]
    constructor
    · rintro (h1 | ⟨-, -, hm⟩ | ⟨h1, -⟩)
      · omega
      · simpa using hm
      · omega
    · intro hi
      right; left
      refine ⟨by omega, by omega, ?_⟩
      simpa using hi
  dsimp only [encodeCode]
  rw [ha_eq, hb_eq, hM_eq, toMask_ofMask hm64]

lemma card_decodeSet {k : ℕ} {u : ℕ × ℕ × ℕ} (hu : validCode k u.1 u.2.1 u.2.2 = true) :
    (decodeSet (k := k) u).card = codeSize u.1 u.2.1 u.2.2 := by
  simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hu
  rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm64, -⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩
  have hpart : decodeSet (k := k) u =
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < u.1) ∪
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
        k ≤ x.val ∧ x.val < k + 6 ∧ maskBit u.2.1 (x.val - k) = true) ∪
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
        k + 6 ≤ x.val ∧ x.val < k + 6 + u.2.2) := by
    ext x; simp only [decodeSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hd1 : Disjoint
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < u.1)
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
        k ≤ x.val ∧ x.val < k + 6 ∧ maskBit u.2.1 (x.val - k) = true) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint
      ((Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < u.1) ∪
       (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
        k ≤ x.val ∧ x.val < k + 6 ∧ maskBit u.2.1 (x.val - k) = true))
      (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
        k + 6 ≤ x.val ∧ x.val < k + 6 + u.2.2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hc1 : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] => x.val < u.1).card = u.1 := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_ |>.trans (Finset.card_range u.1)
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro _ _ _ _ h; exact Fin.ext h
    · intro y hy; exact ⟨⟨y, by rw [seven_sum]; have := Finset.mem_range.mp hy; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hy⟩, rfl⟩
  have hc2 : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
      k ≤ x.val ∧ x.val < k + 6 ∧ maskBit u.2.1 (x.val - k) = true).card = maskCard u.2.1 := by
    rw [maskCard_ofMask hm64]
    refine Finset.card_bij (fun x hx => ⟨x.val - k, by have := (Finset.mem_filter.mp hx).2; omega⟩) ?_ ?_ ?_
    · intro x hx
      have h2 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.2⟩
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i hi
      rw [ofMask, Finset.mem_filter] at hi
      refine ⟨⟨k + i.val, by rw [seven_sum]; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, by simpa using hi.2⟩,
        Fin.ext (by dsimp; omega)⟩
  have hc3 : (Finset.univ.filter fun x : Vertex [k, 1, 1, 1, 1, 1, k] =>
      k + 6 ≤ x.val ∧ x.val < k + 6 + u.2.2).card = u.2.2 := by
    refine Finset.card_bij (fun x _ => x.val - (k + 6)) ?_ ?_ ?_ |>.trans (Finset.card_range u.2.2)
    · intro x hx; have := (Finset.mem_filter.mp hx).2; exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := (Finset.mem_filter.mp hx₁).2
      have h2 := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro y hy; exact ⟨⟨k + 6 + y, by rw [seven_sum]; have := Finset.mem_range.mp hy; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; have := Finset.mem_range.mp hy; omega⟩,
        by dsimp; omega⟩
  rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hc1, hc2, hc3]
  rfl

lemma decodeSet_subset_iff {k : ℕ} {u v : ℕ × ℕ × ℕ}
    (hu : validCode k u.1 u.2.1 u.2.2 = true) (hv : validCode k v.1 v.2.1 v.2.2 = true) :
    decodeSet (k := k) u ⊆ decodeSet (k := k) v ↔ codeLe u v = true := by
  simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hu hv
  rcases hu with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hum64, -⟩, -⟩, -⟩, -⟩, -⟩, hua⟩, hub⟩, -⟩, -⟩
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hvm64, -⟩, -⟩, -⟩, -⟩, -⟩, hva⟩, hvb⟩, -⟩, -⟩
  simp only [codeLe, Bool.and_eq_true, decide_eq_true_eq, maskSub_iff, ofMask]
  constructor
  · intro hsub
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_contra hgt
      have hv_lt : v.1 < u.1 := by omega
      let x : Vertex [k, 1, 1, 1, 1, 1, k] := ⟨v.1, by rw [seven_sum]; omega⟩
      have hx1 : x ∈ decodeSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp [x]; omega)⟩
      have hx2 := Finset.mem_filter.mp (hsub hx1)
      rcases hx2.2 with h | ⟨h, -⟩ | ⟨h, -⟩ <;> dsimp [x] at h <;> omega
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      let x : Vertex [k, 1, 1, 1, 1, 1, k] := ⟨k + i.val, by rw [seven_sum]; omega⟩
      have hx1 : x ∈ decodeSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inl ⟨by dsimp [x]; omega, by dsimp [x]; omega, by simpa [x] using hi.2⟩)⟩
      have hx2 := Finset.mem_filter.mp (hsub hx1)
      rcases hx2.2 with h | ⟨-, -, hm⟩ | ⟨h, -⟩
      · dsimp [x] at h; omega
      · exact ⟨Finset.mem_univ _, by simpa [x] using hm⟩
      · dsimp [x] at h; omega
    · by_contra hgt
      have hv_lt : v.2.2 < u.2.2 := by omega
      let x : Vertex [k, 1, 1, 1, 1, 1, k] := ⟨k + 6 + v.2.2, by rw [seven_sum]; omega⟩
      have hx1 : x ∈ decodeSet u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨by dsimp [x]; omega, by dsimp [x]; omega⟩)⟩
      have hx2 := Finset.mem_filter.mp (hsub hx1)
      rcases hx2.2 with h | ⟨-, h, -⟩ | ⟨-, h⟩ <;> dsimp [x] at h <;> omega
  · rintro ⟨⟨ha, hm⟩, hb⟩ x hx
    simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl (by omega)
    · right; left
      refine ⟨h1, h2, ?_⟩
      have hi : (⟨x.val - k, by omega⟩ : Fin 6) ∈ Finset.univ.filter fun i : Fin 6 => maskBit u.2.1 i.val = true :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      exact (Finset.mem_filter.mp (hm hi)).2
    · exact Or.inr (Or.inr ⟨h1, by omega⟩)

/-! ### Part 3: Chain Decomposition Infrastructure on `Code k` -/

structure ChainData (k : ℕ) where
  c : ℕ
  label : Code k → Fin c
  lo : Fin c → ℕ
  hi : Fin c → ℕ
  hchain : ∀ x y : Code k, label x = label y →
    codeSize x.1.1 x.1.2.1 x.1.2.2 ≤ codeSize y.1.1 y.1.2.1 y.1.2.2 →
    codeLe x.1 y.1 = true
  hlohi : ∀ i : Fin c, lo i ≤ hi i ∧ lo i + hi i = 2 * k + 6 ∧
    ∀ m : ℕ, (lo i ≤ m ∧ m ≤ hi i) ↔ ∃ x : Code k, label x = i ∧ codeSize x.1.1 x.1.2.1 x.1.2.2 = m

lemma hasCenteredChains_of_chainData {k : ℕ} (hk : 1 ≤ k) (D : ChainData k) :
    HasCenteredChains [k, 1, 1, 1, 1, 1, k] := by
  refine ⟨0, D.c, fun A => D.label (encodeIdeal A), D.lo, D.hi,
    prescribedShift_seven k hk, ?_, ?_⟩
  · intro A B hlab hcard
    have h1 := decodeSet_encodeCode A
    have h2 := decodeSet_encodeCode B
    change decodeSet (encodeIdeal A).1 = A.1 at h1
    change decodeSet (encodeIdeal B).1 = B.1 at h2
    rw [← h1, ← h2]
    rw [← h1, card_decodeSet (encodeIdeal A).2] at hcard
    rw [← h2, card_decodeSet (encodeIdeal B).2] at hcard
    rw [decodeSet_subset_iff (encodeIdeal A).2 (encodeIdeal B).2]
    exact D.hchain (encodeIdeal A) (encodeIdeal B) hlab hcard
  · intro i
    obtain ⟨hlo, hsum, hiff⟩ := D.hlohi i
    refine ⟨hlo, Or.inl ?_, ?_⟩
    · rw [seven_sum]
      omega
    · intro m
      rw [hiff m]
      constructor
      · rintro ⟨x, rfl, hsz⟩
        refine ⟨decodeIdeal x, ?_, ?_⟩
        · exact congrArg D.label (Subtype.ext (encodeCode_decodeSet x.2))
        · dsimp [decodeIdeal]
          rw [card_decodeSet x.2, hsz]
      · rintro ⟨A, rfl, hcard⟩
        refine ⟨encodeIdeal A, rfl, ?_⟩
        have h1 := decodeSet_encodeCode A
        change decodeSet (encodeIdeal A).1 = A.1 at h1
        rw [← h1, card_decodeSet (encodeIdeal A).2] at hcard
        exact hcard

/-! ### Part 4: Finite Chain Checker for `k = 1` and Boundary Extensions `B(2)`, `B(3)` -/

def findChainIdx (chains : List (List (ℕ × ℕ × ℕ))) (u : ℕ × ℕ × ℕ) : ℕ :=
  chains.findIdx fun ch => ch.contains u

lemma findChainIdx_lt {chains : List (List (ℕ × ℕ × ℕ))} {u : ℕ × ℕ × ℕ}
    (hmem : ∃ ch ∈ chains, u ∈ ch) : findChainIdx chains u < chains.length := by
  rw [findChainIdx, List.findIdx_lt_length]
  rcases hmem with ⟨ch, hch, hu⟩
  exact ⟨ch, hch, List.contains_iff_mem.mpr hu⟩

lemma mem_getElem_findChainIdx {chains : List (List (ℕ × ℕ × ℕ))} {u : ℕ × ℕ × ℕ}
    (hmem : ∃ ch ∈ chains, u ∈ ch) :
    u ∈ chains[findChainIdx chains u]'(findChainIdx_lt hmem) := by
  have hspec := List.findIdx_getElem (w := findChainIdx_lt hmem)
  exact List.contains_iff_mem.mp hspec

lemma findChainIdx_eq_of_mem {chains : List (List (ℕ × ℕ × ℕ))} (hnodup : chains.flatten.Nodup)
    {i : ℕ} (hi : i < chains.length) {u : ℕ × ℕ × ℕ} (hu : u ∈ chains[i]) :
    findChainIdx chains u = i := by
  have hmem : ∃ ch ∈ chains, u ∈ ch := ⟨chains[i], List.getElem_mem hi, hu⟩
  let j := findChainIdx chains u
  have hj : j < chains.length := findChainIdx_lt hmem
  have hju : u ∈ chains[j] := mem_getElem_findChainIdx hmem
  by_contra hne
  have hdup : ¬ chains.flatten.Nodup := by
    have hsplit : ∀ (L : List (List (ℕ × ℕ × ℕ))) (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i ≠ j → u ∈ L[i] → u ∈ L[j] → ¬ L.flatten.Nodup := by
      intro L
      induction L with
      | nil => intro _ _ hi; simp at hi
      | cons c cs ih =>
        intro i j hi hj hne hui huj hnd
        rw [List.flatten_cons, List.nodup_append] at hnd
        rcases i with _ | i <;> rcases j with _ | j
        · exact hne rfl
        · exact hnd.2.2 u hui u (List.mem_flatten.mpr ⟨cs[j]'(by simp at hj; omega), List.getElem_mem _, huj⟩) rfl
        · exact hnd.2.2 u huj u (List.mem_flatten.mpr ⟨cs[i]'(by simp at hi; omega), List.getElem_mem _, hui⟩) rfl
        · exact ih i j (by simp at hi; omega) (by simp at hj; omega) (by omega) hui huj hnd.2.1
    exact hsplit chains i j hi hj (fun h => hne h.symm) hu hju
  exact hdup hnodup

def chainOk (k : ℕ) (isBdy : Bool) (ch : List (ℕ × ℕ × ℕ)) : Bool :=
  match ch with
  | [] => false
  | u0 :: rest =>
    let lo := codeSize u0.1 u0.2.1 u0.2.2
    let hi := lo + rest.length
    (lo + hi == 2 * k + 6) &&
    (List.range ch.length).all fun t =>
      match ch[t]? with
      | none => false
      | some u =>
        validCode k u.1 u.2.1 u.2.2 &&
        (!isBdy || u.1 == 0 || u.2.2 == k) &&
        (codeSize u.1 u.2.1 u.2.2 == lo + t) &&
        match ch[t + 1]? with
        | none => true
        | some v => codeLe u v

def checkAllBdy (k : ℕ) (isBdy : Bool) (chains : List (List (ℕ × ℕ × ℕ))) : Bool :=
  chains.flatten.Nodup &&
  (chains.all (chainOk k isBdy)) &&
  ((List.range (k + 1)).all fun a =>
    (List.range 64).all fun m =>
      (List.range (k + 1)).all fun b =>
        !(validCode k a m b && (!isBdy || a == 0 || b == k)) ||
          chains.any fun ch => ch.contains (a, m, b))

lemma chain_mono_of_step {ch : List (ℕ × ℕ × ℕ)}
    (hstep : ∀ t (ht : t + 1 < ch.length), codeLe (ch[t]'(by omega)) (ch[t + 1]'ht) = true)
    {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ < ch.length) :
    codeLe (ch[t₁]'(by omega)) (ch[t₂]'h2) = true := by
  suffices h : ∀ d : ℕ, ∀ (hd : t₁ + d < ch.length), codeLe (ch[t₁]'(by omega)) (ch[t₁ + d]'hd) = true by
    have hsub : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le h12
    simpa only [hsub] using h (t₂ - t₁) (by omega)
  intro d
  induction d with
  | zero => intro _; simpa using codeLe_refl _
  | succ d ih =>
    intro hd
    exact codeLe_trans (ih (by omega)) (hstep (t₁ + d) hd)

structure BdyData (kp : ℕ) where
  c : ℕ
  label : {u : Code kp // u.1.1 = 0 ∨ u.1.2.2 = kp} → Fin c
  lo : Fin c → ℕ
  hi : Fin c → ℕ
  hchain : ∀ x y : {u : Code kp // u.1.1 = 0 ∨ u.1.2.2 = kp},
    label x = label y →
    codeSize x.1.1.1 x.1.1.2.1 x.1.1.2.2 ≤ codeSize y.1.1.1 y.1.1.2.1 y.1.1.2.2 →
    codeLe x.1.1 y.1.1 = true
  hlohi : ∀ i : Fin c, lo i ≤ hi i ∧ lo i + hi i = 2 * kp + 6 ∧
    ∀ m : ℕ, (lo i ≤ m ∧ m ≤ hi i) ↔
      ∃ x : {u : Code kp // u.1.1 = 0 ∨ u.1.2.2 = kp},
        label x = i ∧ codeSize x.1.1.1 x.1.1.2.1 x.1.1.2.2 = m

lemma chainOk_props {k : ℕ} {isBdy : Bool} {ch : List (ℕ × ℕ × ℕ)}
    (hok : chainOk k isBdy ch = true) :
    ∃ (hne : 0 < ch.length),
      let lo := codeSize (ch[0]'hne).1 (ch[0]'hne).2.1 (ch[0]'hne).2.2
      let hi := lo + (ch.length - 1)
      lo ≤ hi ∧ lo + hi = 2 * k + 6 ∧
      (∀ (t : ℕ) (ht : t < ch.length),
        validCode k (ch[t]'ht).1 (ch[t]'ht).2.1 (ch[t]'ht).2.2 = true ∧
        (isBdy = true → (ch[t]'ht).1 = 0 ∨ (ch[t]'ht).2.2 = k) ∧
        codeSize (ch[t]'ht).1 (ch[t]'ht).2.1 (ch[t]'ht).2.2 = lo + t) ∧
      (∀ (t : ℕ) (ht : t + 1 < ch.length), codeLe (ch[t]'(by omega)) (ch[t + 1]'ht) = true) := by
  cases ch with
  | nil => simp [chainOk] at hok
  | cons u0 rest =>
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.length_cons] at hok
    rcases hok with ⟨hsum, hall⟩
    refine ⟨Nat.zero_lt_succ _, ?_, ?_, ?_, ?_⟩
    · dsimp; omega
    · simpa using hsum
    · intro t ht
      have ht_len : t < rest.length + 1 := by simpa [List.length_cons] using ht
      have ht' := hall t ht_len
      rw [List.getElem?_eq_getElem ht] at ht'
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ht'
      refine ⟨ht'.1.1.1, fun hb => ?_, ht'.1.2⟩
      rcases ht'.1.1.2 with (hbf | ha0) | hbk
      · simp [hb] at hbf
      · exact Or.inl ha0
      · exact Or.inr hbk
    · intro t ht
      have ht_len : t < rest.length + 1 := by simp only [List.length_cons] at ht; omega
      have ht' := hall t ht_len
      rw [List.getElem?_eq_getElem (by simp only [List.length_cons] at ht ⊢; omega : t < (u0 :: rest).length),
          List.getElem?_eq_getElem ht] at ht'
      simp only [Bool.and_eq_true] at ht'
      exact ht'.2

def chainData_of_checkAll {k : ℕ} (chains : List (List (ℕ × ℕ × ℕ)))
    (hok : checkAllBdy k false chains = true) : ChainData k := by
  simp only [checkAllBdy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true,
    Bool.not_false, Bool.true_or, Bool.and_true] at hok
  rcases hok with ⟨⟨hnodup, hchok⟩, hcov⟩
  have hcov' : ∀ x : Code k, ∃ ch ∈ chains, x.1 ∈ ch := by
    intro ⟨⟨a, m, b⟩, hx⟩
    have hval := hx
    simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm64, -⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩ := hval
    rcases hcov a (by omega) m hm64 b (by omega) with hfalse | ⟨ch, hch, hmem⟩
    · simp [hx] at hfalse
    · exact ⟨ch, hch, List.contains_iff_mem.mp hmem⟩
  let lo : Fin chains.length → ℕ := fun i =>
    let ch := chains[i.val]
    have hne : 0 < ch.length := (chainOk_props (hchok ch (List.getElem_mem i.isLt))).1
    codeSize (ch[0]'hne).1 (ch[0]'hne).2.1 (ch[0]'hne).2.2
  let hi : Fin chains.length → ℕ := fun i =>
    lo i + (chains[i.val].length - 1)
  refine ⟨chains.length, fun x => ⟨findChainIdx chains x.1, findChainIdx_lt (hcov' x)⟩, lo, hi, ?_, ?_⟩
  · intro x y hlab hsz
    have hx_mem : x.1 ∈ chains[findChainIdx chains x.1]'(findChainIdx_lt (hcov' x)) :=
      mem_getElem_findChainIdx (hcov' x)
    have hy_idx : findChainIdx chains y.1 = findChainIdx chains x.1 :=
      (Fin.ext_iff.mp hlab).symm
    let i := findChainIdx chains x.1
    have hi_lt : i < chains.length := findChainIdx_lt (hcov' x)
    let ch := chains[i]
    have hprops := chainOk_props (hchok ch (List.getElem_mem hi_lt))
    have hy_mem : y.1 ∈ ch := by
      simpa only [ch, i, hy_idx] using mem_getElem_findChainIdx (hcov' y)
    obtain ⟨tx, htx, hx_eq⟩ := List.mem_iff_getElem.mp hx_mem
    obtain ⟨ty, hty, hy_eq⟩ := List.mem_iff_getElem.mp hy_mem
    have hsz_x := (hprops.2.2.2.1 tx htx).2.2
    have hsz_y := (hprops.2.2.2.1 ty hty).2.2
    rw [hx_eq] at hsz_x
    rw [hy_eq] at hsz_y
    have htxy : tx ≤ ty := by omega
    rw [← hx_eq, ← hy_eq]
    exact chain_mono_of_step hprops.2.2.2.2 htxy hty
  · intro i
    have hprops := chainOk_props (hchok chains[i.val] (List.getElem_mem i.isLt))
    refine ⟨hprops.2.1, hprops.2.2.1, fun m => ?_⟩
    constructor
    · rintro ⟨hm1, hm2⟩
      let t := m - lo i
      have ht : t < chains[i.val].length := by
        dsimp [t, hi] at hm1 hm2 ⊢
        have := hprops.1
        omega
      let u := chains[i.val][t]'ht
      have hup := hprops.2.2.2.1 t ht
      refine ⟨⟨u, hup.1⟩, ?_, ?_⟩
      · ext
        exact findChainIdx_eq_of_mem hnodup i.isLt (List.getElem_mem ht)
      · have hsz_u : codeSize u.1 u.2.1 u.2.2 = lo i + t := hup.2.2
        rw [hsz_u]
        exact Nat.add_sub_of_le hm1
    · rintro ⟨x, rfl, hsz⟩
      have hx_mem : x.1 ∈ chains[findChainIdx chains x.1]'(findChainIdx_lt (hcov' x)) :=
        mem_getElem_findChainIdx (hcov' x)
      obtain ⟨tx, htx, hx_eq⟩ := List.mem_iff_getElem.mp hx_mem
      have hup := hprops.2.2.2.1 tx htx
      rw [hx_eq] at hup
      have hsz_eq : m = lo ⟨findChainIdx chains x.1, findChainIdx_lt (hcov' x)⟩ + tx := by
        rw [← hsz, hup.2.2]
      dsimp [hi]
      exact ⟨by omega, by omega⟩

def bdyData_of_checkAll {kp : ℕ} (chains : List (List (ℕ × ℕ × ℕ)))
    (hok : checkAllBdy kp true chains = true) : BdyData kp := by
  simp only [checkAllBdy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true] at hok
  rcases hok with ⟨⟨hnodup, hchok⟩, hcov⟩
  have hcov' : ∀ x : {u : Code kp // u.1.1 = 0 ∨ u.1.2.2 = kp}, ∃ ch ∈ chains, x.1.1 ∈ ch := by
    intro ⟨⟨⟨a, m, b⟩, hx⟩, hbdy⟩
    have hval := hx
    simp only [validCode, isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm64, -⟩, -⟩, -⟩, -⟩, -⟩, ha⟩, hb⟩, -⟩, -⟩ := hval
    rcases hcov a (by omega) m hm64 b (by omega) with hfalse | ⟨ch, hch, hmem⟩
    · simp only [hx, Bool.true_and] at hfalse
      dsimp only at hbdy
      rcases hbdy with h0 | hk
      · simp [h0] at hfalse
      · simp [hk] at hfalse
    · exact ⟨ch, hch, List.contains_iff_mem.mp hmem⟩
  let lo : Fin chains.length → ℕ := fun i =>
    let ch := chains[i.val]
    have hne : 0 < ch.length := (chainOk_props (hchok ch (List.getElem_mem i.isLt))).1
    codeSize (ch[0]'hne).1 (ch[0]'hne).2.1 (ch[0]'hne).2.2
  let hi : Fin chains.length → ℕ := fun i =>
    lo i + (chains[i.val].length - 1)
  refine ⟨chains.length, fun x => ⟨findChainIdx chains x.1.1, findChainIdx_lt (hcov' x)⟩, lo, hi, ?_, ?_⟩
  · intro x y hlab hsz
    have hx_mem := mem_getElem_findChainIdx (hcov' x)
    have hy_idx : findChainIdx chains y.1.1 = findChainIdx chains x.1.1 :=
      (Fin.ext_iff.mp hlab).symm
    let i := findChainIdx chains x.1.1
    have hi_lt : i < chains.length := findChainIdx_lt (hcov' x)
    let ch := chains[i]
    have hprops := chainOk_props (hchok ch (List.getElem_mem hi_lt))
    have hy_mem : y.1.1 ∈ ch := by
      simpa only [ch, i, hy_idx] using mem_getElem_findChainIdx (hcov' y)
    obtain ⟨tx, htx, hx_eq⟩ := List.mem_iff_getElem.mp hx_mem
    obtain ⟨ty, hty, hy_eq⟩ := List.mem_iff_getElem.mp hy_mem
    have hsz_x := (hprops.2.2.2.1 tx htx).2.2
    have hsz_y := (hprops.2.2.2.1 ty hty).2.2
    rw [hx_eq] at hsz_x
    rw [hy_eq] at hsz_y
    have htxy : tx ≤ ty := by omega
    rw [← hx_eq, ← hy_eq]
    exact chain_mono_of_step hprops.2.2.2.2 htxy hty
  · intro i
    have hprops := chainOk_props (hchok chains[i.val] (List.getElem_mem i.isLt))
    refine ⟨hprops.2.1, hprops.2.2.1, fun m => ?_⟩
    constructor
    · rintro ⟨hm1, hm2⟩
      let t := m - lo i
      have ht : t < chains[i.val].length := by
        dsimp [t, hi] at hm1 hm2 ⊢
        have := hprops.1
        omega
      let u := chains[i.val][t]'ht
      have hup := hprops.2.2.2.1 t ht
      refine ⟨⟨⟨u, hup.1⟩, hup.2.1 rfl⟩, ?_, ?_⟩
      · ext
        exact findChainIdx_eq_of_mem hnodup i.isLt (List.getElem_mem ht)
      · have hsz_u : codeSize u.1 u.2.1 u.2.2 = lo i + t := hup.2.2
        rw [hsz_u]
        exact Nat.add_sub_of_le hm1
    · rintro ⟨x, rfl, hsz⟩
      have hx_mem := mem_getElem_findChainIdx (hcov' x)
      obtain ⟨tx, htx, hx_eq⟩ := List.mem_iff_getElem.mp hx_mem
      have hup := hprops.2.2.2.1 tx htx
      rw [hx_eq] at hup
      have hsz_eq : m = lo ⟨findChainIdx chains x.1.1, findChainIdx_lt (hcov' x)⟩ + tx := by
        rw [← hsz, hup.2.2]
      dsimp [hi]
      exact ⟨by omega, by omega⟩

def extendChainData {k : ℕ} (D : ChainData k) (B : BdyData (k + 1)) : ChainData (k + 1) := by
  let label : Code (k + 1) → Fin (D.c + B.c) := fun u =>
    if hb : u.1.1 = 0 ∨ u.1.2.2 = k + 1 then
      Fin.natAdd D.c (B.label ⟨u, hb⟩)
    else
      have hu : validCode k (u.1.1 - 1) u.1.2.1 u.1.2.2 = true := by
        have hv := u.2
        simp only [validCode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, beq_iff_eq] at hv hb ⊢
        push Not at hb
        refine ⟨⟨⟨⟨hv.1.1.1.1, by omega⟩, by omega⟩, ?_⟩, hv.2⟩
        rcases hv.1.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      Fin.castAdd B.c (D.label ⟨(u.1.1 - 1, u.1.2.1, u.1.2.2), hu⟩)
  let lo : Fin (D.c + B.c) → ℕ := Fin.addCases (fun i => D.lo i + 1) B.lo
  let hi : Fin (D.c + B.c) → ℕ := Fin.addCases (fun i => D.hi i + 1) B.hi
  refine ⟨D.c + B.c, label, lo, hi, ?_, ?_⟩
  · intro x y hlab hsz
    by_cases hbx : x.1.1 = 0 ∨ x.1.2.2 = k + 1 <;>
    by_cases hby : y.1.1 = 0 ∨ y.1.2.2 = k + 1
    · simp only [label, dif_pos hbx, dif_pos hby] at hlab
      have hlab' : B.label ⟨x, hbx⟩ = B.label ⟨y, hby⟩ :=
        Fin.ext (by have := congrArg Fin.val hlab; simp only [Fin.val_natAdd] at this; omega)
      exact B.hchain ⟨x, hbx⟩ ⟨y, hby⟩ hlab' hsz
    · simp only [label, dif_pos hbx, dif_neg hby] at hlab
      have : D.c + (B.label ⟨x, hbx⟩).val < D.c := by
        have hv := congrArg Fin.val hlab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        rw [hv]
        exact (D.label _).isLt
      omega
    · simp only [label, dif_neg hbx, dif_pos hby] at hlab
      have : D.c + (B.label ⟨y, hby⟩).val < D.c := by
        have hv := congrArg Fin.val hlab
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        rw [← hv]
        exact (D.label _).isLt
      omega
    · simp only [label, dif_neg hbx, dif_neg hby] at hlab
      have hlab' := Fin.ext (by have := congrArg Fin.val hlab; simp only [Fin.val_castAdd] at this; exact this)
      have hxpos : 1 ≤ x.1.1 := by push Not at hbx; omega
      have hypos : 1 ≤ y.1.1 := by push Not at hby; omega
      have hsz' : codeSize (x.1.1 - 1) x.1.2.1 x.1.2.2 ≤ codeSize (y.1.1 - 1) y.1.2.1 y.1.2.2 := by
        simp only [codeSize] at hsz ⊢; omega
      have hle := D.hchain _ _ hlab' hsz'
      simp only [codeLe, Bool.and_eq_true, decide_eq_true_eq] at hle ⊢
      exact ⟨⟨by omega, hle.1.2⟩, hle.2⟩
  · intro idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
    · obtain ⟨hlo, hsum, hiff⟩ := D.hlohi i
      dsimp [lo, hi]
      simp only [Fin.addCases_left]
      refine ⟨by omega, by omega, fun m => ?_⟩
      constructor
      · rintro ⟨hm1, hm2⟩
        obtain ⟨x, hx, hsz⟩ := (hiff (m - 1)).mp ⟨by omega, by omega⟩
        have hu : validCode (k + 1) (x.1.1 + 1) x.1.2.1 x.1.2.2 = true := by
          have hv := x.2
          simp only [validCode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq, beq_iff_eq] at hv ⊢
          refine ⟨⟨⟨⟨hv.1.1.1.1, by omega⟩, by omega⟩, ?_⟩, hv.2⟩
          rcases hv.1.2 with h | h
          · exact Or.inl h
          · exact Or.inr (by omega)
        have hnot : ¬ (x.1.1 + 1 = 0 ∨ x.1.2.2 = k + 1) := by
          have hv := x.2
          simp only [validCode, Bool.and_eq_true, decide_eq_true_eq] at hv
          omega
        refine ⟨⟨(x.1.1 + 1, x.1.2.1, x.1.2.2), hu⟩, ?_, ?_⟩
        · dsimp [label]
          rw [dif_neg hnot]
          exact congrArg (Fin.castAdd B.c) (by rw [← hx])
        · simp only [codeSize] at hsz ⊢; omega
      · rintro ⟨y, hy, hsz⟩
        by_cases hby : y.1.1 = 0 ∨ y.1.2.2 = k + 1
        · dsimp [label] at hy
          rw [dif_pos hby] at hy
          have : D.c ≤ (Fin.castAdd B.c i).val := by
            rw [← hy, Fin.val_natAdd]; omega
          simp at this
          omega
        · dsimp [label] at hy
          rw [dif_neg hby] at hy
          have hy' := Fin.ext (by have := congrArg Fin.val hy; simp only [Fin.val_castAdd] at this; exact this)
          simp only [codeSize] at hsz
          have hypos : 1 ≤ y.1.1 := by push Not at hby; omega
          have hmem := (hiff (m - 1)).mpr ⟨_, hy', by simp only [codeSize]; omega⟩
          omega
    · obtain ⟨hlo, hsum, hiff⟩ := B.hlohi j
      dsimp [lo, hi]
      simp only [Fin.addCases_right]
      refine ⟨by omega, by omega, fun m => ?_⟩
      constructor
      · rintro ⟨hm1, hm2⟩
        obtain ⟨⟨x, hbx⟩, hx, hsz⟩ := (hiff m).mp ⟨hm1, hm2⟩
        refine ⟨x, ?_, hsz⟩
        dsimp [label]
        rw [dif_pos hbx, hx]
      · rintro ⟨y, hy, hsz⟩
        by_cases hby : y.1.1 = 0 ∨ y.1.2.2 = k + 1
        · dsimp [label] at hy
          rw [dif_pos hby] at hy
          have hy' : B.label ⟨y, hby⟩ = j :=
            Fin.ext (by have := congrArg Fin.val hy; simp only [Fin.val_natAdd] at this; omega)
          exact (hiff m).mpr ⟨⟨y, hby⟩, hy', hsz⟩
        · dsimp [label] at hy
          rw [dif_neg hby] at hy
          have : D.c + j.val < D.c := by
            have hv := congrArg Fin.val hy
            simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
            rw [← hv]
            exact (D.label _).isLt
          omega

/-! ### Part 5: Explicit Base Cases `k = 1`, `B(2)`, `B(3)` -/

def chains1 : List (List (ℕ × ℕ × ℕ)) :=
  [ [(0, 0, 0), (1, 0, 0), (1, 2, 0), (1, 3, 0), (1, 11, 0), (1, 15, 0), (1, 47, 0), (1, 47, 1), (1, 63, 1)],
    [(0, 2, 0), (0, 10, 0), (1, 10, 0), (1, 14, 0), (1, 46, 0), (1, 46, 1), (1, 62, 1)],
    [(0, 8, 0), (1, 8, 0), (1, 40, 0), (1, 40, 1), (1, 42, 1), (1, 43, 1), (1, 59, 1)],
    [(0, 32, 0), (1, 32, 0), (1, 34, 0), (1, 35, 0), (1, 43, 0), (1, 59, 0), (1, 63, 0)],
    [(0, 32, 1), (0, 34, 1), (0, 42, 1), (0, 46, 1), (0, 62, 1)],
    [(0, 34, 0), (0, 42, 0), (1, 42, 0), (1, 58, 0), (1, 62, 0)],
    [(0, 40, 0), (0, 40, 1), (0, 56, 1), (1, 56, 1), (1, 58, 1)],
    [(0, 14, 0), (0, 46, 0), (0, 62, 0)],
    [(1, 32, 1), (1, 34, 1), (1, 35, 1)],
    [(0, 56, 0), (0, 58, 0), (0, 58, 1)],
    [(1, 56, 0)] ]

def chainsB2 : List (List (ℕ × ℕ × ℕ)) :=
  [ [(0, 0, 0), (0, 2, 0), (0, 10, 0), (0, 14, 0), (0, 46, 0), (0, 46, 1), (0, 46, 2), (1, 46, 2), (2, 46, 2), (2, 47, 2), (2, 63, 2)],
    [(0, 8, 0), (0, 40, 0), (0, 40, 1), (0, 40, 2), (1, 40, 2), (2, 40, 2), (2, 42, 2), (2, 43, 2), (2, 59, 2)],
    [(0, 32, 0), (0, 32, 1), (0, 34, 1), (0, 34, 2), (1, 34, 2), (1, 42, 2), (1, 58, 2), (2, 58, 2), (2, 62, 2)],
    [(0, 34, 0), (0, 42, 0), (0, 42, 1), (0, 42, 2), (0, 58, 2), (0, 62, 2), (1, 62, 2)],
    [(0, 32, 2), (1, 32, 2), (2, 32, 2), (2, 34, 2), (2, 35, 2)],
    [(0, 56, 0), (0, 56, 1), (0, 56, 2), (1, 56, 2), (2, 56, 2)],
    [(0, 58, 0), (0, 58, 1), (0, 62, 1)],
    [(0, 62, 0)] ]

def chainsB3 : List (List (ℕ × ℕ × ℕ)) :=
  [ [(0, 0, 0), (0, 2, 0), (0, 10, 0), (0, 14, 0), (0, 46, 0), (0, 46, 1), (0, 46, 2), (0, 46, 3), (1, 46, 3), (2, 46, 3), (3, 46, 3), (3, 47, 3), (3, 63, 3)],
    [(0, 8, 0), (0, 40, 0), (0, 40, 1), (0, 40, 2), (0, 40, 3), (1, 40, 3), (2, 40, 3), (3, 40, 3), (3, 42, 3), (3, 43, 3), (3, 59, 3)],
    [(0, 32, 0), (0, 32, 1), (0, 34, 1), (0, 34, 2), (0, 34, 3), (1, 34, 3), (2, 34, 3), (2, 42, 3), (2, 58, 3), (3, 58, 3), (3, 62, 3)],
    [(0, 34, 0), (0, 42, 0), (0, 42, 1), (0, 42, 2), (0, 42, 3), (1, 42, 3), (1, 58, 3), (1, 62, 3), (2, 62, 3)],
    [(0, 32, 2), (0, 32, 3), (1, 32, 3), (2, 32, 3), (3, 32, 3), (3, 34, 3), (3, 35, 3)],
    [(0, 56, 0), (0, 56, 1), (0, 56, 2), (0, 56, 3), (1, 56, 3), (2, 56, 3), (3, 56, 3)],
    [(0, 58, 0), (0, 58, 1), (0, 58, 2), (0, 58, 3), (0, 62, 3)],
    [(0, 62, 0), (0, 62, 1), (0, 62, 2)] ]

def chainData1 : ChainData 1 :=
  chainData_of_checkAll chains1 (by decide)

def bdyData2 : BdyData 2 :=
  bdyData_of_checkAll chainsB2 (by decide)

def bdyData3 : BdyData 3 :=
  bdyData_of_checkAll chainsB3 (by decide)

/-! ### Part 6: Closed-Form 8-Chain Boundary Extension `B(kp)` for `kp ≥ 4` -/

def bdyLo (i : Fin 8) : ℕ :=
  match i with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 3 | 6 => 4 | 7 => 5

def bdyHi (kp : ℕ) (i : Fin 8) : ℕ :=
  match i with
  | 0 => 2 * kp + 6 | 1 => 2 * kp + 5 | 2 => 2 * kp + 5 | 3 => 2 * kp + 4
  | 4 => 2 * kp + 3 | 5 => 2 * kp + 3 | 6 => 2 * kp + 2 | 7 => 2 * kp + 1

def bdyElem (kp : ℕ) (i : Fin 8) (t : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | 0 =>
    if t = 0 then (0, 0, 0)
    else if t = 1 then (0, 2, 0)
    else if t = 2 then (0, 10, 0)
    else if t = 3 then (0, 14, 0)
    else if t ≤ kp + 4 then (0, 46, t - 4)
    else if t ≤ 2 * kp + 4 then (t - (kp + 4), 46, kp)
    else if t = 2 * kp + 5 then (kp, 47, kp)
    else (kp, 63, kp)
  | 1 =>
    if t = 0 then (0, 8, 0)
    else if t ≤ kp + 1 then (0, 40, t - 1)
    else if t ≤ 2 * kp + 1 then (t - (kp + 1), 40, kp)
    else if t = 2 * kp + 2 then (kp, 42, kp)
    else if t = 2 * kp + 3 then (kp, 43, kp)
    else (kp, 59, kp)
  | 2 =>
    if t = 0 then (0, 32, 0)
    else if t = 1 then (0, 32, 1)
    else if t ≤ kp + 1 then (0, 34, t - 1)
    else if t ≤ 2 * kp then (t - (kp + 1), 34, kp)
    else if t = 2 * kp + 1 then (kp - 1, 42, kp)
    else if t = 2 * kp + 2 then (kp - 1, 58, kp)
    else if t = 2 * kp + 3 then (kp, 58, kp)
    else (kp, 62, kp)
  | 3 =>
    if t = 0 then (0, 34, 0)
    else if t ≤ kp + 1 then (0, 42, t - 1)
    else if t ≤ 2 * kp - 1 then (t - (kp + 1), 42, kp)
    else if t = 2 * kp then (kp - 2, 58, kp)
    else if t = 2 * kp + 1 then (kp - 2, 62, kp)
    else (kp - 1, 62, kp)
  | 4 =>
    if t ≤ kp - 2 then (0, 32, t + 2)
    else if t ≤ 2 * kp - 2 then (t - (kp - 2), 32, kp)
    else if t = 2 * kp - 1 then (kp, 34, kp)
    else (kp, 35, kp)
  | 5 =>
    if t ≤ kp then (0, 56, t)
    else (t - kp, 56, kp)
  | 6 =>
    if t ≤ kp then (0, 58, t)
    else if t ≤ 2 * kp - 3 then (t - kp, 58, kp)
    else (kp - 3, 62, kp)
  | 7 =>
    if t ≤ kp then (0, 62, t)
    else (t - kp, 62, kp)

def bdyLookup (kp a m b : ℕ) : Fin 8 :=
  match m with
  | 0 | 2 | 10 | 14 | 46 | 47 | 63 => 0
  | 8 | 40 | 43 | 59 => 1
  | 35 => 4
  | 56 => 5
  | 32 => if a = 0 ∧ b ≤ 1 then 2 else 4
  | 34 => if a = 0 ∧ b = 0 then 3 else if b = kp ∧ a = kp then 4 else 2
  | 42 => if a = kp then 1 else if a = kp - 1 ∧ b = kp then 2 else 3
  | 58 => if kp - 1 ≤ a ∧ b = kp then 2 else if a = kp - 2 ∧ b = kp then 3 else 6
  | 62 => if a = kp ∧ b = kp then 2 else if kp - 2 ≤ a ∧ b = kp then 3
    else if a = kp - 3 ∧ b = kp then 6 else 7
  | _ => 0

lemma isMidMask_cases {m : ℕ} (hm : isMidMask m = true) :
    m ∈ ([0, 2, 8, 32, 10, 34, 40, 14, 42, 56, 35, 46, 58, 43, 62, 47, 59, 63,
          3, 11, 15] : List ℕ) := by
  have hm64 : m < 64 := by
    simp only [isMidMask, Bool.and_eq_true, decide_eq_true_eq] at hm
    exact hm.1.1.1.1.1
  have hall : ∀ n : Fin 64, isMidMask n.val = true →
      n.val ∈ ([0, 2, 8, 32, 10, 34, 40, 14, 42, 56, 35, 46, 58, 43, 62, 47, 59, 63,
                3, 11, 15] : List ℕ) := by decide
  exact hall ⟨m, hm64⟩ hm

private lemma bdyLo_eval :
    bdyLo 0 = 0 ∧ bdyLo 1 = 1 ∧ bdyLo 2 = 1 ∧ bdyLo 3 = 2 ∧
    bdyLo 4 = 3 ∧ bdyLo 5 = 3 ∧ bdyLo 6 = 4 ∧ bdyLo 7 = 5 := by decide

private lemma bdyHi_eval (kp : ℕ) :
    bdyHi kp 0 = 2 * kp + 6 ∧ bdyHi kp 1 = 2 * kp + 5 ∧ bdyHi kp 2 = 2 * kp + 5 ∧
    bdyHi kp 3 = 2 * kp + 4 ∧ bdyHi kp 4 = 2 * kp + 3 ∧ bdyHi kp 5 = 2 * kp + 3 ∧
    bdyHi kp 6 = 2 * kp + 2 ∧ bdyHi kp 7 = 2 * kp + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma bdyElem_0 (kp t : ℕ) : bdyElem kp 0 t =
    if t = 0 then (0, 0, 0) else if t = 1 then (0, 2, 0) else if t = 2 then (0, 10, 0)
    else if t = 3 then (0, 14, 0) else if t ≤ kp + 4 then (0, 46, t - 4)
    else if t ≤ 2 * kp + 4 then (t - (kp + 4), 46, kp) else if t = 2 * kp + 5 then (kp, 47, kp)
    else (kp, 63, kp) := rfl
private lemma bdyElem_1 (kp t : ℕ) : bdyElem kp 1 t =
    if t = 0 then (0, 8, 0) else if t ≤ kp + 1 then (0, 40, t - 1)
    else if t ≤ 2 * kp + 1 then (t - (kp + 1), 40, kp) else if t = 2 * kp + 2 then (kp, 42, kp)
    else if t = 2 * kp + 3 then (kp, 43, kp) else (kp, 59, kp) := rfl
private lemma bdyElem_2 (kp t : ℕ) : bdyElem kp 2 t =
    if t = 0 then (0, 32, 0) else if t = 1 then (0, 32, 1) else if t ≤ kp + 1 then (0, 34, t - 1)
    else if t ≤ 2 * kp then (t - (kp + 1), 34, kp) else if t = 2 * kp + 1 then (kp - 1, 42, kp)
    else if t = 2 * kp + 2 then (kp - 1, 58, kp) else if t = 2 * kp + 3 then (kp, 58, kp)
    else (kp, 62, kp) := rfl
private lemma bdyElem_3 (kp t : ℕ) : bdyElem kp 3 t =
    if t = 0 then (0, 34, 0) else if t ≤ kp + 1 then (0, 42, t - 1)
    else if t ≤ 2 * kp - 1 then (t - (kp + 1), 42, kp) else if t = 2 * kp then (kp - 2, 58, kp)
    else if t = 2 * kp + 1 then (kp - 2, 62, kp) else (kp - 1, 62, kp) := rfl
private lemma bdyElem_4 (kp t : ℕ) : bdyElem kp 4 t =
    if t ≤ kp - 2 then (0, 32, t + 2) else if t ≤ 2 * kp - 2 then (t - (kp - 2), 32, kp)
    else if t = 2 * kp - 1 then (kp, 34, kp) else (kp, 35, kp) := rfl
private lemma bdyElem_5 (kp t : ℕ) : bdyElem kp 5 t =
    if t ≤ kp then (0, 56, t) else (t - kp, 56, kp) := rfl
private lemma bdyElem_6 (kp t : ℕ) : bdyElem kp 6 t =
    if t ≤ kp then (0, 58, t) else if t ≤ 2 * kp - 3 then (t - kp, 58, kp) else (kp - 3, 62, kp) := rfl
private lemma bdyElem_7 (kp t : ℕ) : bdyElem kp 7 t =
    if t ≤ kp then (0, 62, t) else (t - kp, 62, kp) := rfl

private lemma bdyLookup_32 (kp a b : ℕ) : bdyLookup kp a 32 b = if a = 0 ∧ b ≤ 1 then 2 else 4 := rfl
private lemma bdyLookup_34 (kp a b : ℕ) :
    bdyLookup kp a 34 b = if a = 0 ∧ b = 0 then 3 else if b = kp ∧ a = kp then 4 else 2 := rfl
private lemma bdyLookup_42 (kp a b : ℕ) :
    bdyLookup kp a 42 b = if a = kp then 1 else if a = kp - 1 ∧ b = kp then 2 else 3 := rfl
private lemma bdyLookup_58 (kp a b : ℕ) :
    bdyLookup kp a 58 b = if kp - 1 ≤ a ∧ b = kp then 2 else if a = kp - 2 ∧ b = kp then 3 else 6 := rfl
private lemma bdyLookup_62 (kp a b : ℕ) :
    bdyLookup kp a 62 b = if a = kp ∧ b = kp then 2 else if kp - 2 ≤ a ∧ b = kp then 3
      else if a = kp - 3 ∧ b = kp then 6 else 7 := rfl

private lemma maskCard_eval :
    maskCard 0 = 0 ∧ maskCard 2 = 1 ∧ maskCard 3 = 2 ∧ maskCard 8 = 1 ∧
    maskCard 10 = 2 ∧ maskCard 11 = 3 ∧ maskCard 14 = 3 ∧ maskCard 15 = 4 ∧
    maskCard 32 = 1 ∧ maskCard 34 = 2 ∧ maskCard 35 = 3 ∧ maskCard 40 = 2 ∧
    maskCard 42 = 3 ∧ maskCard 43 = 4 ∧ maskCard 46 = 4 ∧ maskCard 47 = 5 ∧
    maskCard 56 = 3 ∧ maskCard 58 = 4 ∧ maskCard 59 = 5 ∧ maskCard 62 = 5 ∧
    maskCard 63 = 6 := by decide

private lemma validCode_of_lit {k a m b : ℕ}
    (hm : isMidMask m = true) (ha : a ≤ k) (hb : b ≤ k)
    (h0 : maskBit m 0 = false ∨ a = k) (h5 : maskBit m 5 = true ∨ b = 0) :
    validCode k a m b = true := by
  simp only [validCode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hm, ha⟩, hb⟩, h0⟩, h5⟩

private lemma valid_bdyElem_aux {kp : ℕ} (i : Fin 8) (t a m b : ℕ)
    (heq : bdyElem kp i t = (a, m, b))
    (hval : validCode kp a m b = true)
    (hbdy : a = 0 ∨ b = kp)
    (hsz : codeSize a m b = bdyLo i + t)
    (hlook : bdyLookup kp a m b = i) :
    let e := bdyElem kp i t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo i + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = i := by
  dsimp only; rw [heq]; exact ⟨hval, hbdy, hsz, hlook⟩

private lemma bdyElem_valid_0 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 0 - bdyLo 0) :
    let e := bdyElem kp 0 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 0 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 0 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_0 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 0 t _ _ _ he ?_ (by omega) ?_ (by rfl)
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega

private lemma bdyElem_valid_1 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 1 - bdyLo 1) :
    let e := bdyElem kp 1 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 1 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 1 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_1 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 1 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · first
      | rfl
      | (simp only [bdyLookup_42]
         all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; first | omega | (simp_all; done))))))

private lemma bdyElem_valid_2 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 2 - bdyLo 2) :
    let e := bdyElem kp 2 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 2 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 2 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_2 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 2 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · simp only [bdyLookup_32, bdyLookup_34, bdyLookup_42, bdyLookup_58, bdyLookup_62]
      all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; first | omega | (simp_all; done)))))

private lemma bdyElem_valid_3 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 3 - bdyLo 3) :
    let e := bdyElem kp 3 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 3 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 3 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_3 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 3 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · simp only [bdyLookup_34, bdyLookup_42, bdyLookup_58, bdyLookup_62]
      all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; (try simp only [true_and, and_true] at *); first | omega | (simp_all; done)))))

private lemma bdyElem_valid_4 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 4 - bdyLo 4) :
    let e := bdyElem kp 4 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 4 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 4 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_4 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 4 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · first
      | rfl
      | (simp only [bdyLookup_32, bdyLookup_34]
         all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; first | omega | (simp_all; done))))))

private lemma bdyElem_valid_5 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 5 - bdyLo 5) :
    let e := bdyElem kp 5 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 5 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 5 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_5 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 5 t _ _ _ he ?_ (by omega) ?_ (by rfl)
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega

private lemma bdyElem_valid_6 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 6 - bdyLo 6) :
    let e := bdyElem kp 6 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 6 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 6 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_6 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 6 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · simp only [bdyLookup_58, bdyLookup_62]
      all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; first | omega | (simp_all; done)))))

private lemma bdyElem_valid_7 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t ≤ bdyHi kp 7 - bdyLo 7) :
    let e := bdyElem kp 7 t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo 7 + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = 7 := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  have he := bdyElem_7 kp t
  repeat (split_ifs at he <;> try (exfalso; omega))
  all_goals
    refine valid_bdyElem_aux 7 t _ _ _ he ?_ (by omega) ?_ ?_
    · exact validCode_of_lit (by decide) (by omega) (by omega)
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
        (by first | exact Or.inl (by decide) | exact Or.inr (by omega))
    · simp only [codeSize, maskCard_eval, bdyLo_eval]; try omega
    · simp only [bdyLookup_62]
      all_goals (repeat (first | rfl | (split_ifs <;> try (exfalso; first | omega | (simp_all; done)))))

lemma bdyElem_valid' {kp : ℕ} (hkp : 4 ≤ kp) (i : Fin 8) (t : ℕ)
    (ht : t ≤ bdyHi kp i - bdyLo i) :
    let e := bdyElem kp i t
    validCode kp e.1 e.2.1 e.2.2 = true ∧ (e.1 = 0 ∨ e.2.2 = kp) ∧
    codeSize e.1 e.2.1 e.2.2 = bdyLo i + t ∧ bdyLookup kp e.1 e.2.1 e.2.2 = i := by
  fin_cases i
  · exact bdyElem_valid_0 hkp ht
  · exact bdyElem_valid_1 hkp ht
  · exact bdyElem_valid_2 hkp ht
  · exact bdyElem_valid_3 hkp ht
  · exact bdyElem_valid_4 hkp ht
  · exact bdyElem_valid_5 hkp ht
  · exact bdyElem_valid_6 hkp ht
  · exact bdyElem_valid_7 hkp ht

private lemma step_bdyElem_aux {u v : ℕ × ℕ × ℕ} (a1 m1 b1 a2 m2 b2 : ℕ)
    (h1 : u = (a1, m1, b1)) (h2 : v = (a2, m2, b2))
    (ha : a1 ≤ a2) (hm : maskSub m1 m2 = true) (hb : b1 ≤ b2) :
    codeLe u v = true := by
  rw [h1, h2]; simp only [codeLe, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨ha, hm⟩, hb⟩

private lemma bdyElem_step_0 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t + 1 ≤ bdyHi kp 0 - bdyLo 0) :
    codeLe (bdyElem kp 0 t) (bdyElem kp 0 (t + 1)) = true := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ (4 ≤ t ∧ t ≤ kp + 3) ∨ t = kp + 4 ∨
      (kp + 5 ≤ t ∧ t ≤ 2 * kp + 3) ∨ t = 2 * kp + 4 ∨ t = 2 * kp + 5 by omega) with
    rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl
  all_goals
    rw [bdyElem_0 kp _, bdyElem_0 kp (_ + 1)]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

private lemma bdyElem_step_1 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t + 1 ≤ bdyHi kp 1 - bdyLo 1) :
    codeLe (bdyElem kp 1 t) (bdyElem kp 1 (t + 1)) = true := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  rcases (show t = 0 ∨ (1 ≤ t ∧ t ≤ kp) ∨ t = kp + 1 ∨ (kp + 2 ≤ t ∧ t ≤ 2 * kp) ∨
      t = 2 * kp + 1 ∨ t = 2 * kp + 2 ∨ t = 2 * kp + 3 by omega) with
    rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl
  all_goals
    rw [bdyElem_1 kp _, bdyElem_1 kp (_ + 1)]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

private lemma bdyElem_step_2 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t + 1 ≤ bdyHi kp 2 - bdyLo 2) :
    codeLe (bdyElem kp 2 t) (bdyElem kp 2 (t + 1)) = true := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  rcases (show t = 0 ∨ t = 1 ∨ (2 ≤ t ∧ t ≤ kp) ∨ t = kp + 1 ∨ (kp + 2 ≤ t ∧ t ≤ 2 * kp - 1) ∨
      t = 2 * kp ∨ t = 2 * kp + 1 ∨ t = 2 * kp + 2 ∨ t = 2 * kp + 3 by omega) with
    rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl
  all_goals
    rw [bdyElem_2 kp _, bdyElem_2 kp (_ + 1)]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

private lemma bdyElem_step_3 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t + 1 ≤ bdyHi kp 3 - bdyLo 3) :
    codeLe (bdyElem kp 3 t) (bdyElem kp 3 (t + 1)) = true := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  rcases (show t = 0 ∨ (1 ≤ t ∧ t ≤ kp) ∨ t = kp + 1 ∨ (kp + 2 ≤ t ∧ t ≤ 2 * kp - 2) ∨
      t = 2 * kp - 1 ∨ t = 2 * kp ∨ t = 2 * kp + 1 by omega) with
    rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl
  all_goals
    rw [bdyElem_3 kp _, bdyElem_3 kp (_ + 1)]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

private lemma bdyElem_step_4 {kp t : ℕ} (hkp : 4 ≤ kp) (ht : t + 1 ≤ bdyHi kp 4 - bdyLo 4) :
    codeLe (bdyElem kp 4 t) (bdyElem kp 4 (t + 1)) = true := by
  simp only [bdyHi_eval, bdyLo_eval] at ht
  rcases (show t ≤ kp - 3 ∨ t = kp - 2 ∨ (kp - 1 ≤ t ∧ t ≤ 2 * kp - 3) ∨
      t = 2 * kp - 2 ∨ t = 2 * kp - 1 by omega) with
    h1 | rfl | ⟨h1, h2⟩ | rfl | rfl
  all_goals
    rw [bdyElem_4 kp _, bdyElem_4 kp (_ + 1)]
    repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

private lemma bdyElem_step_567 {kp : ℕ} (hkp : 4 ≤ kp) (i : Fin 8) (hi5 : i = 5 ∨ i = 6 ∨ i = 7)
    (t : ℕ) (ht : t + 1 ≤ bdyHi kp i - bdyLo i) :
    codeLe (bdyElem kp i t) (bdyElem kp i (t + 1)) = true := by
  rcases hi5 with rfl | rfl | rfl
  · simp only [bdyHi_eval, bdyLo_eval] at ht
    rcases (show t ≤ kp - 1 ∨ t = kp ∨ kp + 1 ≤ t by omega) with h1 | rfl | h1
    all_goals
      rw [bdyElem_5 _ _, bdyElem_5 _ (_ + 1)]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)
  · simp only [bdyHi_eval, bdyLo_eval] at ht
    rcases (show t ≤ kp - 1 ∨ t = kp ∨ (kp + 1 ≤ t ∧ t ≤ 2 * kp - 4) ∨ t = 2 * kp - 3 by omega) with
      h1 | rfl | ⟨h1, h2⟩ | rfl
    all_goals
      rw [bdyElem_6 _ _, bdyElem_6 _ (_ + 1)]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)
  · simp only [bdyHi_eval, bdyLo_eval] at ht
    rcases (show t ≤ kp - 1 ∨ t = kp ∨ kp + 1 ≤ t by omega) with h1 | rfl | h1
    all_goals
      rw [bdyElem_7 _ _, bdyElem_7 _ (_ + 1)]
      repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
      exact step_bdyElem_aux _ _ _ _ _ _ rfl rfl (by omega) (by decide) (by omega)

lemma bdyElem_step {kp : ℕ} (hkp : 4 ≤ kp) (i : Fin 8) (t : ℕ)
    (ht : t + 1 ≤ bdyHi kp i - bdyLo i) :
    codeLe (bdyElem kp i t) (bdyElem kp i (t + 1)) = true := by
  fin_cases i
  · exact bdyElem_step_0 hkp ht
  · exact bdyElem_step_1 hkp ht
  · exact bdyElem_step_2 hkp ht
  · exact bdyElem_step_3 hkp ht
  · exact bdyElem_step_4 hkp ht
  · exact bdyElem_step_567 hkp 5 (Or.inl rfl) t ht
  · exact bdyElem_step_567 hkp 6 (Or.inr (Or.inl rfl)) t ht
  · exact bdyElem_step_567 hkp 7 (Or.inr (Or.inr rfl)) t ht

lemma bdyElem_mono {kp : ℕ} (hkp : 4 ≤ kp) (i : Fin 8) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ bdyHi kp i - bdyLo i) :
    codeLe (bdyElem kp i t₁) (bdyElem kp i t₂) = true := by
  suffices h : ∀ d : ℕ, t₁ + d ≤ bdyHi kp i - bdyLo i →
      codeLe (bdyElem kp i t₁) (bdyElem kp i (t₁ + d)) = true by
    have hsub : t₁ + (t₂ - t₁) = t₂ := Nat.add_sub_of_le h12
    simpa only [hsub] using h (t₂ - t₁) (by omega)
  intro d
  induction d with
  | zero => intro _; simpa using codeLe_refl _
  | succ d ih =>
    intro hd
    exact codeLe_trans (ih (by omega)) (bdyElem_step hkp i (t₁ + d) hd)

private lemma roundtrip_aux {kp a m b sz : ℕ} (i : Fin 8)
    (hi : bdyLookup kp a m b = i)
    (hsz : codeSize a m b = sz)
    (h1 : bdyLo i ≤ sz) (h2 : sz ≤ bdyHi kp i)
    (he : bdyElem kp i (sz - bdyLo i) = (a, m, b)) :
    let ii := bdyLookup kp a m b
    let s := codeSize a m b
    bdyLo ii ≤ s ∧ s ≤ bdyHi kp ii ∧ bdyElem kp ii (s - bdyLo ii) = (a, m, b) := by
  dsimp only; rw [hi, hsz]; exact ⟨h1, h2, he⟩

private lemma bdyLookup_const0 (kp a m b : ℕ)
    (hm : m = 0 ∨ m = 2 ∨ m = 10 ∨ m = 14 ∨ m = 46 ∨ m = 47 ∨ m = 63) :
    bdyLookup kp a m b = 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma bdyLookup_const1 (kp a m b : ℕ)
    (hm : m = 8 ∨ m = 40 ∨ m = 43 ∨ m = 59) :
    bdyLookup kp a m b = 1 := by
  rcases hm with rfl | rfl | rfl | rfl <;> rfl

private lemma bdyLookup_roundtrip_const0 {kp a m b : ℕ} (hkp : 4 ≤ kp)
    (hm : m = 0 ∨ m = 2 ∨ m = 10 ∨ m = 14 ∨ m = 46 ∨ m = 47 ∨ m = 63)
    (ha : a ≤ kp) (hb_le : b ≤ kp) (h0a : maskBit m 0 = false ∨ a = kp)
    (h5b : maskBit m 5 = true ∨ b = 0) (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a m b
    let sz := codeSize a m b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, m, b) := by
  dsimp only
  rw [bdyLookup_const0 kp a m b hm]
  simp only [bdyLo_eval, bdyHi_eval, bdyElem_0]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try (replace h0a : a = kp := h0a.resolve_left (by decide))
    try (replace h5b : b = 0 := h5b.resolve_left (by decide))
    simp only [codeSize, maskCard_eval]
    refine ⟨by omega, by omega, ?_⟩
    all_goals (repeat (split_ifs <;> try (exfalso; omega)))
    all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

private lemma bdyLookup_roundtrip_const1 {kp a m b : ℕ} (hkp : 4 ≤ kp)
    (hm : m = 8 ∨ m = 40 ∨ m = 43 ∨ m = 59)
    (ha : a ≤ kp) (hb_le : b ≤ kp) (h0a : maskBit m 0 = false ∨ a = kp)
    (h5b : maskBit m 5 = true ∨ b = 0) (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a m b
    let sz := codeSize a m b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, m, b) := by
  dsimp only
  rw [bdyLookup_const1 kp a m b hm]
  simp only [bdyLo_eval, bdyHi_eval, bdyElem_1]
  rcases hm with rfl | rfl | rfl | rfl
  all_goals
    try (replace h0a : a = kp := h0a.resolve_left (by decide))
    try (replace h5b : b = 0 := h5b.resolve_left (by decide))
    simp only [codeSize, maskCard_eval]
    refine ⟨by omega, by omega, ?_⟩
    all_goals (repeat (split_ifs <;> try (exfalso; omega)))
    all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

private lemma bdyLookup_roundtrip_35_56 {kp a m b : ℕ} (hkp : 4 ≤ kp)
    (hm : m = 35 ∨ m = 56)
    (ha : a ≤ kp) (hb_le : b ≤ kp) (h0a : maskBit m 0 = false ∨ a = kp)
    (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a m b
    let sz := codeSize a m b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, m, b) := by
  rcases hm with rfl | rfl
  · replace h0a : a = kp := h0a.resolve_left (by decide)
    have hsz : codeSize a 35 b = a + 3 + b := by simp [codeSize, maskCard_eval]
    refine roundtrip_aux 4 rfl hsz (by simp only [bdyLo_eval]; omega)
      (by simp only [bdyHi_eval]; omega) ?_
    simp only [bdyLo_eval, bdyElem_4]
    all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
    all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)
  · have hsz : codeSize a 56 b = a + 3 + b := by simp [codeSize, maskCard_eval]
    refine roundtrip_aux 5 rfl hsz (by simp only [bdyLo_eval]; omega)
      (by simp only [bdyHi_eval]; omega) ?_
    simp only [bdyLo_eval, bdyElem_5]
    all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
    all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

private lemma bdyLookup_roundtrip_32_34 {kp a b : ℕ} (hkp : 4 ≤ kp) (m : ℕ)
    (hm : m = 32 ∨ m = 34) (ha : a ≤ kp) (hb_le : b ≤ kp) (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a m b
    let sz := codeSize a m b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, m, b) := by
  rcases hm with rfl | rfl
  · have hi := bdyLookup_32 kp a b
    have hsz : codeSize a 32 b = a + 1 + b := by simp [codeSize, maskCard_eval]
    all_goals (repeat (split_ifs at hi <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); omega)))
    all_goals
      refine roundtrip_aux _ hi hsz (by simp only [bdyLo_eval]; omega)
        (by simp only [bdyHi_eval]; omega) ?_
      simp only [bdyLo_eval]
      first | rw [bdyElem_2] | rw [bdyElem_4]
      all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
      all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)
  · have hi := bdyLookup_34 kp a b
    have hsz : codeSize a 34 b = a + 2 + b := by simp [codeSize, maskCard_eval]
    all_goals (repeat (split_ifs at hi <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); omega)))
    all_goals
      refine roundtrip_aux _ hi hsz (by simp only [bdyLo_eval]; omega)
        (by simp only [bdyHi_eval]; omega) ?_
      simp only [bdyLo_eval]
      first | rw [bdyElem_2] | rw [bdyElem_3] | rw [bdyElem_4]
      all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
      all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

private lemma bdyLookup_roundtrip_42_58 {kp a b : ℕ} (hkp : 4 ≤ kp) (m : ℕ)
    (hm : m = 42 ∨ m = 58) (ha : a ≤ kp) (hb_le : b ≤ kp) (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a m b
    let sz := codeSize a m b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, m, b) := by
  rcases hm with rfl | rfl
  · have hi := bdyLookup_42 kp a b
    have hsz : codeSize a 42 b = a + 3 + b := by simp [codeSize, maskCard_eval]
    all_goals (repeat (split_ifs at hi <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); omega)))
    all_goals
      refine roundtrip_aux _ hi hsz (by simp only [bdyLo_eval]; omega)
        (by simp only [bdyHi_eval]; omega) ?_
      simp only [bdyLo_eval]
      first | rw [bdyElem_1] | rw [bdyElem_2] | rw [bdyElem_3]
      all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
      all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)
  · have hi := bdyLookup_58 kp a b
    have hsz : codeSize a 58 b = a + 4 + b := by simp [codeSize, maskCard_eval]
    all_goals (repeat (split_ifs at hi <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); omega)))
    all_goals
      refine roundtrip_aux _ hi hsz (by simp only [bdyLo_eval]; omega)
        (by simp only [bdyHi_eval]; omega) ?_
      simp only [bdyLo_eval]
      first | rw [bdyElem_2] | rw [bdyElem_3] | rw [bdyElem_6]
      all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
      all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

private lemma bdyLookup_roundtrip_62 {kp a b : ℕ} (hkp : 4 ≤ kp)
    (ha : a ≤ kp) (hb_le : b ≤ kp) (hb : a = 0 ∨ b = kp) :
    let i := bdyLookup kp a 62 b
    let sz := codeSize a 62 b
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧ bdyElem kp i (sz - bdyLo i) = (a, 62, b) := by
  have hi := bdyLookup_62 kp a b
  have hsz : codeSize a 62 b = a + 5 + b := by simp [codeSize, maskCard_eval]
  all_goals (repeat (split_ifs at hi <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); omega)))
  all_goals
    refine roundtrip_aux _ hi hsz (by simp only [bdyLo_eval]; omega)
      (by simp only [bdyHi_eval]; omega) ?_
    simp only [bdyLo_eval]
    first | rw [bdyElem_2] | rw [bdyElem_3] | rw [bdyElem_6] | rw [bdyElem_7]
    all_goals (repeat (split_ifs <;> try (exfalso; (try simp only [true_and, and_true, not_true_eq_false] at *); first | contradiction | omega)))
    all_goals (refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only [Prod.fst, Prod.snd] <;> omega)

lemma bdyLookup_roundtrip {kp : ℕ} (hkp : 4 ≤ kp) (u : Code kp)
    (hb : u.1.1 = 0 ∨ u.1.2.2 = kp) :
    let i := bdyLookup kp u.1.1 u.1.2.1 u.1.2.2
    let sz := codeSize u.1.1 u.1.2.1 u.1.2.2
    bdyLo i ≤ sz ∧ sz ≤ bdyHi kp i ∧
    bdyElem kp i (sz - bdyLo i) = u.1 := by
  rcases u with ⟨⟨a, m, b⟩, hv⟩
  simp only [validCode, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨hm, ha⟩, hb_le⟩, h0a⟩, h5b⟩
  dsimp at hb
  have hm_case := isMidMask_cases hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm_case
  rcases hm_case with h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h
  · exact bdyLookup_roundtrip_const0 hkp (Or.inl h) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inl h)) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · exact bdyLookup_roundtrip_const1 hkp (Or.inl h) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; exact bdyLookup_roundtrip_32_34 hkp 32 (Or.inl rfl) ha hb_le hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inr (Or.inl h))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; exact bdyLookup_roundtrip_32_34 hkp 34 (Or.inr rfl) ha hb_le hb
  · exact bdyLookup_roundtrip_const1 hkp (Or.inr (Or.inl h)) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inr (Or.inr (Or.inl h)))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; exact bdyLookup_roundtrip_42_58 hkp 42 (Or.inl rfl) ha hb_le hb
  · subst h; exact bdyLookup_roundtrip_35_56 hkp (Or.inr rfl) ha hb_le h0a hb
  · subst h; exact bdyLookup_roundtrip_35_56 hkp (Or.inl rfl) ha hb_le h0a hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; exact bdyLookup_roundtrip_42_58 hkp 58 (Or.inr rfl) ha hb_le hb
  · exact bdyLookup_roundtrip_const1 hkp (Or.inr (Or.inr (Or.inl h))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; exact bdyLookup_roundtrip_62 hkp ha hb_le hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · exact bdyLookup_roundtrip_const1 hkp (Or.inr (Or.inr (Or.inr h))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · exact bdyLookup_roundtrip_const0 hkp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) ha hb_le (h ▸ h0a) (h ▸ h5b) hb
  · subst h; replace h0a : a = kp := h0a.resolve_left (by decide); replace h5b : b = 0 := h5b.resolve_left (by decide); exfalso; rcases hb with rfl | rfl <;> omega
  · subst h; replace h0a : a = kp := h0a.resolve_left (by decide); replace h5b : b = 0 := h5b.resolve_left (by decide); exfalso; rcases hb with rfl | rfl <;> omega
  · subst h; replace h0a : a = kp := h0a.resolve_left (by decide); replace h5b : b = 0 := h5b.resolve_left (by decide); exfalso; rcases hb with rfl | rfl <;> omega

def bdyData_ge4 {kp : ℕ} (hkp : 4 ≤ kp) : BdyData kp := by
  refine ⟨8, fun x => bdyLookup kp x.1.1.1 x.1.1.2.1 x.1.1.2.2, bdyLo, bdyHi kp, ?_, ?_⟩
  · intro x y hlab hsz
    have hx := bdyLookup_roundtrip hkp x.1 x.2
    have hy := bdyLookup_roundtrip hkp y.1 y.2
    let i := bdyLookup kp x.1.1.1 x.1.1.2.1 x.1.1.2.2
    have hxeq : bdyLookup kp x.1.1.1 x.1.1.2.1 x.1.1.2.2 = i := rfl
    have hyeq : bdyLookup kp y.1.1.1 y.1.1.2.1 y.1.1.2.2 = i := hlab.symm
    rw [hxeq] at hx
    rw [hyeq] at hy
    rw [← hx.2.2, ← hy.2.2]
    exact bdyElem_mono hkp i (by omega) (by omega)
  · intro i
    have hlohi : bdyLo i ≤ bdyHi kp i ∧ bdyLo i + bdyHi kp i = 2 * kp + 6 := by
      rcases i with ⟨i, hi⟩
      interval_cases i
      · change 0 ≤ 2 * kp + 6 ∧ 0 + (2 * kp + 6) = 2 * kp + 6; omega
      · change 1 ≤ 2 * kp + 5 ∧ 1 + (2 * kp + 5) = 2 * kp + 6; omega
      · change 1 ≤ 2 * kp + 5 ∧ 1 + (2 * kp + 5) = 2 * kp + 6; omega
      · change 2 ≤ 2 * kp + 4 ∧ 2 + (2 * kp + 4) = 2 * kp + 6; omega
      · change 3 ≤ 2 * kp + 3 ∧ 3 + (2 * kp + 3) = 2 * kp + 6; omega
      · change 3 ≤ 2 * kp + 3 ∧ 3 + (2 * kp + 3) = 2 * kp + 6; omega
      · change 4 ≤ 2 * kp + 2 ∧ 4 + (2 * kp + 2) = 2 * kp + 6; omega
      · change 5 ≤ 2 * kp + 1 ∧ 5 + (2 * kp + 1) = 2 * kp + 6; omega
    refine ⟨hlohi.1, hlohi.2, fun m => ?_⟩
    constructor
    · rintro ⟨hm1, hm2⟩
      let t := m - bdyLo i
      have ht : t ≤ bdyHi kp i - bdyLo i := by omega
      have he := bdyElem_valid' hkp i t ht
      refine ⟨⟨⟨bdyElem kp i t, he.1⟩, he.2.1⟩, he.2.2.2, ?_⟩
      rw [he.2.2.1]
      dsimp [t]; omega
    · rintro ⟨x, rfl, hsz⟩
      have hx := bdyLookup_roundtrip hkp x.1 x.2
      rw [← hsz]
      exact ⟨hx.1, hx.2.1⟩

def chainData_all : ∀ k : ℕ, 1 ≤ k → ChainData k
  | 0, hk => absurd hk (by omega)
  | 1, _ => chainData1
  | 2, _ => extendChainData chainData1 bdyData2
  | 3, _ => extendChainData (extendChainData chainData1 bdyData2) bdyData3
  | k + 4, _ => extendChainData (chainData_all (k + 3) (by omega)) (bdyData_ge4 (by omega))

end Arxiv200813232H1

theorem OMA.solution : OMA.R_arxiv_2008_13232_R1.H1 := by
  intro k hk
  exact Arxiv200813232H1.hasCenteredChains_of_chainData hk (Arxiv200813232H1.chainData_all k hk)

