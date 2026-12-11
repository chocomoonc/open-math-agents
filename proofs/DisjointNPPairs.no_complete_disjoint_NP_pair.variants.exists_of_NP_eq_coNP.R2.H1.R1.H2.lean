-- Credit: @henry200803
import OMAReductions.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

namespace DisjointNPCompiler

open Computability Turing ComplexityTheory BitstringEncoding

/-! ### Generic list helpers -/

private lemma zip_map_same {α β γ : Type*} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map (fun a => (f a, g a))
  | [] => rfl
  | a :: t => congrArg ((f a, g a) :: ·) (zip_map_same f g t)

private lemma zipIdx_all_eq_true {s : List ℕ} :
    ∀ (pat : List ℕ) (n : ℕ),
      (pat.zipIdx n).all (fun e => (s[e.2]?).getD 0 == e.1) = true ↔
        ∀ j : Fin pat.length, (s[n + j.1]?).getD 0 = pat[j.1]
  | [], _ => by
    simp
  | a :: t, n => by
    rw [List.zipIdx_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, zipIdx_all_eq_true t (n + 1)]
    constructor
    · rintro ⟨h0, ht⟩ ⟨j, hj⟩
      cases j with
      | zero => simpa using h0
      | succ j =>
        have hj' : j < t.length := Nat.lt_of_succ_lt_succ hj
        have h := ht ⟨j, hj'⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    · intro h
      refine ⟨by simpa using h ⟨0, Nat.zero_lt_succ _⟩, fun ⟨j, hj⟩ => ?_⟩
      have h' := h ⟨j + 1, Nat.succ_lt_succ hj⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'

private lemma zipIdx_zero_all_iff {s pat : List ℕ} :
    pat.zipIdx.all (fun e => (s[e.2]?).getD 0 == e.1) = true ↔
      ∀ j : Fin pat.length, (s[j.1]?).getD 0 = pat[j.1] := by
  simpa using zipIdx_all_eq_true (s := s) pat 0

private lemma head?_drop {α : Type*} : ∀ (L : List α) (d : ℕ), (L.drop d).head? = L[d]?
  | L, 0 => by cases L <;> rfl
  | [], _ + 1 => rfl
  | _ :: t, d + 1 => head?_drop t d

private lemma map_eq_map_at_mem {α β : Type*} {f g : α → β} {l : List α} {a : α}
    (ha : a ∈ l) (heq : l.map f = l.map g) : f a = g a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    injection heq with hfb htl
    rcases List.mem_cons.mp ha with rfl | hat
    · exact hfb
    · exact ih hat htl

private lemma exists_idx_bind_eq_some_iff {α β : Type*} (L : List α) (f : α → Option β) (y : β) :
    (∃ i : ℕ, i < L.length ∧ (L[i]?).bind f = some y) ↔ ∃ row ∈ L, f row = some y := by
  constructor
  · rintro ⟨i, hi, hb⟩
    rw [List.getElem?_eq_getElem hi] at hb
    exact ⟨L[i], List.getElem_mem hi, hb⟩
  · rintro ⟨row, hmem, hf⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    exact hf

private def optToSub {α : Type*} {P : α → Prop} :
    (o : Option α) → (∀ a, o = some a → P a) → Option {x : α // P x}
  | none, _ => none
  | some a, ho => some ⟨a, ho a rfl⟩

private lemma map_val_optToSub {α : Type*} {P : α → Prop}
    (o : Option α) (ho : ∀ a, o = some a → P a) :
    (optToSub o ho).map Subtype.val = o := by
  cases o <;> rfl

/-! ### Finite tableau compilation of an arbitrary `FinTM2` -/

section Compile

open scoped Classical

variable {R : (List Bool × List Bool) → Bool}
variable (M : TM2ComputableInPolyTime bitEncode bitEncode R)

private noncomputable local instance instFinK : Fintype M.tm.K := M.tm.kFin
private noncomputable local instance instFinΛ : Fintype M.tm.Λ := M.tm.ΛFin
private noncomputable local instance instFinσ : Fintype M.tm.σ := M.tm.σFin

private noncomputable def stmtDepth {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => stmtDepth q + 1
  | .branch _ q₁ q₂ => max (stmtDepth q₁) (stmtDepth q₂) + 1
  | .goto _ | .halt => 0

private noncomputable def readBound : ℕ :=
  1 + Finset.univ.sup (fun l : M.tm.Λ => stmtDepth (M.tm.m l))

private lemma stmtDepth_le_readBound (l : M.tm.Λ) :
    stmtDepth (M.tm.m l) ≤ readBound M := by
  have hsup : stmtDepth (M.tm.m l) ≤ Finset.univ.sup (fun l' : M.tm.Λ => stmtDepth (M.tm.m l')) :=
    Finset.le_sup (f := fun l' : M.tm.Λ => stmtDepth (M.tm.m l')) (Finset.mem_univ l)
  unfold readBound
  omega

private noncomputable def stmtPushed (k : M.tm.K) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → Finset (M.tm.Γ k)
  | .push k' g q =>
    (if hk : k' = k then Finset.univ.image (fun v : M.tm.σ => hk ▸ g v) else ∅) ∪ stmtPushed k q
  | .peek _ _ q => stmtPushed k q
  | .pop _ _ q => stmtPushed k q
  | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ∪ stmtPushed k q₂
  | .goto _ => ∅
  | .halt => ∅

private noncomputable def symSet (k : M.tm.K) : Finset (M.tm.Γ k) :=
  (if h0 : k = M.tm.k₀ then
      h0 ▸ ({M.inputAlphabet.invFun false, M.inputAlphabet.invFun true} : Finset (M.tm.Γ M.tm.k₀))
    else ∅) ∪
  (if h1 : k = M.tm.k₁ then
      h1 ▸ ({M.outputAlphabet.invFun false, M.outputAlphabet.invFun true} : Finset (M.tm.Γ M.tm.k₁))
    else ∅) ∪
  Finset.univ.biUnion (fun l : M.tm.Λ => stmtPushed M k (M.tm.m l))

private lemma input_mem_symSet (b : Bool) :
    M.inputAlphabet.invFun b ∈ symSet M M.tm.k₀ := by
  unfold symSet
  rw [Finset.mem_union, Finset.mem_union]
  left; left
  rw [dif_pos rfl]
  cases b <;> simp

private lemma output_mem_symSet (b : Bool) :
    M.outputAlphabet.invFun b ∈ symSet M M.tm.k₁ := by
  unfold symSet
  rw [Finset.mem_union, Finset.mem_union]
  left; right
  rw [dif_pos rfl]
  cases b <;> simp

private lemma stmtPushed_sub_symSet (l : M.tm.Λ) (k : M.tm.K) :
    stmtPushed M k (M.tm.m l) ⊆ symSet M k := by
  intro x hx
  unfold symSet
  rw [Finset.mem_union]
  right
  exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩

private noncomputable def symList (k : M.tm.K) : List (M.tm.Γ k) :=
  (symSet M k).toList

private noncomputable def symCode (k : M.tm.K) (x : M.tm.Γ k) : ℕ :=
  (symList M k).idxOf x + 1

private lemma symCode_ne_zero (k : M.tm.K) (x : M.tm.Γ k) : symCode M k x ≠ 0 :=
  Nat.succ_ne_zero _

private lemma symCode_inj_on_symSet {k : M.tm.K} {x y : M.tm.Γ k}
    (hx : x ∈ symSet M k) (hy : y ∈ symSet M k)
    (heq : symCode M k x = symCode M k y) : x = y := by
  have hidx : (symList M k).idxOf x = (symList M k).idxOf y := Nat.succ.inj heq
  have hxL : x ∈ symList M k := Finset.mem_toList.mpr hx
  have hyL : y ∈ symList M k := Finset.mem_toList.mpr hy
  have hlt_x : (symList M k).idxOf x < (symList M k).length := List.idxOf_lt_length_of_mem hxL
  have hlt_y : (symList M k).idxOf y < (symList M k).length := List.idxOf_lt_length_of_mem hyL
  have h1 := List.getElem_idxOf hlt_x
  have h2 := List.getElem_idxOf hlt_y
  rw [← h1, ← h2]
  simp [hidx]

private noncomputable def kList : List M.tm.K :=
  Finset.univ.toList

private lemma mem_kList (k : M.tm.K) : k ∈ kList M :=
  Finset.mem_toList.mpr (Finset.mem_univ k)

private noncomputable def ctrlCode (l : Option M.tm.Λ) (v : M.tm.σ) : ℕ :=
  (Fintype.equivFin (Option M.tm.Λ × M.tm.σ) (l, v)).val

private lemma ctrlCode_inj {l₁ l₂ : Option M.tm.Λ} {v₁ v₂ : M.tm.σ}
    (h : ctrlCode M l₁ v₁ = ctrlCode M l₂ v₂) : l₁ = l₂ ∧ v₁ = v₂ := by
  have heq : (l₁, v₁) = (l₂, v₂) :=
    (Fintype.equivFin (Option M.tm.Λ × M.tm.σ)).injective (Fin.ext h)
  exact Prod.mk.inj heq

private abbrev RawCfg := TM2.Cfg M.tm.Γ M.tm.Λ M.tm.σ

private def goodCfg (c : RawCfg M) : Prop :=
  ∀ (k : M.tm.K) (x : M.tm.Γ k), x ∈ c.stk k → x ∈ symSet M k

private noncomputable def encCfg (c : RawCfg M) : ℕ × List (List ℕ) :=
  (ctrlCode M c.l c.var, (kList M).map (fun k => (c.stk k).map (symCode M k)))

private lemma stepAux_preserves_good (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ)
    (hq : ∀ k, stmtPushed M k q ⊆ symSet M k) (v : M.tm.σ) (S : ∀ k, List (M.tm.Γ k))
    (hS : ∀ k x, x ∈ S k → x ∈ symSet M k) :
    goodCfg M (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S) := by
  induction q generalizing v S with
  | push k₀ g q ih =>
    have hq_sub : ∀ k, stmtPushed M k q ⊆ symSet M k := fun k x hx =>
      hq k (Finset.mem_union_right _ hx)
    refine ih hq_sub v _ (fun k x hx => ?_)
    rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
    · rw [@Function.update_self _ _ M.tm.decidableEqK k (g v :: S k) S] at hx
      rcases List.mem_cons.mp hx with rfl | hxs
      · apply hq k
        unfold stmtPushed
        rw [Finset.mem_union]
        left
        rw [dif_pos rfl]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      · exact hS k x hxs
    · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S] at hx
      exact hS k x hx
  | peek k₀ g q ih =>
    exact ih hq (g v (S k₀).head?) S hS
  | pop k₀ g q ih =>
    refine ih hq (g v (S k₀).head?) _ (fun k x hx => ?_)
    rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
    · rw [@Function.update_self _ _ M.tm.decidableEqK k (S k).tail S] at hx
      exact hS k x (List.mem_of_mem_tail hx)
    · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S] at hx
      exact hS k x hx
  | load a q ih =>
    exact ih hq (a v) S hS
  | branch g q₁ q₂ ih₁ ih₂ =>
    have hq1 : ∀ k, stmtPushed M k q₁ ⊆ symSet M k := fun k x hx =>
      hq k (Finset.mem_union_left _ hx)
    have hq2 : ∀ k, stmtPushed M k q₂ ⊆ symSet M k := fun k x hx =>
      hq k (Finset.mem_union_right _ hx)
    change goodCfg M (cond (g v)
      (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q₁ v S)
      (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q₂ v S))
    cases g v
    · exact ih₂ hq2 v S hS
    · exact ih₁ hq1 v S hS
  | goto l =>
    exact hS
  | halt =>
    exact hS

private lemma next_good {c : RawCfg M} (hc : goodCfg M c) :
    goodCfg M ((M.tm.step c).getD c) := by
  rcases c with ⟨_ | l, v, S⟩
  · exact hc
  · exact stepAux_preserves_good M (M.tm.m l) (stmtPushed_sub_symSet M l) v S hc

/-! ### Bounded-prefix simulation -/

private abbrev Profile :=
  ∀ k : M.tm.K, Fin (readBound M) → Option {x : M.tm.Γ k // x ∈ symSet M k}

private noncomputable def stkProfile {c : RawCfg M} (hc : goodCfg M c) : Profile M :=
  fun k j => optToSub (c.stk k)[j.1]? (fun a ha => hc k a (List.mem_of_getElem? ha))

private noncomputable def patOfProfile (k : M.tm.K)
    (pk : Fin (readBound M) → Option {x : M.tm.Γ k // x ∈ symSet M k}) : List ℕ :=
  List.ofFn (fun j : Fin (readBound M) =>
    match pk j with
    | none => 0
    | some x => symCode M k x.1)

private lemma code_optToSub (k : M.tm.K) (o : Option (M.tm.Γ k))
    (ho : ∀ a, o = some a → a ∈ symSet M k) :
    (match optToSub o ho with | none => 0 | some x => symCode M k x.1) =
      (o.map (symCode M k)).getD 0 := by
  cases o <;> rfl

private lemma eq_optToSub_of_code (k : M.tm.K)
    (q : Option {x : M.tm.Γ k // x ∈ symSet M k})
    (o : Option (M.tm.Γ k)) (ho : ∀ a, o = some a → a ∈ symSet M k)
    (h : (o.map (symCode M k)).getD 0 = match q with | none => 0 | some x => symCode M k x.1) :
    q = optToSub o ho := by
  cases o with
  | none =>
    cases q with
    | none => rfl
    | some x => exact absurd h.symm (symCode_ne_zero M k x.1)
  | some a =>
    cases q with
    | none => exact absurd h (symCode_ne_zero M k a)
    | some x =>
      exact congrArg some (Subtype.ext (symCode_inj_on_symSet M (ho a rfl) x.2 h).symm)

private lemma pat_matches_iff {c : RawCfg M} (hc : goodCfg M c) (k : M.tm.K)
    (pk : Fin (readBound M) → Option {x : M.tm.Γ k // x ∈ symSet M k}) :
    (patOfProfile M k pk).zipIdx.all
      (fun e => (((c.stk k).map (symCode M k))[e.2]?).getD 0 == e.1) = true ↔
      pk = stkProfile M hc k := by
  rw [zipIdx_zero_all_iff]
  constructor
  · intro hall
    funext j
    have hj_lt : j.1 < (patOfProfile M k pk).length := by
      simp [patOfProfile]
    have hj := hall ⟨j.1, hj_lt⟩
    simp only [patOfProfile, List.getElem_ofFn, Fin.eta, List.getElem?_map] at hj
    exact eq_optToSub_of_code M k (pk j) (c.stk k)[j.1]? _ hj
  · rintro rfl ⟨j, hj⟩
    have hj' : j < readBound M := by simpa [patOfProfile] using hj
    simp only [patOfProfile, List.getElem_ofFn, List.getElem?_map, stkProfile]
    exact (code_optToSub M k (c.stk k)[j]? _).symm

private abbrev Eff := ∀ k : M.tm.K, List (M.tm.Γ k) × ℕ

private noncomputable def peekEff (P : Profile M) (eff : Eff M) (k : M.tm.K) :
    Option (M.tm.Γ k) :=
  match (eff k).1 with
  | x :: _ => some x
  | [] =>
    if hd : (eff k).2 < readBound M then
      (P k ⟨(eff k).2, hd⟩).map Subtype.val
    else none

private noncomputable def popEff (eff : Eff M) (k : M.tm.K) : List (M.tm.Γ k) × ℕ :=
  match (eff k).1 with
  | _ :: ps => (ps, (eff k).2)
  | [] => ([], (eff k).2 + 1)

private noncomputable def simStmt (P : Profile M) :
    TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ → M.tm.σ → Eff M → (Option M.tm.Λ × M.tm.σ × Eff M)
  | .push k₀ g q, v, eff =>
    simStmt P q v (@Function.update _ _ M.tm.decidableEqK eff k₀ (g v :: (eff k₀).1, (eff k₀).2))
  | .peek k₀ g q, v, eff =>
    simStmt P q (g v (peekEff M P eff k₀)) eff
  | .pop k₀ g q, v, eff =>
    simStmt P q (g v (peekEff M P eff k₀))
      (@Function.update _ _ M.tm.decidableEqK eff k₀ (popEff M eff k₀))
  | .load a q, v, eff =>
    simStmt P q (a v) eff
  | .branch g q₁ q₂, v, eff =>
    cond (g v) (simStmt P q₁ v eff) (simStmt P q₂ v eff)
  | .goto l, v, eff =>
    (some (l v), v, eff)
  | .halt, v, eff =>
    (none, v, eff)

private lemma peekEff_spec {c : RawCfg M} (hc : goodCfg M c) (eff : Eff M)
    (k : M.tm.K) (S' : ∀ j, List (M.tm.Γ j))
    (hS' : ∀ j, S' j = (eff j).1 ++ (c.stk j).drop (eff j).2)
    (hd : (eff k).2 < readBound M) :
    peekEff M (stkProfile M hc) eff k = (S' k).head? := by
  rw [hS' k]
  unfold peekEff
  cases hp : (eff k).1 with
  | cons x ps =>
    rfl
  | nil =>
    rw [List.nil_append, dif_pos hd, head?_drop]
    exact map_val_optToSub (c.stk k)[(eff k).2]? _

private lemma simStmt_spec {c : RawCfg M} (hc : goodCfg M c)
    (q : TM2.Stmt M.tm.Γ M.tm.Λ M.tm.σ) (v : M.tm.σ)
    (eff : Eff M) (S' : ∀ k, List (M.tm.Γ k))
    (hdepth : ∀ k, (eff k).2 + stmtDepth q ≤ readBound M)
    (hS' : ∀ k, S' k = (eff k).1 ++ (c.stk k).drop (eff k).2) :
    (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').l =
      (simStmt M (stkProfile M hc) q v eff).1 ∧
    (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').var =
      (simStmt M (stkProfile M hc) q v eff).2.1 ∧
    ∀ k, (@TM2.stepAux _ _ _ _ M.tm.decidableEqK q v S').stk k =
      ((simStmt M (stkProfile M hc) q v eff).2.2 k).1 ++
        (c.stk k).drop ((simStmt M (stkProfile M hc) q v eff).2.2 k).2 := by
  induction q generalizing v eff S' with
  | push k₀ g q ih =>
    exact ih v (@Function.update _ _ M.tm.decidableEqK eff k₀ (g v :: (eff k₀).1, (eff k₀).2))
      (@Function.update _ _ M.tm.decidableEqK S' k₀ (g v :: S' k₀))
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ eff]
          have := hdepth k; unfold stmtDepth at this; omega
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          have := hdepth k; unfold stmtDepth at this; omega)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ S',
            @Function.update_self _ _ M.tm.decidableEqK k _ eff, hS' k, List.cons_append]
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S',
            @Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          exact hS' k)
  | peek k₀ g q ih =>
    have hd : (eff k₀).2 < readBound M := by
      have := hdepth k₀; unfold stmtDepth at this; omega
    dsimp only [simStmt, TM2.stepAux]
    rw [peekEff_spec M hc eff k₀ S' hS' hd]
    exact ih (g v (S' k₀).head?) eff S'
      (fun k => by have := hdepth k; unfold stmtDepth at this; omega) hS'
  | pop k₀ g q ih =>
    have hd : (eff k₀).2 < readBound M := by
      have := hdepth k₀; unfold stmtDepth at this; omega
    dsimp only [simStmt, TM2.stepAux]
    rw [peekEff_spec M hc eff k₀ S' hS' hd]
    exact ih (g v (S' k₀).head?)
      (@Function.update _ _ M.tm.decidableEqK eff k₀ (popEff M eff k₀))
      (@Function.update _ _ M.tm.decidableEqK S' k₀ (S' k₀).tail)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ eff]
          have := hdepth k; unfold stmtDepth at this
          unfold popEff
          cases (eff k).1 <;> dsimp <;> omega
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          have := hdepth k; unfold stmtDepth at this; omega)
      (fun k => by
        rcases @eq_or_ne M.tm.K k k₀ with rfl | hne
        · rw [@Function.update_self _ _ M.tm.decidableEqK k _ S',
            @Function.update_self _ _ M.tm.decidableEqK k _ eff, hS' k]
          unfold popEff
          cases (eff k).1 with
          | cons x ps => rfl
          | nil => simp [List.tail_drop]
        · rw [@Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ S',
            @Function.update_of_ne _ _ M.tm.decidableEqK _ _ hne _ eff]
          exact hS' k)
  | load a q ih =>
    exact ih (a v) eff S'
      (fun k => by have := hdepth k; unfold stmtDepth at this; omega) hS'
  | branch g q₁ q₂ ih₁ ih₂ =>
    have hd1 : ∀ k, (eff k).2 + stmtDepth q₁ ≤ readBound M := fun k => by
      have := hdepth k; unfold stmtDepth at this; omega
    have hd2 : ∀ k, (eff k).2 + stmtDepth q₂ ≤ readBound M := fun k => by
      have := hdepth k; unfold stmtDepth at this; omega
    dsimp only [simStmt, TM2.stepAux]
    cases hgv : g v
    · simp only [cond_false]
      exact ih₂ v eff S' hd2 hS'
    · simp only [cond_true]
      exact ih₁ v eff S' hd1 hS'
  | goto l =>
    exact ⟨rfl, rfl, hS'⟩
  | halt =>
    exact ⟨rfl, rfl, hS'⟩

/-! ### Row table construction and uniqueness -/

private abbrev ActiveKey := (M.tm.Λ × M.tm.σ) × Profile M

private noncomputable def mkActiveRow (key : ActiveKey M) :
    ℕ × ℕ × List (List ℕ × ℕ × List ℕ) :=
  let l := key.1.1
  let v := key.1.2
  let P := key.2
  let res := simStmt M P (M.tm.m l) v (fun _ => ([], 0))
  (ctrlCode M (some l) v,
   ctrlCode M res.1 res.2.1,
   (kList M).map (fun k =>
     (patOfProfile M k (P k), (res.2.2 k).2, ((res.2.2 k).1).map (symCode M k))))

private noncomputable def mkHaltRow (v : M.tm.σ) :
    ℕ × ℕ × List (List ℕ × ℕ × List ℕ) :=
  (ctrlCode M none v,
   ctrlCode M none v,
   (kList M).map (fun _ => ([], 0, [])))

private noncomputable def activeKeys : List (ActiveKey M) :=
  Finset.univ.toList

private noncomputable def haltKeys : List M.tm.σ :=
  Finset.univ.toList

private noncomputable def allRows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) :=
  (activeKeys M).map (mkActiveRow M) ++ (haltKeys M).map (mkHaltRow M)

private noncomputable def headerSpec : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ) :=
  (ctrlCode M (some M.tm.main) M.tm.initialState,
   ctrlCode M none M.tm.initialState,
   (kList M).map (fun k =>
     (decide (k = M.tm.k₀),
      symCode M M.tm.k₀ (M.inputAlphabet.invFun false),
      symCode M M.tm.k₀ (M.inputAlphabet.invFun true),
      if k = M.tm.k₁ then [symCode M M.tm.k₁ (M.outputAlphabet.invFun true)] else [])))

private lemma activeRow_fires_iff {c : RawCfg M} (hc : goodCfg M c) (key : ActiveKey M) :
    let row := mkActiveRow M key
    let pairs := (encCfg M c).2.zip row.2.2
    ((encCfg M c).1 = row.1 ∧ (encCfg M c).2.length = row.2.2.length ∧
      pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true) ↔
      (c.l = some key.1.1 ∧ c.var = key.1.2 ∧ key.2 = stkProfile M hc) := by
  dsimp only [mkActiveRow, encCfg]
  rw [zip_map_same, List.length_map, List.length_map, List.all_map, List.all_eq_true]
  constructor
  · rintro ⟨hctrl, _, hall⟩
    obtain ⟨hl, hv⟩ := ctrlCode_inj M hctrl
    refine ⟨hl, hv, funext fun k => ?_⟩
    have hk := hall k (mem_kList M k)
    exact (pat_matches_iff M hc k (key.2 k)).mp hk
  · rintro ⟨hl, hv, hP⟩
    refine ⟨by rw [hl, hv], rfl, fun k _ => ?_⟩
    rw [hP]
    exact (pat_matches_iff M hc k (stkProfile M hc k)).mpr rfl

private lemma haltRow_fires_iff (c : RawCfg M) (v : M.tm.σ) :
    let row := mkHaltRow M v
    let pairs := (encCfg M c).2.zip row.2.2
    ((encCfg M c).1 = row.1 ∧ (encCfg M c).2.length = row.2.2.length ∧
      pairs.all (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true) ↔
      (c.l = none ∧ c.var = v) := by
  dsimp only [mkHaltRow, encCfg]
  rw [zip_map_same, List.length_map, List.length_map, List.all_map, List.all_eq_true]
  constructor
  · rintro ⟨hctrl, _, _⟩
    exact ctrlCode_inj M hctrl
  · rintro ⟨hl, hv⟩
    exact ⟨by rw [hl, hv], rfl, fun _ _ => rfl⟩

private lemma activeRow_output {c : RawCfg M} (hc : goodCfg M c) (l : M.tm.Λ) (v : M.tm.σ)
    (hl : c.l = some l) (hv : c.var = v) :
    let row := mkActiveRow M ((l, v), stkProfile M hc)
    let pairs := (encCfg M c).2.zip row.2.2
    (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1)) =
      encCfg M ((M.tm.step c).getD c) := by
  rcases c with ⟨cl, cvar, S⟩
  dsimp only at hl hv
  cases hl; cases hv
  have hstep : (M.tm.step ⟨some l, v, S⟩).getD ⟨some l, v, S⟩ =
      @TM2.stepAux _ _ _ _ M.tm.decidableEqK (M.tm.m l) v S := rfl
  rw [hstep]
  have hspec := simStmt_spec M hc (M.tm.m l) v (fun _ => ([], 0)) S
    (fun _ => by simpa using stmtDepth_le_readBound M l)
    (fun _ => rfl)
  obtain ⟨hL, hV, hStk⟩ := hspec
  dsimp only [mkActiveRow, encCfg]
  rw [zip_map_same, List.map_map]
  refine Prod.ext (by rw [hL, hV]) (List.map_congr_left fun k _ => ?_)
  dsimp only [Function.comp_apply]
  rw [hStk k, List.map_append, List.map_drop]

private lemma haltRow_output (c : RawCfg M) (v : M.tm.σ) (hl : c.l = none) (hv : c.var = v) :
    let row := mkHaltRow M v
    let pairs := (encCfg M c).2.zip row.2.2
    (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1)) =
      encCfg M ((M.tm.step c).getD c) := by
  rcases c with ⟨cl, cvar, S⟩
  dsimp only at hl hv
  cases hl; cases hv
  have hstep : (M.tm.step ⟨none, v, S⟩).getD ⟨none, v, S⟩ = ⟨none, v, S⟩ := rfl
  rw [hstep]
  dsimp only [mkHaltRow, encCfg]
  rw [zip_map_same, List.map_map]
  refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
  simp

theorem compile_exists :
    ∃ (h : ℕ × ℕ × List (Bool × ℕ × ℕ × List ℕ))
      (rows : List (ℕ × ℕ × List (List ℕ × ℕ × List ℕ)))
      (enc : M.tm.Cfg → ℕ × List (List ℕ))
      (good : M.tm.Cfg → Prop),
      (∀ (x w : List Bool),
        let c := initList M.tm ((bitEncode (x,w)).map M.inputAlphabet.invFun)
        good c ∧ enc c = (h.1, h.2.2.map (fun spec =>
          if spec.1 then (bitEncode (x,w)).map (fun b => if b then spec.2.2.1 else spec.2.1)
          else []))) ∧
      (∀ v : Bool, enc (haltList M.tm ((bitEncode v).map M.outputAlphabet.invFun))
        = (h.2.1, h.2.2.map (fun spec => spec.2.2.2)) ↔ v = true) ∧
      (∀ c, good c →
        let next := (M.tm.step c).getD c
        let step := fun (c : ℕ × List (List ℕ)) (i : ℕ) =>
          (rows[i]?).bind (fun row =>
            let pairs := c.2.zip row.2.2
            if c.1 = row.1 ∧ c.2.length = row.2.2.length ∧
                pairs.all (fun v => v.2.1.zipIdx.all (fun e => (v.1[e.2]?).getD 0 == e.1)) = true
            then some (row.2.1, pairs.map (fun v => v.2.2.2 ++ v.1.drop v.2.2.1))
            else none)
        good next ∧ ∀ y, (∃ i, i < rows.length ∧ step (enc c) i = some y) ↔ y = enc next) := by
  refine ⟨headerSpec M, allRows M, encCfg M, goodCfg M, ?_, ?_, ?_⟩
  · -- Clause 1: initList
    intro x w
    refine ⟨?_, ?_⟩
    · intro k a ha
      dsimp only [initList] at ha
      rcases @eq_or_ne M.tm.K k M.tm.k₀ with h0 | h0
      · cases h0
        rw [dif_pos rfl] at ha
        have ha' : a ∈ (bitEncode (x, w)).map M.inputAlphabet.invFun := ha
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha'
        exact input_mem_symSet M b
      · rw [dif_neg h0] at ha
        cases ha
    · dsimp only [encCfg, headerSpec, initList]
      rw [List.map_map]
      refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
      dsimp only [Function.comp_apply]
      rcases @eq_or_ne M.tm.K k M.tm.k₀ with h0 | h0
      · cases h0
        rw [dif_pos rfl]
        change ((bitEncode (x, w)).map M.inputAlphabet.invFun).map (symCode M M.tm.k₀) =
          if decide (M.tm.k₀ = M.tm.k₀) = true then
            (bitEncode (x, w)).map (fun b =>
              if b = true then symCode M M.tm.k₀ (M.inputAlphabet.invFun true)
              else symCode M M.tm.k₀ (M.inputAlphabet.invFun false))
          else []
        rw [decide_eq_true rfl, if_pos rfl, List.map_map]
        refine List.map_congr_left fun b _ => ?_
        cases b <;> rfl
      · simp only [dif_neg h0, decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, List.map_nil]
  · -- Clause 2: haltList
    intro v
    dsimp only [encCfg, headerSpec, haltList]
    rw [List.map_map]
    constructor
    · intro heq
      have hlists := (Prod.mk.inj heq).2
      have hk1 := map_eq_map_at_mem (mem_kList M M.tm.k₁) hlists
      dsimp only [Function.comp_apply] at hk1
      rw [dif_pos rfl, if_pos rfl] at hk1
      have hbit : bitEncode v = [v] := rfl
      rw [hbit] at hk1
      dsimp only [List.map] at hk1
      have hcode : symCode M M.tm.k₁ (M.outputAlphabet.invFun v) =
          symCode M M.tm.k₁ (M.outputAlphabet.invFun true) := by
        injection hk1
      have hsym := symCode_inj_on_symSet M (output_mem_symSet M v) (output_mem_symSet M true) hcode
      exact M.outputAlphabet.symm.injective hsym
    · rintro rfl
      refine Prod.ext rfl (List.map_congr_left fun k _ => ?_)
      dsimp only [Function.comp_apply]
      rcases @eq_or_ne M.tm.K k M.tm.k₁ with h1 | h1
      · cases h1
        rw [dif_pos rfl, if_pos rfl]
        rfl
      · rw [dif_neg h1, if_neg h1]
        rfl
  · -- Clause 3: step transition
    intro (c : RawCfg M) hc
    refine ⟨next_good M hc, fun y => ?_⟩
    let evalRow (row : ℕ × ℕ × List (List ℕ × ℕ × List ℕ)) : Option (ℕ × List (List ℕ)) :=
      let pairs := (encCfg M c).2.zip row.2.2
      if (encCfg M c).1 = row.1 ∧ (encCfg M c).2.length = row.2.2.length ∧
          pairs.all (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true
      then some (row.2.1, pairs.map (fun u => u.2.2.2 ++ u.1.drop u.2.2.1))
      else none
    rw [exists_idx_bind_eq_some_iff (allRows M) evalRow y]
    unfold allRows
    constructor
    · rintro ⟨row, hmem, hev⟩
      rcases List.mem_append.mp hmem with hact | hhalt
      · obtain ⟨key, _, rfl⟩ := List.mem_map.mp hact
        dsimp only [evalRow] at hev
        split_ifs at hev with hcond
        · obtain ⟨hl, hv, hP⟩ := (activeRow_fires_iff M hc key).mp hcond
          have hkey : key = ((key.1.1, key.1.2), stkProfile M hc) := by
            rcases key with ⟨⟨kl, kv⟩, kP⟩
            dsimp only at hP
            subst hP
            rfl
          rw [hkey] at hev
          have hout := activeRow_output M hc key.1.1 key.1.2 hl hv
          exact (Option.some.inj hev).symm.trans hout
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hhalt
        dsimp only [evalRow] at hev
        split_ifs at hev with hcond
        · obtain ⟨hl, hv⟩ := (haltRow_fires_iff M c v).mp hcond
          have hout := haltRow_output M c v hl hv
          exact (Option.some.inj hev).symm.trans hout
    · rintro rfl
      cases hl : c.l with
      | none =>
        have hv_mem : c.var ∈ haltKeys M :=
          Finset.mem_toList.mpr (Finset.mem_univ c.var)
        refine ⟨mkHaltRow M c.var,
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c.var, hv_mem, rfl⟩)), ?_⟩
        dsimp only [evalRow]
        have hcond : (encCfg M c).1 = (mkHaltRow M c.var).1 ∧
            (encCfg M c).2.length = (mkHaltRow M c.var).2.2.length ∧
            ((encCfg M c).2.zip (mkHaltRow M c.var).2.2).all
              (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true :=
          (haltRow_fires_iff M c c.var).mpr ⟨hl, rfl⟩
        rw [if_pos hcond]
        exact congrArg some (haltRow_output M c c.var hl rfl)
      | some l₀ =>
        let key₀ : ActiveKey M := ((l₀, c.var), stkProfile M hc)
        have hkey_mem : key₀ ∈ activeKeys M :=
          Finset.mem_toList.mpr (Finset.mem_univ key₀)
        refine ⟨mkActiveRow M key₀,
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨key₀, hkey_mem, rfl⟩)), ?_⟩
        dsimp only [evalRow]
        have hcond : (encCfg M c).1 = (mkActiveRow M key₀).1 ∧
            (encCfg M c).2.length = (mkActiveRow M key₀).2.2.length ∧
            ((encCfg M c).2.zip (mkActiveRow M key₀).2.2).all
              (fun u => u.2.1.zipIdx.all (fun e => (u.1[e.2]?).getD 0 == e.1)) = true :=
          (activeRow_fires_iff M hc key₀).mpr ⟨hl, rfl, rfl⟩
        rw [if_pos hcond]
        exact congrArg some (activeRow_output M hc l₀ c.var hl rfl)

end Compile

end DisjointNPCompiler

theorem OMA.solution :
    OMA.R_DisjointNPPairs_no_complete_disjoint_NP_pair_variants_exists_of_NP_eq_coNP_R2_H1_R1.H2 :=
  fun _R M => DisjointNPCompiler.compile_exists M
