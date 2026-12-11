import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 4 7 8 = true) →
  ¬ (h 2 3 4 = true ∧ h 11 12 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 12 13 = true) →
  h 7 8 10 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 4 7 8 = true) →
  ¬ (h 2 3 4 = true ∧ h 11 12 13 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 11 12 13 = true) →
  ¬ (h 7 8 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 7 8 10 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1454 original clauses, 203
learned clauses, 7067 unit-propagation hints, max 78 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [N D E F], [N O Q R], [P J K M]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D F, .m3T A B D G, .m1F A B E F, .m3F A B E F, .m1T A B F G, .m3T A B F J, .m3F A B F K, .m3F A B J K,
  .m3F A B J O, .m1F A D E F, .m2F A D E F, .m3F A D E F, .m3F A D E G, .m3T A D E G, .m3T A D F G, .m3F A F J K,
  .m3T A G I L, .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m2F B D E I, .m3F B D E I, .m1F B D F J,
  .m2F B D F J, .m1F B D G I, .m1F B D I J, .m1F B E F K, .m2T B E G I, .m3T B E G I, .m1F B E G L, .m1F B E I J
]
private def sp1 : List (OrigSpec) := [
  .m1F B F I J, .m2F B F J K, .m3F B F J K, .m3F B F J M, .m3F B F J O, .m1F B F K O, .m3F B F K O, .m2F B F M O,
  .m3F B F M O, .m1F B G I J, .m3F B G I J, .m1F B J K O, .m3F B K L M, .m1F B K M O, .m3F B K M O, .m1F D E F I,
  .m3F D E F I, .m3F D E F O, .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m2T D E G L,
  .m3T D E G L, .m1F D E I J, .m1T D E I L, .m2T D E I L, .m3T D E J M, .m2F D E J O, .m2F D F G I, .m3F D F G I
]
private def sp2 : List (OrigSpec) := [
  .m2T D F G O, .m1F D F I J, .m1F D G I J, .m2T D G I L, .m3T D G I L, .m2T D G I M, .m3T D G I M, .m2T D G I O,
  .m2T D G I Q, .m3T D G I Q, .m2T D G J L, .m3T D G J L, .m1T D G J M, .m2T D G J M, .m3T D G J M, .m3T D G J O,
  .m1F D I J M, .m3F D I L M, .m2T D I L Q, .m3T D I L Q, .m1T D I M O, .m2F E F G I, .m2T E F G L, .m1F E F I J,
  .m2T E F I L, .m3T E F I R, .m2F E F J K, .m3F E F J K, .m1T E F J M, .m1T E F J O, .m3T E F J O, .m3T E F J R
]
private def sp3 : List (OrigSpec) := [
  .m3F E F K O, .m3F E F K R, .m3T E F K R, .m3F E F K T, .m1T E F M O, .m3T E F M R, .m1F E F O R, .m1T E F O R,
  .m3F E F O R, .m3T E F O R, .m3T E F R T, .m1F E G I J, .m3F E G I J, .m1F E G I L, .m1T E G I L, .m2F E G I L,
  .m2T E G I L, .m3F E G I L, .m3T E G I L, .m1F E G I M, .m2F E G I M, .m2T E G I M, .m3F E G I M, .m3T E G I M,
  .m2T E G I O, .m3T E G I O, .m2T E G I Q, .m1T E G J L, .m2T E G J L, .m3T E G J L, .m3T E G J M, .m1T E G K M
]
private def sp4 : List (OrigSpec) := [
  .m2F E G L M, .m2T E G M O, .m3T E G M O, .m1F E I J M, .m1F E I J O, .m3T E I K M, .m1F E I L M, .m2F E I L M,
  .m3T E I L M, .m2F E I L O, .m3F E I M O, .m3T E I M O, .m2F E J K O, .m3F E J K O, .m2F E J M O, .m3F E J M O,
  .m3F E K L M, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M,
  .m3F F G I M, .m1F F G I O, .m3F F G I O, .m1F F G J M, .m1F F G J Q, .m1F F G K O, .m1F F G M O, .m2T F I J K
]
private def sp5 : List (OrigSpec) := [
  .m1F F I J L, .m1F F I J M, .m1F F I K M, .m1F F I K O, .m3T F I M O, .m1F F I M Q, .m3F F I M Q, .m2F F I M R,
  .m1F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m2F F J K Q, .m3F F J K Q, .m1F F J K R, .m2F F J K R,
  .m3F F J K R, .m2F F J K S, .m3F F J K S, .m2F F J K T, .m3F F J K T, .m1F F J L M, .m2F F J L M, .m2F F J L R,
  .m2F F J M O, .m3F F J M O, .m3F F J M Q, .m2F F J O R, .m2F F J R S, .m3F F J R S, .m1F F K L M, .m3F F K L M
]
private def sp6 : List (OrigSpec) := [
  .m3F F K L O, .m1F F K M O, .m2F F K M O, .m3F F K M O, .m3F F K M Q, .m3F F K M T, .m3F F K O Q, .m1F F K O R,
  .m1T F K O R, .m2F F K O T, .m3F F K O T, .m2F F K R S, .m3F F K R S, .m2F F K R T, .m2T F K R T, .m3F F K R T,
  .m2F F K S T, .m2F F M O R, .m2F F M R T, .m1F F O Q R, .m3F F O Q R, .m3F F O Q S, .m2F F O R S, .m1F F O R T,
  .m2F F O R T, .m2F F O S T, .m2T F Q R T, .m3T F Q R T, .m3F F R S T, .m1F G I J M, .m2F G I J O, .m2F G I J T
]
private def sp7 : List (OrigSpec) := [
  .m3F G I J T, .m1F G I L M, .m1T G I L M, .m2F G I L M, .m3F G I L M, .m1T G I L O, .m2T G I L Q, .m3T G I L Q,
  .m1T G I M O, .m2T G I M O, .m3F G I M O, .m3T G I M O, .m2T G I M Q, .m3T G I M Q, .m2T G I M R, .m1T G I O Q,
  .m2F G J K O, .m3F G J K O, .m2F G J K R, .m3F G J K R, .m3T G J L O, .m2F G J M O, .m3F G J M O, .m2T G J M R,
  .m3F G K L M, .m1T G L M O, .m2T G L M O, .m3T G L M O, .m1T G L M R, .m1T G L Q R, .m3T G L Q R, .m2T I J K L
]
private def sp8 : List (OrigSpec) := [
  .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K R, .m1T I J M O, .m1T I J M Q, .m2T I J M Q,
  .m2T I J M R, .m1F I J Q R, .m2F I K M O, .m2T I K O Q, .m1T I L M O, .m2T I L M O, .m3T I L M O, .m3F I L M Q,
  .m2F I M O Q, .m2T I M O Q, .m3F I M O Q, .m3T I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m2F I M Q R,
  .m2T I M Q R, .m3F I M Q R, .m2F I O Q R, .m1T J K L O, .m1T J K L R, .m1T J K M O, .m2T J K M O, .m1T J K M R
]
private def sp9 : List (OrigSpec) := [
  .m3T J K M R, .m3F J K O Q, .m1T J K O R, .m1F J K Q R, .m2F J K Q R, .m2F J K R S, .m3F J K R S, .m3T J L M O,
  .m1F J L M Q, .m2T J L M Q, .m3T J M O Q, .m2F J M O R, .m2T J O R S, .m2F K L O Q, .m2F K L O R, .m2F K L Q R,
  .m2F K M O Q, .m2F K M O R, .m2F K M O S, .m2F K M Q R, .m2F K M Q S, .m2F K M R S, .m2F K O Q R, .m3F K O Q R,
  .m2F K O Q S, .m3F K O Q S, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m2F K O S T, .m3F K R S T, .m3T K R S T
]
private def sp10 : List (OrigSpec) := [
  .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R, .m1T L M Q R, .m2T L M Q R, .m2T L M Q T,
  .m1F M O Q R, .m1T M O Q R, .m2F M O Q R, .m3F M O Q R, .m2T M O Q S, .m3T M O Q S, .m1F M Q R S, .m1F O Q R S,
  .m2F O Q R T, .m3F O Q R T, .m2F O R S T, .m2T O R S T, .m3F O R S T, .m2T Q R S T, .m3T Q R S T, .k5 A B D G I,
  .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D G Q, .k5 A B D I L, .k5 A B D I O, .k5 A B D I Q, .k5 A B D J L
]
private def sp11 : List (OrigSpec) := [
  .k5 A B D J M, .k5 A B D K M, .k5 A B D L Q, .k5 A B E G I, .k5 A B E G L, .k5 A B E G Q, .k5 A B E I L, .k5 A B E I Q,
  .k5 A B F J L, .k5 A B F O R, .k5 A B G I L, .k5 A B G L Q, .k5 A D E G I, .k5 A D E G L, .k5 A D E G O, .k5 A D E G Q,
  .k5 A D E I L, .k5 A D E I M, .k5 A D E I O, .k5 A D E I Q, .k5 A D E J L, .k5 A D E M O, .k5 A D G I L, .k5 A D G I M,
  .k5 A D G I S, .k5 A D G L Q, .k5 A D G M O, .k5 A D I L Q, .k5 A E F K M, .k5 A E F M O, .k5 A E F R S, .k5 A E F R T
]
private def sp12 : List (OrigSpec) := [
  .k5 A E G I L, .k5 A E I L Q, .k5 A E I L R, .k5 A G I L Q, .k5 A G I M Q, .k5 A G I O Q, .k5 A G I Q R, .k5 A G L M O,
  .k5 A G L O Q, .k5 A G L Q R, .k5 B F I M Q, .k5 B F I M R, .k5 B F I M S, .k5 B F I O Q, .k5 B F J L O, .k5 B F J M O,
  .k5 B F J O Q, .k5 B G I L Q, .k5 B G I M Q, .k5 B G I M R, .k5 B G I O Q, .k5 B G L O Q, .k5 B I J K L, .k5 B I J K R,
  .k5 D E G I L, .k5 D E G I M, .k5 D E G I O, .k5 D E G I Q, .k5 D E G I S, .k5 D E G I T, .k5 D E G J L, .k5 D E G J M
]
private def sp13 : List (OrigSpec) := [
  .k5 D E G K L, .k5 D E G K M, .k5 D E G L O, .k5 D E G L Q, .k5 D E G M O, .k5 D E G M Q, .k5 D E G M R, .k5 D E G O Q,
  .k5 D E I K L, .k5 D E I L O, .k5 D E I L Q, .k5 D E I L R, .k5 D E I M O, .k5 D E I M Q, .k5 D E I M R, .k5 D E I O Q,
  .k5 D E J K L, .k5 D E J L O, .k5 D E J L Q, .k5 D E J M O, .k5 D E J M Q, .k5 D E J O R, .k5 D E L M O, .k5 D E L O Q,
  .k5 D E L O T, .k5 D E M O Q, .k5 D F I L O, .k5 D F I M O, .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q, .k5 D F J L O
]
private def sp14 : List (OrigSpec) := [
  .k5 D F L O Q, .k5 D G I J K, .k5 D G I K L, .k5 D G I L O, .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q, .k5 D G I M R,
  .k5 D G I M S, .k5 D G I O Q, .k5 D G I O R, .k5 D G I O S, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S, .k5 D G J K L,
  .k5 D G J M O, .k5 D G J M Q, .k5 D G L M O, .k5 D G L O Q, .k5 D G M O Q, .k5 D G O R S, .k5 D I J K L, .k5 D I J K Q,
  .k5 D I J K R, .k5 D I L M O, .k5 D I L O Q, .k5 D I L O T, .k5 D I M O Q, .k5 D I M Q R, .k5 D I M Q S, .k5 D I M R S
]
private def sp15 : List (OrigSpec) := [
  .k5 D I O R S, .k5 D J K O Q, .k5 D L M O Q, .k5 E F I L O, .k5 E F I L Q, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R,
  .k5 E F I O Q, .k5 E F J L O, .k5 E F J M O, .k5 E F J M Q, .k5 E F J O Q, .k5 E F J O R, .k5 E F J R S, .k5 E F K M O,
  .k5 E F K O Q, .k5 E F K O S, .k5 E F K R S, .k5 E F L M O, .k5 E F M O Q, .k5 E F M O R, .k5 E F M Q R, .k5 E F M R S,
  .k5 E F O Q S, .k5 E G I J K, .k5 E G I K L, .k5 E G I L M, .k5 E G I L O, .k5 E G I L Q, .k5 E G I M O, .k5 E G I M Q
]
private def sp16 : List (OrigSpec) := [
  .k5 E G I M R, .k5 E G I O Q, .k5 E G J K L, .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R,
  .k5 E G J O Q, .k5 E G K O Q, .k5 E G L M O, .k5 E G M O Q, .k5 E I J K L, .k5 E I J K Q, .k5 E I J K R, .k5 E I J K S,
  .k5 E I L M O, .k5 E I M O Q, .k5 E I M O S, .k5 E I M Q R, .k5 E I M Q S, .k5 E I M R S, .k5 E I O Q S, .k5 E I O R S,
  .k5 E J K O Q, .k5 E J M O Q, .k5 E L M O Q, .k5 E L M O R, .k5 E L M O T, .k5 E L M Q S, .k5 F I J K L, .k5 F I J K O
]
private def sp17 : List (OrigSpec) := [
  .k5 F I J K Q, .k5 F I J K R, .k5 F I J K S, .k5 F K R S T, .k5 F L M O Q, .k5 G I J K L, .k5 G I J K Q, .k5 G I J K R,
  .k5 G I J K S, .k5 G I L M O, .k5 G I L O Q, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L R S, .k5 G I M O Q, .k5 G I M O R,
  .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S, .k5 G I M R T, .k5 G I M S T, .k5 G I O Q S, .k5 G I O Q T,
  .k5 G I O R S, .k5 G I Q R S, .k5 G I Q S T, .k5 G J K O Q, .k5 G J K Q R, .k5 G J K Q S, .k5 G J L M O, .k5 G J L O Q
]
private def sp18 : List (OrigSpec) := [
  .k5 G J M O R, .k5 G J M Q T, .k5 G J M R S, .k5 G J O Q S, .k5 G J O R S, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S,
  .k5 G L M O T, .k5 G L M Q S, .k5 G L M R S, .k5 G L O Q S, .k5 G L O Q T, .k5 G L O R S, .k5 G L O S T, .k5 G L Q R S,
  .k5 G L R S T, .k5 G O Q S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K M O,
  .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T
]
private def sp19 : List (OrigSpec) := [
  .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J M O Q,
  .k5 I J M O R, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q S, .k5 I J O R S, .k5 I J Q R S, .k5 I J R S T,
  .k5 I K O R S, .k5 I K Q S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O T, .k5 I L M Q S, .k5 I L M R S, .k5 I L O Q S,
  .k5 I L O Q T, .k5 I L O R S, .k5 I L R S T, .k5 I M O R S, .k5 I M O S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T
]
private def sp20 : List (OrigSpec) := [
  .k5 I M R S T, .k5 I O Q S T, .k5 I O R S T, .k5 I Q R S T, .k5 L M O Q S, .k5 L M O Q T, .k5 L M O R S, .k5 L M O R T,
  .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T,
  .k5 M Q R S T, .k6 A B D E F R, .k6 A B E F K S, .k6 A B E F O Q, .k6 A B E F O S, .k6 A B E F O T, .k6 A B E F S T, .k6 A B F J K O,
  .k6 A B F J K R, .k6 A B F J K S, .k6 A B F J K T, .k6 A B F J M O, .k6 A B F J R S, .k6 A B F K M O, .k6 A B F K R S, .k6 A B F K R T
]
private def sp21 : List (OrigSpec) := [
  .k6 A B F K S T, .k6 A B F M R S, .k6 A B F O Q R, .k6 A B F O R S, .k6 A B F O R T, .k6 A B F O S T, .k6 A B F R S T, .k6 A B J K S T,
  .k6 A B J O S T, .k6 A B K M O R, .k6 A B K M Q R, .k6 A B K M R S, .k6 A B K O Q R, .k6 A B K R S T, .k6 A B O Q R S, .k6 A B O R S T,
  .k6 A D E F I J, .k6 A D E F J K, .k6 A D E F K O, .k6 A D E F K R, .k6 A D E F K S, .k6 A D E F K T, .k6 A D E F L R, .k6 A D E F M O,
  .k6 A D E F O R, .k6 A D E F O S, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E F S T, .k6 A D E G J T, .k6 A D E G K R, .k6 A D E I J O
]
private def sp22 : List (OrigSpec) := [
  .k6 A D F J K O, .k6 A D F J K R, .k6 A D F M R S, .k6 A D F R S T, .k6 A D G J K O, .k6 A D G J K R, .k6 A E F K O S, .k6 A F J K R S,
  .k6 A F K M Q R, .k6 A F K R S T, .k6 A F O Q R S, .k6 A F O R S T, .k6 A G I J R S, .k6 A K M O Q R, .k6 A K O Q R S, .k6 A K O R S T,
  .k6 B D E F I J, .k6 B D E F J K, .k6 B D E F K O, .k6 B D E F K R, .k6 B D E F K S, .k6 B D E F K T, .k6 B D E F L M, .k6 B D E F L R,
  .k6 B D E F M O, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O R, .k6 B D E F O S, .k6 B D E F O T, .k6 B D E F Q S, .k6 B D E F R S
]
private def sp23 : List (OrigSpec) := [
  .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G I J, .k6 B D E G I M, .k6 B D E G I O, .k6 B D E G J K, .k6 B D E G J O, .k6 B D E G L M,
  .k6 B D E I J O, .k6 B D E I J R, .k6 B D E I J T, .k6 B D E I M O, .k6 B D E I M R, .k6 B D E I O R, .k6 B D E I Q R, .k6 B D E J K O,
  .k6 B D E J K R, .k6 B D E J K S, .k6 B D E J M O, .k6 B D E J M R, .k6 B D E J O R, .k6 B D E K R S, .k6 B D E L M R, .k6 B D F J K O,
  .k6 B D F J K R, .k6 B D F J K T, .k6 B D F J M O, .k6 B D F K O R, .k6 B D F K Q R, .k6 B D F K R S, .k6 B D F M O R, .k6 B D F O Q R
]
private def sp24 : List (OrigSpec) := [
  .k6 B D G I J R, .k6 B D G I J T, .k6 B D G J K O, .k6 B D G J K R, .k6 B D G J K S, .k6 B D G J R S, .k6 B D J K O S, .k6 B D J K O T,
  .k6 B D J K R T, .k6 B D J K S T, .k6 B D J O R S, .k6 B D K R S T, .k6 B E G I J O, .k6 B E G J K O, .k6 B E J K R S, .k6 B E K M O R,
  .k6 B E O R S T, .k6 B F G I J O, .k6 B F G I J R, .k6 B F G I O R, .k6 B F G J K O, .k6 B F G M O R, .k6 B F I M O R, .k6 B F I M Q R,
  .k6 B F J K O R, .k6 B F J K O S, .k6 B F J K O T, .k6 B F J K Q R, .k6 B F J K R S, .k6 B F J K R T, .k6 B F J K S T, .k6 B F J L M R
]
private def sp25 : List (OrigSpec) := [
  .k6 B F J M O R, .k6 B F J M Q R, .k6 B F J M R S, .k6 B F J O Q R, .k6 B F J O R S, .k6 B F J O S T, .k6 B F J Q R T, .k6 B F J R S T,
  .k6 B F K M O R, .k6 B F K M O S, .k6 B F K M Q R, .k6 B F K M R S, .k6 B F K O Q R, .k6 B F K Q R T, .k6 B F K Q S T, .k6 B F K R S T,
  .k6 B F L M Q R, .k6 B F M O Q R, .k6 B F O Q R S, .k6 B F O R S T, .k6 B I M Q R T, .k6 B I O R S T, .k6 B J K R S T, .k6 B J O R S T,
  .k6 B K M O Q R, .k6 B K M Q R S, .k6 B K M Q R T, .k6 B K O Q R S, .k6 B K O Q R T, .k6 B K O R S T, .k6 D F K O Q R, .k6 D G M O Q R
]
private def sp26 : List (OrigSpec) := [
  .k6 D I M Q R T, .k6 D K M O Q R, .k6 E F O R S T, .k6 E G I J Q R, .k6 E G I K O R, .k6 E G I K O T, .k6 E G I K Q R, .k6 E G I K R T,
  .k6 E G I M Q R, .k6 E G I M R S, .k6 E G I O Q R, .k6 E G J K O R, .k6 E I L M Q R, .k6 E I M Q R T, .k6 E K M O Q R, .k6 E L O Q R S,
  .k6 F G I J O R, .k6 F G I J R S, .k6 F G I K Q R, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I M O R, .k6 F G I M Q R,
  .k6 F G I O Q R, .k6 F G J K O R, .k6 F G J K O S, .k6 F G J K O T, .k6 F G J K Q R, .k6 F G J K R S, .k6 F G J K R T, .k6 F G J K S T
]
private def sp27 : List (OrigSpec) := [
  .k6 F G J L Q R, .k6 F G J M O R, .k6 F G J M O S, .k6 F G J M Q R, .k6 F G J M R S, .k6 F G J O Q R, .k6 F G J O S T, .k6 F G J R S T,
  .k6 F G K M Q R, .k6 F G K M R S, .k6 F G K Q S T, .k6 F G K R S T, .k6 F G L M Q R, .k6 F G L O Q R, .k6 F G M O Q R, .k6 F G O Q R S,
  .k6 F G O R S T, .k6 F I K O Q R, .k6 F I L Q R S, .k6 F I M Q R T, .k6 F J K O Q R, .k6 F J K O R S, .k6 F J K O R T, .k6 F J K O S T,
  .k6 F J K R S T, .k6 F J L M Q R, .k6 F J L O Q R, .k6 F J M O Q R, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J O Q R S, .k6 F J O R S T
]
private def sp28 : List (OrigSpec) := [
  .k6 F K L O Q R, .k6 F K M O Q R, .k6 F K M Q R S, .k6 F K M Q R T, .k6 F K O Q R S, .k6 F K O Q R T, .k6 F K O R S T, .k6 J M O Q R T,
  .k6 J M O R S T, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K M O Q R S, .k6 K M O Q R T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K O Q R S T,
  .j44 A G B F D E, .j44 A I B F D E, .j44 A I B F D G, .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I, .j44 A J B F D E,
  .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F G I, .j44 A J B G D E, .j44 A J D E G I, .j44 A J D F E G, .j44 A J E F G I, .j35 A J B D E G
]
private def sp29 : List (OrigSpec) := [
  .j35 A J B D E I, .j35 A J B F G I, .j35 A J F B E I, .j35 A J F D E G, .j35 A J F D E I, .j44 A K B F D E, .j35 A K B D E F, .j35 A K B D E G,
  .j35 A K B D E I, .j35 A K B D F J, .j35 A K F B E G, .j35 A K F B E J, .j35 A K F B G J, .j35 A K F D E G, .j35 A K F D E J, .j35 A K F D G J,
  .j44 A L B F D E, .j44 A L B K D E, .j44 A L B K G I, .j44 A M B E D G, .j44 A M B G D E, .j44 A M B K G I, .j44 A M B K G L, .j44 A M D F E G,
  .j35 A M K B F J, .j35 A M K B F L, .j35 A M K D E F, .j35 A M K D F I, .j35 A M K D F L, .j35 A M K E F J, .j35 A M K G I L, .j35 A O B D E F
]
private def sp30 : List (OrigSpec) := [
  .j35 A O B D F K, .j35 A O B F J K, .j35 A O F B E K, .j35 A O F B G K, .j35 A O K B F J, .j35 A O K D E F, .j35 A O K D E G, .j35 A O K E I M,
  .j44 B J E G D I, .j35 B J F D E G, .j35 B J F D E I, .j35 B J F D F I, .j35 B J F D G I, .j35 B J F E G I, .j35 B J F F G I, .j35 B K D D E F,
  .j35 B K F D E F, .j35 B K F D E G, .j35 B K F D E J, .j35 B K F D G J, .j35 B K F E G J, .j44 B L E J D G, .j44 B L F J D E, .j44 B L F J D G,
  .j44 B L F J D I, .j44 B L F J G I, .j44 B L F K D E, .j44 B L F K D G, .j44 B L F K D I, .j35 B L K D E F, .j35 B L K D E G, .j35 B L K D E I
]
private def sp31 : List (OrigSpec) := [
  .j35 B L K D G I, .j44 B M E G D I, .j44 B M E I D L, .j44 B M E J D G, .j44 B M E J D I, .j44 B M E J D L, .j44 B M E K D I, .j44 B M F J D E,
  .j44 B M F J D G, .j44 B M F J D I, .j44 B M F J G L, .j44 B M F K D G, .j44 B M F K D I, .j44 B M F K D J, .j44 B M F K E I, .j44 B M F K G L,
  .j44 B M G J D I, .j44 B M G K D I, .j44 B M J K D E, .j44 B M J K F J, .j35 B M F D E L, .j35 B M F D I L, .j35 B M F E J L, .j35 B M I D E L,
  .j35 B M K D E F, .j35 B M K D E G, .j35 B M K D E I, .j35 B M K D E J, .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D F J, .j35 B M K D G I
]
private def sp32 : List (OrigSpec) := [
  .j35 B M K D G L, .j35 B M K D I L, .j35 B M K D J L, .j35 B M K E G I, .j35 B M K E I L, .j35 B M K E J L, .j35 B M K F G I, .j35 B M K F I L,
  .j35 B M K F J L, .j44 B O E J D G, .j44 B O F J D I, .j44 B O F L D G, .j35 B O E F J K, .j35 B O F D E G, .j35 B O F D E K, .j35 B O F D G K,
  .j35 B O F D G M, .j35 B O F D I J, .j35 B O F D J K, .j35 B O F D J M, .j35 B O F E G K, .j35 B O F E J K, .j35 B O F E J M, .j35 B O F F J K,
  .j35 B O F G J K, .j35 B O I F J K, .j35 B O J F J K, .j35 B O J F J M, .j35 B O K D E F, .j35 B O K D E I, .j35 B O K D E L, .j35 B O K D G I
]
private def sp33 : List (OrigSpec) := [
  .j35 B O K D J M, .j35 B O K E I M, .j35 B O K F G I, .j35 B O K F I M, .j35 B O K F J K, .j35 B O K F J M, .j35 B O K F K M, .j35 B Q O E I M,
  .j35 B Q O F I M, .j35 B Q O F J M, .j35 B R F D I J, .j35 B R F D J K, .j35 B R F E M O, .j35 B R F G J K, .j35 B R F G M O, .j35 B R K D E F,
  .j35 B R K D F M, .j35 B R K E I O, .j35 B R K E L O, .j35 B R K F I M, .j35 B R K F I O, .j35 B R K F J M, .j35 B R K F L O, .j35 B R O D E F,
  .j35 B R O E I M, .j35 B R O F I M, .j35 B R O F J K, .j35 B R O K M Q, .j44 D L E K G I, .j44 D L F K G I, .j44 D M E G I L, .j44 D M E I G L
]
private def sp34 : List (OrigSpec) := [
  .j44 D M E J G I, .j44 D M E J G L, .j44 D M E K G I, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F I G L, .j44 D M F J E G, .j44 D M F J E I,
  .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K E I, .j44 D M F K G L, .j44 D M F K I L, .j44 D M G I E L, .j44 D M G I I L, .j44 D M G J I L,
  .j44 D M G K I L, .j44 D M J K G L, .j35 D M F G I L, .j44 D O E I G L, .j44 D O F J G I, .j44 D O F M G L, .j35 D O F G I J, .j44 D Q E I G L,
  .j44 D Q J M G L, .j44 D R F J G Q, .j44 D R G I L Q, .j44 D R G M I Q, .j44 D R I M G Q, .j44 D R J L G Q, .j44 D R J M G L, .j44 D R J M G Q
]
private def sp35 : List (OrigSpec) := [
  .j44 D R J M I Q, .j35 D R F J M O, .j35 D R K G L M, .j35 D R K M O Q, .j44 E L F J G I, .j44 E L F K G I, .j44 E M F I G L, .j44 E M F J G I,
  .j44 E M F J G L, .j44 E M F J I L, .j44 E M F K G I, .j44 E M F K G J, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G I I L,
  .j44 E M G J I L, .j44 E M G K I L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M F G I L, .j35 E M K G I L, .j44 E O F J G I,
  .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K I L, .j44 E O F K I M, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L, .j44 E O G M I L
]
private def sp36 : List (OrigSpec) := [
  .j44 E O I M G L, .j44 E O J K G I, .j44 E O L M G I, .j35 E O F G I J, .j35 E O F G I K, .j35 E O F G I M, .j35 E O F G J K, .j35 E O F G J M,
  .j44 E Q F J G I, .j44 E Q F K G I, .j44 E Q F K I M, .j44 E Q F K L M, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M I L, .j44 E Q F O G I,
  .j44 E Q F O G L, .j44 E Q F O I L, .j44 E Q F O I M, .j44 E Q F O J K, .j44 E Q F O J L, .j44 E Q F O J M, .j44 E Q G K L M, .j44 E Q G O I M,
  .j44 E Q G O J M, .j44 E Q I M G O, .j44 E Q I O G I, .j44 E Q K O G I, .j44 E Q K O I M, .j35 E Q F G I K, .j44 E R F J G I, .j44 E R F J I M
]
private def sp37 : List (OrigSpec) := [
  .j44 E R F J I Q, .j44 E R F K G O, .j44 E R F K I M, .j44 E R F K I O, .j44 E R F K L O, .j44 E R F M G O, .j44 E R F M I O, .j44 E R F M J O,
  .j44 E R F M M O, .j44 E R F O G I, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O I Q, .j44 E R F O J K, .j44 E R G K I O, .j44 E R G K L O,
  .j44 E R G K M O, .j44 E R G O I M, .j44 E R G O J K, .j44 E R G O J M, .j44 E R I L G Q, .j44 E R I M G I, .j44 E R J M G Q, .j44 E R J M I Q,
  .j35 E R F G I J, .j35 E R F G I K, .j35 E R F G I O, .j35 E R F G I Q, .j35 E R F G J K, .j35 E R F G J O, .j35 E R F G L M, .j35 E R F G M O
]
private def sp38 : List (OrigSpec) := [
  .j35 E R F G O Q, .j35 E R F I K Q, .j35 E R F I L M, .j35 E R F I M O, .j35 E R F I M Q, .j35 E R F I O Q, .j35 E R F J K O, .j35 E R F J K Q,
  .j35 E R F J M O, .j35 E R F J M Q, .j35 E R F K M Q, .j35 E R F L O Q, .j35 E R F M O Q, .j35 E R K G I L, .j44 E S F R G I, .j44 E S F R I Q,
  .j44 E S F R J K, .j44 E S F R K M, .j44 E S O R J O, .j35 E S F G I J, .j35 E S F G I O, .j35 E S F G I R, .j35 E S F G M R, .j35 E S F I M R,
  .j35 E S F J K R, .j35 E S F J M R, .j35 E S F K M R, .j44 E T F R J K, .j35 F M K G I L, .j35 F M K G J L, .j44 F O L M G I, .j35 F O K G I L
]
private def sp39 : List (OrigSpec) := [
  .j35 F O K G I M, .j35 F O K G J K, .j35 F O K G J M, .j44 F Q K O I M, .j44 F Q K O J M, .j44 F Q M O I M, .j44 F Q M O J M, .j44 F Q M O K M,
  .j35 F Q O G I K, .j35 F Q O G I L, .j35 F Q O G I M, .j35 F Q O G J K, .j35 F Q O G J L, .j35 F Q O G J M, .j35 F R K G I M, .j35 F R K G I O,
  .j35 F R K G I Q, .j35 F R K G J O, .j35 F R K G L O, .j35 F R K G M O, .j35 F R K G O Q, .j35 F R K I L M, .j35 F R K I M O, .j35 F R K I M Q,
  .j35 F R K J K Q, .j35 F R K J L M, .j35 F R K J L O, .j35 F R K J L Q, .j35 F R K J M O, .j35 F R K J M Q, .j35 F R K J O Q, .j35 F R K L O Q
]
private def sp40 : List (OrigSpec) := [
  .j35 F R K M O Q, .j35 F R M K M Q, .j35 F R O G I M, .j35 F R O G J K, .j35 F R O G J M, .j35 F R O I M Q, .j35 F R O J M Q, .j35 F R O K M Q,
  .j44 F S O R G I, .j35 F S K G Q R, .j35 F S K I M O, .j35 F S K I M R, .j35 F S K J L R, .j35 F S K J M O, .j35 F S K J M R, .j35 F S K M Q R,
  .j35 F S K O Q R, .j35 F S O G I K, .j35 F S O G J K, .j35 F S O I M R, .j35 F S O J K Q, .j35 F S O J K R, .j35 F S O J M R, .j35 F S O K M R,
  .j35 F S O K Q R, .j35 F S Q J K R, .j35 F S R G I K, .j35 F S R G J K, .j35 F S R I M Q, .j35 F S R J K O, .j35 F S R J K Q, .j35 F S R J K R
]
private def sp41 : List (OrigSpec) := [
  .j35 F S R J M Q, .j35 F S R K M Q, .j35 F S R K O Q, .j35 F S R M O Q, .j44 F T R S G I, .j44 F T R S J K, .j35 F T K G I J, .j35 F T K I M O,
  .j35 F T K J K R, .j35 F T K J K S, .j35 F T K J M O, .j35 F T K J Q R, .j35 F T K M R S, .j35 F T K O R S, .j35 F T M J K O, .j35 F T M O R S,
  .j35 F T O J K O, .j35 F T O J K R, .j35 F T O J K S, .j35 F T O M O S, .j35 F T R G I J, .j35 F T R I Q S, .j35 F T R J K O, .j35 F T R J K Q,
  .j35 F T R J K R, .j35 F T R J K S, .j35 F T R J O S, .j35 F T R J Q S, .j35 F T R J R S, .j35 F T R K O S, .j35 F T R K Q S, .j35 F T R K R S
]
private def sp42 : List (OrigSpec) := [
  .j35 F T R O Q S, .j35 F T R O R S, .j35 F T S G L M, .j35 F T S I Q R, .j35 F T S J K O, .j35 F T S J K R, .j35 F T S J O R, .j35 F T S K M Q,
  .j35 F T S K O Q, .j35 F T S O Q R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O L M I J, .j44 G Q I M L O, .j44 G Q I O M O, .j44 G Q J K L O,
  .j44 G R I M L Q, .j44 G R J K I Q, .j44 G R J K L M, .j44 G R J K L O, .j44 G R J K L Q, .j44 G R J M I Q, .j44 G R K O J K, .j44 G R L M I Q,
  .j35 G R J L O Q, .j35 G R J M O Q, .j35 G R O K M Q, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O
]
private def sp43 : List (OrigSpec) := [
  .j44 I R J K L Q, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J K O Q, .j44 I R J L M Q, .j44 I R J O L Q, .j44 I R J O M Q, .j44 I R K O L Q,
  .j44 I R K O M Q, .j44 I R L M O Q, .j35 I R J L M Q, .j35 I R J L O Q, .j35 I R J M O Q, .j44 I S J K L R, .j44 I S J K M Q, .j44 I S J K M R,
  .j44 I S J K O Q, .j44 I S J O M Q, .j44 I S J O M R, .j44 I S J Q L O, .j44 I S J R M Q, .j44 I S J R O Q, .j44 I S K O M R, .j44 I S K Q M O,
  .j44 I S K Q M R, .j44 I S K R M Q, .j44 I S K R O Q, .j44 I S M O Q R, .j35 I S J O Q R, .j44 I T J K O Q, .j44 I T J K Q R, .j44 I T J K R S
]
private def sp44 : List (OrigSpec) := [
  .j44 I T K O Q R, .j44 I T K O Q S, .j44 I T K Q O S, .j44 I T K R O Q, .j44 I T K R Q S, .j44 I T K S O Q, .j44 I T K S Q R, .j44 I T M O Q R,
  .j44 I T M O R S, .j44 I T R S O Q, .j35 I T J M Q R, .j35 I T J M Q S, .j35 J R K L O Q, .j35 J R K M O Q, .j35 J S K L M R, .j35 J S K M O Q,
  .j35 J S K O Q R, .j35 J T K M Q R, .j35 J T K O R S, .j35 K R Q M O Q, .j44 K S O R M Q, .j35 K S O M Q R, .j35 K S Q M O Q, .j35 K S R M O Q,
  .j44 K T Q S M O, .j44 K T R S L O, .j44 K T R S M O, .j44 K T R S M S, .j44 K T R S O Q, .j44 K T R S O S, .j35 K T O M Q R, .j35 K T O M R S
]
private def sp45 : List (OrigSpec) := [
  .j35 K T Q M O S, .j35 K T R M O Q, .j35 K T R M Q R, .j35 K T R M Q S, .j35 K T R O Q S, .j35 K T R O R S, .j35 K T S M O Q, .j35 K T S O Q R,
  .j44 L S M O Q R, .j44 L S M R O Q, .j44 L T M O R S, .j44 L T R S O Q, .j44 M T R S O Q, .j44 M T R S O R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.node (.leaf sp3) (.leaf sp4)))) (.node (.node (.leaf sp5) (.node (.leaf sp6) (.leaf sp7))) (.node (.leaf sp8) (.node (.leaf sp9) (.leaf sp10))))) (.node (.node (.node (.leaf sp11) (.node (.leaf sp12) (.leaf sp13))) (.node (.leaf sp14) (.node (.leaf sp15) (.leaf sp16)))) (.node (.node (.leaf sp17) (.node (.leaf sp18) (.leaf sp19))) (.node (.leaf sp20) (.node (.leaf sp21) (.leaf sp22)))))) (.node (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.node (.leaf sp26) (.leaf sp27)))) (.node (.node (.leaf sp28) (.node (.leaf sp29) (.leaf sp30))) (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))))) (.node (.node (.node (.leaf sp34) (.node (.leaf sp35) (.leaf sp36))) (.node (.leaf sp37) (.node (.leaf sp38) (.leaf sp39)))) (.node (.node (.leaf sp40) (.node (.leaf sp41) (.leaf sp42))) (.node (.leaf sp43) (.node (.leaf sp44) (.leaf sp45))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N I M O,P J K T,P D E G,N E I L,N B F G,N B K M,N F J M,N M O Q],[k A A J,k A A K,k A A M,k B S L,k D B S,k A B T,k A A D,k A L G,k F A J,k E A I,k B J R,k F G I,k E L R,k B I L,k D M J,k E T I]), ([P J K O,P D E G,P K O T],[k A A A,k A A B,k A A G,k A A J,k A A K,k D D O,k E D J,k A L S,k E R I,k E I K,k D A T]),
  ([N B F J,P B D I,P Q R T,P M Q R,P D I M,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k E T I,k D D O,k E R I,k B A T,k D I F,k D I G,k E K M,k A L S,k D A T,k E L L,k E L A,k G M O,k D B E,k D J F,k E T L,k E I K,k F S T,k D I L,k E E L]), ([N E G I,N I M Q,P Q R T,P M Q R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A Q,k A A F,k D R S,k A A D,k B A T,k D I F,k D I G,k E L L,k E F J,k E L A,k G M O,k D D J,k D J F,k D J T,k F B E,k F A L,k F S L,k A J T,k B M G,k A F F,k A J R,k G O Q,k A G A,k D I L,k B I L,k E F L,k E L D,k F S R,k B S L,k G O R,k F E D,k B T K,k G O O,k G L S]),
  ([P B F J,N I M Q,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k D D O,k D E D,k A A F,k A D T,k D R S,k B A T,k D I F,k D I G,k D I I,k G O S,k D R R,k B B E,k E L L,k G M O,k B F A,k D S T,k B T E,k D J O,k D G D,k D J F,k E D J,k E E M,k E E E,k D I L,k F L G,k A R E,k E F L,k D F I,k F E D,k G K O,k F J F,k F J G,k A Q B,k D M J,k D E O,k B J M,k A Q A,k F E A,k D Q D,k E L S,k F K K,k B O M]), ([N F J M,N B F J,N I M Q,N D E L,P E G I,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k D E D,k D R S,k A A D,k F J F,k F J G,k B R E,k A F F,k E R L,k B I G]),
  ([N G I M,N I M Q,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A T M,k B R E,k D E S,k G O T,k D E D,k A A F,k A A D,k D I F,k D I G,k D F I,k E R L,k E L L,k E F J,k E L A,k G K O,k B I G,k D D J,k D G D,k A Q B,k F A L,k A Q A,k A F F,k D S D,k F J L]), ([N I M Q,P Q R T,N Q R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k G Q B,k D R S,k B A T,k D I F,k D I G,k G O S,k B B E,k E L L,k E L A,k F J F,k D J O,k D J F,k F J J,k D R T,k D S D,k F S R,k G E J,k G E K,k G L F,k F L G,k D F I]),
  ([P Q R T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B A R,k B S E,k D B L,k D D O,k D E D,k D I B,k A A F,k A A D,k B G S,k A A E,k D I F,k D I G,k B A Q,k A L S,k D R R,k E L J,k B G R,k G Q D,k E L L,k B F R,k D D J,k D G D,k D L B,k D L I,k E F B,k E F R,k E G M,k E I F,k E K A,k G I T,k G L J,k G M O,k G M T,k F A F,k A G R,k A L E,k A S S,k F J E,k E K G,k A S R,k D T J,k G E E,k E I O,k B I R,k A F F,k A S Q,k B J R,k D S D,k D A T,k E B G,k B I G,k D Q M,k E A S,k B M G,k B Q T,k E G D,k E G F,k G J G,k G K J,k E K E,k B R I,k B S S,k F K I,k E L D]), ([N K O Q,P I O R,P E G I,N D G I,P K O T,N I K Q],[k A A A,k A A J,k A A K,k A A M,k B B K,k D I L,k B R I,k G F E,k F Q J,k D S R]),
  ([N E F R,N K R S,N D G I,P I M Q,P F I O,P I M O,P E G I,P I O R,P E L M,P M Q R],[k A A A,k A A B,k A A G,k A A O,k F Q J,k B Q S,k B A R,k A A F,k B R I,k F Q G,k B A Q,k G J L,k B Q T,k D L B,k F Q I,k G K J]), ([P M Q R,P F K O,P I M O,P A E F,P R S T,N D G I,P I M Q,P E G I,P E L M,P K O T,P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F A,k E G G,k A R J,k B Q S,k G I T,k B A R,k A A F,k A M Q,k A O I,k D I I,k A F D,k B K F,k A R I,k E K G,k B A Q,k A O A,k B F A,k A B M,k D S M,k B Q T,k F L A,k E G E,k G J E,k E K Q,k D L E,k B D B,k G Q F,k G Q G,k E K B,k D Q J,k D Q K,k D I O,k G D T,k G F M,k D L B,k D L G,k G I M,k G K F,k G D O]),
  ([N M Q R,N Q R S],[k A A G,k A A O,k D L I,k A A F,k B G J,k B F T,k B G K]), ([P J K Q,N I K Q,P I O S,P I M O,N F R T,N F R S],[k A A G,k A A K,k A A F,k G D O,k G F F,k G K F,k G K T,k D L G]),
  ([N D G I,N E F K,N F R S,P E G I,N F R T,P R S T,P I M Q,P K O T],[k A A A,k A A B,k A A G,k A A K,k A A M,k A A O,k A F A,k B A R,k A F O,k A A F,k G F E,k A A E,k B A Q,k A F Q,k D I M,k G Q J,k B Q T,k B F E,k B D I,k E G G,k G D J,k E G E,k A G E,k B K F,k B R D,k A G D,k A B O,k B B M,k A B J,k B B O,k A G S,k A F J,k B Q E,k G Q I,k F K I,k B R I,k B R K,k G Q K,k G I M,k D L B,k D L D,k G J R,k G L D,k G F I]), ([N M O Q,N L M Q,N J R S,P I M Q,N D E G,P D G I,N E F K,N F K M,N K R T,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k D E D,k A A F,k A A D,k D G D,k D L B,k F J L,k G O B,k A F G,k D L K,k A F F,k G K B,k B I G,k E A R])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F K O,N J K Q,N E F K,N F R T,N F R S,P M Q R,P I M Q,N J R S,P D G I,P K O Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S F,k D E E,k D I S,k G I T,k D I B,k A A F,k A B T,k A A D,k D I F,k D S T,k G F G,k A Q R,k E A G,k A R A,k F J D,k A F S,k D E I,k G I K,k G Q M,k E F G,k G I M,k B Q K,k E D F,k G D L,k D D M,k D G I,k D L K,k F A L,k F J L,k G F O,k A F F,k B J M,k F L J,k B I G,k B O L,k E R L,k E L S,k D M G]), ([N J K Q,N E F K,P E G I,P M Q R,P I M Q,N F R S,N F R T,P K O Q,N J R S,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k G Q O,k D B M,k D I S,k D I B,k A A F,k D I F,k A R E,k E E L,k E F O,k G D T,k G F O,k A D T,k D L B,k D L M,k E R J,k E K S,k E K R,k G I L,k F F M,k B O I,k D E I,k F J M]),
  ([P I M Q,P K O Q,P E G I,N F R S,N F R T,P R S T,P F J R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G F L,k B A R,k D B L,k D E D,k A A F,k A B T,k A A D,k B F F,k E K B,k E L Q,k D I F,k D I J,k B F E,k D I O,k D I Q,k G Q J,k G I T,k G J B,k A O Q,k B E B,k A Q F,k D S A,k E G A,k D S F,k G Q L,k D A A,k G Q Q,k A O M,k E D K,k G D O,k G F F,k A O L,k E R J,k E R L,k B F B,k B F G,k E A L,k B I G,k B I I,k D L B,k E F Q,k E K S,k A Q O,k F G K,k F F M,k B A I,k D G F,k D G G,k D G I,k D E I,k G M R,k G M G,k E G L,k D G O,k G F K,k B O I,k G K A]), ([P J K Q,N F K M,N I M Q,P E G I,N F R S,P K Q R],[k A A A,k A A J,k A A K,k A A M,k A A Q,k G A G,k G D O,k D I J,k D S A,k B F B,k F J J,k D E T]),
  ([N E F K,P M O Q,N I M Q,P R S T,P E G I,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B T,k A I T,k D B L,k D D O,k D E D,k D I A,k A A F,k A B T,k D S Q,k D S R,k D I F,k D I G,k D I J,k D R R,k D S T,k G F Q,k E F G,k E K S,k G M A,k B T D,k B F D,k D I T,k G M F,k A Q Q,k F J J,k G Q S,k F A M,k G F G,k F J D,k D E T,k D F A,k D E I,k G O A,k F J M,k D G S,k D L M,k G I L,k B O I,k B Q J,k D T L,k E R J,k F B F,k F M I,k D M G,k B J O,k E L S]), ([P M O Q,N I M Q,P E G I,P R S T,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q T,k D E D,k D I A,k A A F,k D R S,k F E Q,k D I F,k D S A,k D S D,k D S T,k A I Q,k E F G,k G A R,k A O Q,k A E L,k F A G,k D I T,k G J A,k A J D,k F K L,k D O M,k G E L,k B L D,k D F E,k E O E,k E O T,k B J M,k D E I,k F K M,k G I O,k D G J,k G O I,k E Q E,k B L G]),
  ([P O R S,P K O R,P R S T,P E F R],[k A A J,k A A M,k E F M,k D S R,k F D L,k G F S,k A J I]), ([N F K R,N M O Q,P E G I,P F I M,P M O R],[k A A A,k A A J,k A A K,k A A M,k A A Q,k G A E,k D R S,k B A T,k D E O,k D J F,k F J F,k G A L]),
  ([P K O Q,P E F R,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B L,k D D O,k D E D,k A A F,k D R S,k D S Q,k D S R,k B F F,k D I F,k D R R,k D S T,k A I Q,k G R B,k G Q R,k D L E,k B T E,k G R A,k D G D,k D L B,k G R D,k G D T,k D S A,k G F Q,k A R A,k D I T,k F J J,k F J L,k D E O,k B J M,k E D E,k F K K,k B O M,k E L S,k E R J,k D M G]), ([N G I M,N I M Q,P R S T,P J K O,N D E G,P G L M,P E F R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B R E,k D E T,k D E D,k A O K,k D L S,k D S Q,k F F F,k D I G,k A O J,k G D S,k D R T,k F J L,k A F G,k B J M,k A F F,k B I G,k E R L,k E D G,k F B L,k G M B,k D O Q,k E B R,k E Q Q,k A J F]),
  ([N I M Q,P E F R,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G Q E,k G R A,k G R E,k D B L,k D E D,k A A F,k D S Q,k D S R,k D I G,k D K O,k D I L,k A J K,k D S T,k D G D,k D L B,k A O K,k G R F,k A O J,k F J T,k D R T,k F J J,k A R B,k G B F,k G D S,k D S K,k D K Q,k F L E,k G F O,k G F R,k D F M,k F M A]), ([P F K M,P G L M,P I M Q,P E G I,N F R T,P O Q S,N L M Q,P J M Q,P M Q R,N F R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k D B L,k D E D,k A M Q,k A O G,k A A D,k A M T,k E D S,k G B E,k G D R,k A O E,k E R J,k D S K,k D L K,k G F D,k G F R,k F L Q,k F L T,k B R M,k F F Q,k E R L,k B I G]),
  ([N E F O,P Q S T,P E G I,P R S T,P E F R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A J I,k G R E,k G R G,k B A R,k D E D,k D I D,k A A F,k A B T,k D L S,k D S Q,k D S R,k A A E,k B A T,k D I G,k D I I,k D I L,k B A Q,k B E M,k G F B,k G F S,k G Q J,k B E R,k A O K,k G F E,k B F R,k G L K,k D L E,k D G D,k D L B,k A O J,k D J J,k B E S,k G F R,k G R I,k E A K,k E D G,k F L Q,k F G K,k B I G,k E R L,k B Q T,k B R M,k E G B,k G K S]), ([P E F O,P B O R,P R S T,P F M R,P A D E],[k A A G,k A A M,k A A F,k D Q G,k E Q Q,k A R S,k D O Q,k D L E]),
  ([P E F R,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R E,k G R G,k D D O,k D E D,k D I D,k A A F,k D S Q,k D S R,k F F F,k A A E,k D I G,k D I I,k D I J,k D I L,k D R R,k D S T,k B E M,k G Q J,k B E R,k A O K,k G D M,k A I I,k B F R,k B D I,k B F A,k G I T,k D G D,k D L B,k A O J,k B E T,k A O F,k B E B,k D R T,k D L G,k E G A,k G F J,k B B F,k G R I,k F J L,k B J M,k G R K,k F L A,k G R J,k G J S,k D L K]), ([P I M Q,N F R T,P E G I,P R S T,N I J O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k D B L,k D E D,k D I D,k A A F,k A M Q,k A B T,k A A D,k A A E,k D I G,k D I I,k A J K,k F Q G,k G Q J,k B D I,k G I T,k G J E,k B D F,k A O R,k E K G,k F Q L,k B B I,k A O Q,k A Q K,k G Q R,k B B F,k A I S,k G F S,k B E M,k B E R,k D F K,k B T R,k D L E,k B F R,k B D A,k D D J,k D G D,k D L B,k A O A,k B D B,k B E S,k G R I,k G Q G,k E A K,k E D G,k F G K,k E R L,k B I G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P I M O,P A D E,N I M Q,P B F J,P M O R,N E F R],[k A A A,k A A B,k A A K,k A A M,k F R A,k G I S,k D D O,k B O M,k D M G,k D O R,k E L S,k B T E,k E D E]), ([N E F K,P O Q S,P R S T,N I M Q,N O R S,P D G I,N F K M,P G L M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B K L,k B T Q,k F J L,k F J J,k G R G,k D B L,k D D O,k D E D,k A A F,k A I K,k A A D,k A T M,k D R R,k D S T,k D L E,k A T L,k B T E,k A F G,k B J M,k B O D,k A F F,k A B I,k F Q Q,k B I G,k A T G,k E R L,k D F G,k A D T,k G R O,k A D S,k D E O,k D R M,k G M F,k E Q K,k E D L,k E E Q,k G J A,k G L M,k F O A,k B Q O,k B T J,k B O Q,k E Q G,k E M R,k E L S,k A B F,k F F B,k D O M]),
  ([P B F J,P K R S,P R S T,P E F K,N F M O,N O R S,N E I Q,N J K S,P O Q S,P A E F,P E G I,N A K M,P F J M,N B K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B E E,k E Q G,k E Q M,k D B Q,k D E G,k G J R,k B A R,k A A F,k A B T,k F A G,k A A T,k A I F,k D S T,k D J D,k F A O,k F K L,k B J F,k B T G,k F B G,k D F G,k B Q Q,k F J B,k G L L,k D E J,k G I Q,k D G M,k F K M,k B J M,k E O E,k D O M,k F E S,k F F B,k B O Q,k E L S]), ([P O Q S,P G L M,P E G I,N F R T,P R S T,N O R S,P D G I,N I M Q,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k G R Q,k D B L,k D D O,k D E D,k A A F,k D R S,k A A D,k D I F,k B K O,k A I J,k A I S,k D S D,k E R Q,k D R R,k D S T,k D L E,k F R R,k B T E,k G J R,k A M E,k G R D,k B T G,k G A A,k D R M,k E F G,k E L M,k G A R,k G L Q,k G M F,k A M I,k B O B,k F A G,k B T J,k B E E,k E B K,k G A B,k A K R,k F K L,k F A L,k A T Q,k B L D,k D F G,k D F J,k F R Q,k G R R,k E R J,k E R L,k B O Q,k B I G,k F O E,k A F F,k F I T,k G E L,k F K M,k D K E,k G O I,k D G M,k E Q O,k G I Q,k D E J]),
  ([N B F J,N O Q S,N F R T,P E G I,P M Q R,N F K M,P G L M,N D F O,N I M Q,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B L,k D E D,k A A F,k A B T,k A A D,k B A T,k D I F,k D I G,k E R J,k E R L,k F I E,k D L B,k B O M,k B I G,k B I J,k D J L,k E F G,k A K A,k A F R,k A K R,k F A L,k A F F,k G Q A,k F J L,k F A O,k D S A,k D S D,k G A B,k G A M,k G A O,k D G S,k D J J,k F I B,k G O A,k D F E,k G E G,k G J A]), ([P G L M,N O R S,P E G I,N F R T,P D G I,N E F O,P R S T,N F K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k D B L,k D E D,k A B T,k D R S,k A A E,k D I G,k A J K,k D S T,k F L A,k G Q J,k D J M,k G R M,k F Q M,k G R S,k D A G,k D G A,k E A Q,k G R T,k E E A,k F K F,k D F E,k G J A,k A O R,k E D M,k A O Q,k A I S,k F J J,k F J L,k D E T,k B M T,k G O A,k G G M,k D L M]),
  ([N O Q S,P I L M,N E F R,N D E G,N G L M,P M Q S,P B F J,N F R T,P R S T,N J K Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A T A,k B G L,k D D R,k A A F,k A D T,k D I F,k D I G,k A T B,k B G M,k D R R,k B A K,k E E I,k E F G,k A T D,k D G K,k D F E,k G I L,k G J A,k B T A,k A O R,k D M G,k E D M,k F B F,k A O Q,k G O A,k A I S,k D G S,k F J M,k F Q R,k B O I,k B J O,k E L S]), ([P B F J,P L O R,P R S T,N G L M,N F R T,N J K Q,N I M Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R G,k D E E,k B A R,k A A F,k D R S,k D I F,k D S T,k D G D,k D J D,k E F G,k F B G,k B T I,k F J B,k A S T,k D E I,k D E T,k G S B,k G M F,k E D L,k G I Q,k G L L,k D E J]),
  ([P O Q S,N G L M,P E G I,N F R T,P R S T,N D E I,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k B A R,k D E D,k A A F,k D I F,k B A K,k D G D,k D J D,k G G L,k D G M,k E F G,k G E A,k G M E,k G M F,k G R M,k F A G,k G D O,k B F O,k E K G,k G F Q,k F K L,k G S D,k A R M,k G I Q,k G J A,k D F G,k B O I,k B M B,k B O Q,k F O E,k G E L,k D G J,k F Q T,k G A I,k D E I,k E S I]), ([N J K R,P J O Q,P E G I,N O Q S,N F R T,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k D I T,k D R S,k G J A,k G F Q,k D F E,k G A O,k F K F]),
  ([N O R S,P D G I,P R S T,N F R T,P E G I,N E F O,N F K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A S L,k G R L,k G S A,k D B L,k D E D,k D I A,k A A F,k D I F,k A J K,k F L A,k A Q Q,k B A K,k D G D,k D J M,k G R M,k D G M,k G M A,k F Q M,k G Q S,k G S D,k E R J,k G S E,k D G A,k D G K,k G S F,k G I L,k A O R,k B O I,k A O Q,k A I S,k F J D,k F J M,k D E I]), ([P J K R,P O R S,P R S T,P D G I,N I M Q,N F O R,N E F O,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k G Q E,k F O M,k D B L,k D E D,k A A F,k A O R,k E K G,k D I F,k D I G,k D I J,k D K O,k A I J,k F J T,k D S T,k A Q K,k E L O,k B F D,k G B F,k B D T,k D G E,k D F A,k F J L,k F O K,k B J M,k B O M,k E O B,k E R J,k E Q S,k F F J,k D O Q]),
  ([P A B F,P B F J,P O R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k D M F,k D M J,k D R S,k D I M,k G L T,k D R Q,k B T M,k E R B]), ([N B K O,P D E I,N A B F,P F I M,N D E G,N M O S,P G L M,P J M O,P B F J,P B M O],[k A A J,k A A K,k A A M,k F E D,k A E M,k D R S,k F A J,k F J G,k D B T,k B J M,k F E A,k E L S]),
  ([P D E I,P B F J,P R S T,P F I M,P E G I,N F R T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B I B,k G F S,k G S J,k B S E,k D B L,k D E D,k A A F,k A D T,k D R S,k A A E,k B A T,k D I F,k D I I,k A S G,k B G T,k B J I,k A F I,k D S T,k A D S,k G Q J,k E L O,k B G G,k D G E,k D J G,k D T T,k A I L,k D A B,k A E F,k G F A,k G S K,k A E K,k E F M,k D I M,k D T Q,k E D J,k F J T,k F K A,k G M Q,k B J M,k D F A,k E L S,k E M R,k F F I,k A B G,k D O Q]), ([N G I M,P B E I,P R S T,N F R T,P O R S,P E I M,N I M R],[k A A A,k A A K,k A A Q,k D F A,k D F B,k D I F,k D I I,k A R T,k E L O,k G M Q,k D E Q,k G E O,k F D S,k D I M,k E F M])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P B F J,P O R S,P R S T,N F K M,P E G I,N F R T,N E F O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k G S J,k G R L,k G F S,k D D O,k D E D,k D R S,k A A E,k B A T,k D I F,k B K Q,k A S B,k D R R,k F L A,k E L O,k A A T,k F L Q,k G R M,k D J G,k D F I,k B T E,k F O L,k G S L,k B J F,k B O M,k F O K,k G S M,k F J F,k F J J,k A Q I,k F E D,k A I R,k E F M,k A O J,k D I M]), ([P D G I,N F K M,N E F O,N F R T,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A S L,k G R L,k G S G,k D B L,k D E D,k A A F,k A A D,k A A E,k B A T,k D I F,k D I J,k A S E,k B G Q,k G F S,k G S O,k F L A,k E L O,k F R S,k A S D,k E R J,k E R L,k G R M,k D G E,k D J G,k D K A,k F L Q,k A A S,k B I G,k G S I,k F K E,k D F I,k D J A,k F O L,k A R M,k F I F,k B J K,k D G Q,k E T J,k G I R,k G E J,k B O J,k G O J,k F O J,k D E M]),
  ([N F K M,N F R T,P E G I,P R S T,N E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S L,k G R L,k G S Q,k D E D,k D R S,k A A E,k D I G,k A J J,k F R O,k A F O,k D S T,k F L A,k G Q J,k B K G,k G R M,k A B M,k B Q L,k B R E,k F J J,k F J T,k F L D,k A I S,k A J A,k E O E,k F S K,k D O J,k G K Q,k F A G,k B R O,k F M O,k F O I,k A O Q,k G E M,k G J A,k D K K,k B R I,k G R D,k F K L,k G A R]), ([N F R T,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A O,k A A Q,k A S L,k G R L,k G S R,k D E D,k A A E,k D I G,k D I I,k F L A,k G Q J,k A R B,k G D S,k G R M,k B F A,k D E T,k D K Q,k F J T,k G F O,k F R F,k D I S]),
  ([N O R S,N A F K,P E J K,P R S T,N B F K,P F K O,N M O Q,N G I L,P G I M,N E F R,P E G M,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D J R,k D D O,k A A F,k E R T,k A D T,k A A D,k B A T,k F R E,k A L S,k D L B,k D L E,k D J F,k D I L,k F Q Q,k E I S,k F R G,k G D T,k B S B,k A F L,k F F R,k A G O,k B Q I,k B I F,k B K E,k E T A,k E M G,k E O K,k D O E,k E Q A,k F E L]), ([P F K M,P G I M,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A K E,k F L D,k G R L,k D B L,k A A F,k A A D,k A A E,k D I F,k D I G,k F J T,k A J K,k G Q J,k A R A,k B B J,k E K S,k D R G,k E E J,k F R J,k G B F,k A O I,k B S L,k D J T,k E R T,k F K E,k G S T,k D R K,k E F A,k E K Q,k E L E,k B Q D,k D I M,k A L L,k F D D,k F L E,k F B O,k B R Q,k F F T,k F G B,k B K E,k B I L,k E M B,k E T E,k E Q T]),
  ([P O R S,P G I M,N E F O,P R S T,P E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q E,k A K E,k F L D,k G R L,k G S S,k G T A,k A A F,k D R S,k A A D,k A A E,k B A T,k D I F,k D I G,k A K B,k A S J,k F J J,k F J F,k G Q J,k E L O,k A S K,k A I R,k D S D,k F R J,k D J G,k D K A,k A R O,k G E M,k A Q I,k G E J,k F K E,k G E G,k A S A,k F O I,k A O J,k G L G,k G O J,k F L Q,k D I M,k B R O,k D E M,k D F I,k E F M,k F O J,k F O L,k A E O,k F A J,k F A Q,k B O J,k B I G,k G I R,k F I F,k D G Q]), ([N G I L,P O Q S,N M R S,N F K R,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k D E J,k D D O,k A A F,k G O I,k D R R,k D E I,k B T A,k G A D]),
  ([P G I M,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A K E,k F L D,k G R L,k G S S,k G T A,k G T B,k B A R,k A M G,k A A F,k A B T,k D R S,k A A D,k B A T,k D I F,k A K B,k F J J,k D K K,k A M F,k D J D,k F J F,k A I S,k D S D,k G R D,k A R O,k D R M,k E F G,k G A R,k G E G,k F A G,k F A J,k D I T,k G J A,k F K L,k B O Q,k B L D,k B M B,k B R I,k D F E,k D F G,k E Q D,k F A Q,k F O E,k D O M,k B I G,k G E L,k F E R,k D J K,k F I D,k F F D,k D G M,k G I Q,k G T D,k E Q O,k E S I,k D K E,k G A I]), ([P G I L,N G I M,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S S,k A T B,k A J S,k G R L,k B A R,k D I A,k A A F,k D R S,k D I F,k A J Q,k B A K,k D G D,k D G E,k D J D,k F J B,k B A J,k E F G,k E K S,k E L O,k A T G,k A E L,k F A G,k A Q Q,k D F G,k E S Q,k F J D,k A I S,k D S D,k G A I,k D G J,k G J I,k G E L,k B O Q,k F O E]),
  ([P M R S,N D E I,P I O R,N F K R,N E F M,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I J,k B F D,k E K G,k G J A,k B O Q,k F O A,k F O E,k D S D,k G E L]), ([N D E I,N F K R,P R S T,N O R S,N G I L,P D G I,N G I O,P M O Q,N G I M,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D F G,k B O M,k D E D,k A A F,k D R S,k A A D,k G A R,k D I F,k A S M,k D E I,k E F G,k A L F,k F A G,k F A L,k G T G,k D F A,k D F T,k F M Q,k F M T,k A O Q,k D I T,k G J A,k G L M,k D F E,k B T J,k G T D,k F K O,k G I Q,k B J R,k D G M,k E O E,k F K M,k D O M,k A F F,k F F D,k B I G,k E R L]),
  ([P E F K,N E I Q,P R S T,N O R S,P B F J,N F M O,P A E F,P E G I,N G I O,P M O Q,P D E J],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k A I J,k D R S,k D I F,k D T R,k D T S,k D R M,k E F G,k D I T,k G J A,k G L M,k D F E,k B T J,k G R R]), ([N F K R,P M O Q,P R S T,P E G I,N O R S,N G I M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k G T F,k B A R,k B S E,k D B L,k D D O,k D E D,k A A F,k D R S,k B G K,k G A R,k D I F,k D R R,k F Q G,k D E I,k D J D,k B G J,k E F G,k E K S,k G J L,k F A G,k A T K,k B R D,k B T D,k B K M,k A T I,k D F G,k G A F,k B D J,k G T I,k A D E,k A F I,k D T M,k D T O,k E R J,k F A S,k F B G,k G T J,k B T I,k B T T,k E D L,k G J A,k G L L,k D D E,k B S J,k G R Q,k G I Q,k B A I,k D G M]),
  ([N I O Q,N E I L,N O R S,P F K R,P R S T,P D G I,P E G I,P M O Q,N G I O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B B R,k D F E,k G G O,k D B L,k D S A,k D I F,k E K S,k G M F,k G R Q,k E E Q,k E K G,k B A I,k A D T,k D G M,k E R J,k G I Q,k B O I]), ([N D E I,P J K R,N E I O,N O Q S,N G I M,N I J R,N E F R,P M Q R,N E I L,N I M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B O I,k B O L,k B R D,k D E D,k A A D,k D I G,k G J K,k F R B,k D G K,k D L M,k D E T,k F I A,k G O A,k B I G,k E D M,k E R L])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N L O Q,P D E I,P M Q R,N A B F,N G I M,N D E G,N K R T,N E I M,N I M O,N O Q S],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D G K,k D L M,k D D O,k D I G,k F K R,k D R R,k G O A,k B J M,k B T D,k D D B,k E L S,k E D F]), ([P M O Q,N O R S,P R S T,N G I M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k G T F,k G T K,k D B L,k D D O,k D E D,k A A F,k A B T,k B G K,k D I F,k D I G,k D I J,k A I S,k A O O,k A J K,k D R R,k D S T,k F Q G,k D E I,k B G J,k E F G,k E K S,k G M A,k G J L,k G J J,k F J M,k A T K,k B R D,k B T D,k G T L,k F A M,k F R D,k G J A,k E K G,k F Q L,k B F D,k G M F,k D F A,k G T M,k D T L,k E R J,k D M G,k E D K,k E D M,k E E F,k G T O,k G G Q,k G I L,k B M T,k B Q J,k F J L,k F B F,k D G I,k E L S,k G K B,k G O A,k B J O,k D G S,k F M I]),
  ([P D E I,N M O Q,N L M Q,P R S T,N O R S,P E G I,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k A F A,k G R L,k B S E,k D B L,k D E D,k A A F,k A O R,k B D R,k D I F,k A F I,k E R J,k D S T,k D G D,k D L B,k D L E,k A O Q,k D T R,k A D T,k E D M,k E E F,k B E S,k A I S,k E E G,k E D G,k G R Q,k D D G,k G Q M]), ([P D G I,N M O Q,P I M Q,N D E G,N L M Q,P M O R,P J K R,P R S T,P B D G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B S E,k D E D,k A O R,k B D R,k D I F,k A F T,k E R L,k A O Q,k B E S,k E B A,k A D T,k E D M,k E E F,k D S A,k E D G,k E E G,k D F K,k G Q M]),
  ([N O R S,N G I M,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k G R L,k G T Q,k B A R,k D E D,k A A F,k A A D,k D E O,k B A Q,k D S T,k B F T,k D G D,k D L B,k D L E,k B D D,k F R A,k G I S,k B D B,k E K G,k G T R,k F Q J,k B O M,k F F Q,k B I G,k G T S,k B Q T,k B R I,k F Q I,k G K J]), ([P J K R,N E F O,P R S T,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G T E,k D E D,k A A F,k E K G,k A A D,k A A E,k D I F,k G T T,k F L A,k G Q J,k B F J,k E L O,k D I O,k D G E,k A O K,k E K Q,k G J E,k B L B,k B R E,k E M A,k G S I,k E F A,k A E B,k F B T,k E R L,k F G S,k B I G]),
  ([P J K O,P E I M,N E F O,N G I M,P O R T,P A B F,P R S T,P D J K,P B D J],[k A A A,k A A Q,k E B F,k F B T,k D I I,k D O B,k G M Q,k F O K,k D F A]), ([N B F J,N E F O,N J K R,N G I L,P R S T,P O R S,N G I M],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B I B,k B M F,k D B O,k D E F,k A A F,k A A D,k A A E,k D I F,k A D R,k E R J,k A S M,k G Q J,k E L O,k G I T,k D E Q,k D F R,k D G E,k B L B,k B L J,k B O M,k B R E,k D A Q,k E M A,k E M J,k E R L,k G R G,k A D G,k B I G,k F G G,k F G S,k I A B,k D I M,k D R Q,k E F M,k E L E,k E R F,k F D R,k F K K,k A I S,k D S D,k G A M,k G E F,k G E M,k F I G,k G O J,k D G Q,k D E M,k G I R,k F O J,k B K S]),
  ([N B K O,N I M Q,N A B F,P I M O,N D E G,P G L M,P I L M,P J M O,P B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k F E D,k D D O,k A B T,k D R S,k D R R,k A B S,k F J G,k F J I,k B T E,k A B A,k B J M,k F E A,k B J E,k E L S,k F D S,k B O M]), ([N E F O,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G T E,k I A A,k D B L,k D D O,k D E D,k A A F,k D R S,k A A E,k D I F,k D I G,k D I I,k G T F,k G T T,k D I T,k D R R,k A S M,k D S T,k G Q J,k D E I,k E L O,k I A D,k G I T,k D E Q,k D F R,k D G E,k A D T,k G S J,k B T E,k A D S,k E E J,k E E Q,k I A E,k A E K,k E F M,k E F F,k D I M,k B T M,k E D J,k A O J,k G M Q,k A I R,k D F A,k F J L,k F M T,k B J M,k B O M,k E L S,k E M R,k F F A,k A B F,k D O M]),
  ([N E I M,P G L M,P R S T,N A B F,P B F J,P E G I,N I M Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k I A F,k B O M,k B S E,k D B L,k D D O,k D E D,k D R S,k D I I,k F D L,k A F I,k A L A,k D T G,k D R R,k D S T,k A I M,k A I L,k B T E,k E A B,k D J M,k E F M,k D I M,k D T Q,k E D J,k F K A,k G M Q,k B J M,k D A F,k D D D,k E L S,k G R K,k F F I]), ([P O R S,P E I M,P R S T,N A B E,P G L M,P E G I,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A F,k D E D,k A A F,k A D T,k D R S,k A A E,k B A T,k D I F,k D I G,k D I I,k F D L,k D S T,k A I O,k G Q J,k E L O,k E F M,k E E J,k D J G,k D K A,k D I M,k A Q G,k A O J,k E D J,k D S G,k D R T,k G M Q,k F J J,k F J L,k F J M,k D A F,k D F A,k B J M,k B J E,k G R K,k F F G]),
  ([P G L M,P B F J,P E G I,P R S T,N A B F,N I M Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k G R L,k I A F,k I A G,k A A F,k A B T,k D R S,k B A T,k A J E,k A J G,k A B S,k A I M,k A B A,k I A I,k D L E,k F R T,k F R A,k B E L,k B B D,k B T O,k D J M,k A Q K]), ([P M O Q,P E F O,N E F R],[k A A A,k A A J,k A A M,k A A O,k A A Q,k F R L,k D I F,k A J B,k E F G,k F A G]),
  ([P M O R,P E M O,N E F M,N F O R],[k F O G,k A R S]), ([P B F J,P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k I A F,k D D O,k D E D,k A A F,k A B T,k D R S,k A A E,k B A T,k A E S,k A J G,k I A K,k D R R,k A B S,k A D F,k A I M,k A I O,k G Q J,k D G D,k D J F,k A F M,k A L O,k A Q G,k D S G,k I A L,k D L E,k E B J,k G S J,k A B A,k I A J,k G B D,k G J E,k F J E,k E B L,k B J B])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P E G I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G R L,k I A F,k I A M,k B A R,k D E D,k A A F,k D R S,k A A D,k A A E,k B A T,k D I G,k D I I,k A J G,k D S M,k F D L,k I A K,k B A Q,k D S T,k A I M,k A I O,k G Q J,k B F T,k D G D,k D J F,k G B F,k A L O,k A Q G,k D S G,k I A L,k D L E,k E F M,k D I M,k A O J,k G E R,k D R T,k G M Q,k F J J,k F J L,k D F A,k A F G,k B D F,k A F F,k F Q K,k B I G,k E R L,k B Q T,k B R E,k B R M,k F Q I,k G I T,k E K G,k G E S,k G K I,k G L B,k D L K]), ([P I M Q,N B F J,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k B S E,k D B L,k D D O,k D E D,k A A F,k A A D,k A A E,k D I F,k E R J,k A L S,k E R O,k G Q J,k E L O,k A F B,k E I F,k G I T,k D K A,k B M I,k E K G,k F G O,k F J Q,k E R I,k B F J,k B I L,k B J R,k D A T,k D I O,k E L R,k G B A,k A O K,k D O A,k E K Q,k F B S,k G J E]),
  ([P D E G,N M R S,N A F O,N D E L,N G K M,N B F O,P J K O,P I L M,N K O Q,N G O R,P J K R,P E I M,N B F K,N B F J],[k A A A,k A A B,k A A J,k A A M,k D B L,k E R I,k E R S,k F B M,k A A D,k E R J,k D A T,k D B I,k F J S,k F O S,k F O T,k F D G,k A F K,k B J R,k B S Q,k B O R,k B I L,k E M K,k E T S,k E R A]), ([P J K R,N B F O,N E F O,N A F O,N D E L,N B F J,N E F K,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k G Q E,k I A A,k I A Q,k B S E,k D B L,k D I A,k A A F,k A M Q,k E K G,k A A D,k B G Q,k D I F,k D I G,k D I J,k D K O,k E R J,k A M A,k B F J,k E L O,k B F D,k A F B,k B O M,k E J G,k B F I,k B F L,k B T S,k D I O,k D K A,k B I F,k B A G,k A E E,k A M M,k E J R,k I A R,k B M G,k B M R,k G G J,k F L E,k G I E,k F B Q,k F D B,k F G R,k E R G,k B I L]),
  ([N D E G,P J K O,P I L M,N B F O,P B D G,N G K M,N E F O,N E G I],[k A A A,k A A B,k A A J,k A A M,k A A Q,k B M S,k B M G,k B S E,k A A D,k G G J,k A T S,k F L E,k A T R,k F B Q,k F D B,k F G R,k E R G,k B I L]), ([P J K O,N A F O,N B F O,N G O R,N D E L,P I L M,P R S T,P E I M,N B F J,N E F O,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G Q E,k I A O,k B D S,k D B M,k D D R,k G I K,k A O K,k A A D,k B A T,k D I G,k D I I,k E R J,k A L S,k D L J,k A O J,k A F B,k G I J,k A E E,k B I F,k I A T,k E R I,k E R S,k F B M,k G O Q,k D A T,k D B I,k F J S,k F O S,k G M Q,k F D G,k A F K,k B J R,k B S Q,k D J K,k B I L,k F Q A,k E T R,k E T S,k E J A,k E R A,k B Q B,k E M K]),
  ([P F O R,N B F J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D R K,k E F A,k E F T,k G E M,k G E Q,k G Q E,k I A O,k I A Q,k D B L,k D D O,k D E D,k A A F,k A A D,k A A E,k B A T,k D I F,k D S D,k D S I,k D A Q,k D K O,k E R J,k A L S,k E R O,k B B E,k E L O,k A M G,k B O M,k D J O,k B G G,k D A D,k D D K,k D J G,k D K A,k A E G,k A M O,k F A B,k E J R,k I A S,k B E A,k D I T,k I B A,k D I M,k E L E,k A Q S,k F K K,k F S T,k F J M,k F S L,k B S L,k A F K,k B J R,k B M G,k B I L,k E L R,k E R I,k E T I,k E T L,k D B E,k D M O,k G A M]), ([N F K O,N B F J,P B D I,N F O R,P M Q R,N M O Q,N E G J,P G I M,P J M O],[k A A A,k A A B,k A A G,k A R G,k D D O,k F S R,k A L S,k B S L,k F S T,k E T I,k D B E,k G A M]),
  ([N B F J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k G Q E,k I A O,k I A Q,k I B B,k D B L,k D D O,k A A F,k A A D,k B A T,k D I F,k D I G,k D I I,k D A Q,k D K O,k E R J,k A L S,k E L O,k G A T,k G B F,k A F B,k B G G,k D J G,k D K A,k F S L,k A G B,k B K E,k B M G,k A G A,k E R I,k B I L,k D A T,k I B D,k E L E,k D I M,k D R B,k E I K,k G M Q,k B S Q,k D J K,k E T I,k G B B,k G B E,k B R S]), ([P J K O,P G J K,P R S T,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k D D O,k A A F,k A O K,k A B T,k A A E,k B A T,k B D M,k D I G,k D I I,k A D T,k D M F,k E D J,k F D F,k A L S,k A O J,k A B S,k E A F,k G Q J,k E L G,k G M Q,k E F A,k E D B,k D R T,k A B A,k E E J,k D K A,k D J K,k G B A,k B J A,k F J M,k F S L,k G B B,k D I T,k G I T,k E B M,k B M G,k E E Q,k D A Q,k D B E,k E L R,k F T O,k E D S,k B J R,k D D D,k F G F]),
  ([N J K O,P O R S,P R S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k D I M,k A A F,k D R S,k A A E,k B A T,k D I F,k A D T,k G S J,k E F M,k E L E,k G O D,k G Q J,k E L O,k A E O,k F E E,k E D M,k B G G,k D J G,k D K A,k G I T,k F E D,k F S L,k D A Q,k F J I,k B M G,k F B E,k F S R,k E L R,k D B S,k B J R,k F A J]), ([P D E I,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k I B G,k D B L,k A A F,k A B T,k A A E,k D I F,k D I G,k D I I,k A D T,k A O K,k E D J,k F D F,k I B F,k D T G,k E A F,k G Q J,k E L O,k A O J,k E E B,k G M Q,k E F A,k D A T,k E E J,k D K A,k G J E,k F S L,k D A Q,k B K R,k G A T,k E M M,k D D D,k F A J,k F G J,k F F K,k E Q R,k D O Q]),
  ([P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B E,k I B G,k I B I,k A A F,k A A E,k D I F,k D I G,k A D T,k G S J,k A O K,k F D I,k I B F,k A F B,k G Q J,k E L O,k A D S,k A O J,k E E B,k E F D,k D A T,k E E J,k D K A,k D R T,k B R J,k F S L,k F J M,k B M G,k B J R,k D T E,k E L R,k E M Q,k A S O,k A B F,k G J E,k D O J,k B R E,k F B E]), ([P B F G,P G I M,P D E G,P A D E,P M O R,N E K M],[k A A A,k A A G,k A A O,k A A Q,k A M G,k F B E,k D I F,k E D D,k D O I,k E F G,k E O F,k D B K,k A K Q]),
  ([P G I M,P A D E,P D E G,P R S T,P B F J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I B J,k A M G,k A A F,k A D T,k A B T,k D O S,k D I F,k D L E,k A B S,k A D K,k E B Q,k I B K,k E L R,k A B E,k D M G,k D O I,k D I T,k F A I,k D M O,k G A A,k D B K,k D R M,k G L M,k E Q G,k B T J]), ([P A D E,P D E G,P B F J,P R S T],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k I A M,k I B J,k I B L,k D E D,k A A F,k A A E,k D I I,k D A O,k D A R,k D L E,k G Q J,k B D B,k G I S,k B F A,k A O R,k D M G,k E D K,k E E F,k E L R,k G I M,k E B T,k E D A,k D L B,k D A S,k G K D])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N G I M,P E I M,N E G I],[k A K D,k A K F]), ([N M O Q,P E I L,P B F J,P M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k A A F,k D R S,k B A T,k D J T,k D J F,k F J I,k E D R]),
  ([P J K R,N I O Q,P M Q S,P M O Q,P B F J,P R S T],[k A A A,k A A K,k A A Q,k E D L,k E D M,k D I F,k D I G,k G M F,k G O A,k D K S]), ([P D E G,P B F J,P R S T,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A M,k I B J,k I B M,k B A R,k D I A,k A A F,k A D B,k A D T,k D R S,k A A E,k D I F,k B J R,k B J S,k B J T,k D J D,k D L E,k G Q J,k I B O,k E E G,k I B Q,k A M G,k E F G,k E J O,k A E L,k F A I,k F B G,k E S M,k E S O,k A K T,k F K Q,k B T I,k A I G,k A J R,k D B J,k A K G,k D K I,k A M B,k F S L,k F A R,k E I G,k E J L,k D K D,k I B R,k D I T,k G L L,k E E Q,k B S A,k F T T]),
  ([N A B K,N F K R,P L O R,N L O Q,P A D E,N B K L],[k A A M,k E O S,k E O E,k B Q F,k F O B]), ([N J K R,N D E G,P R S T,P B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k D I T,k B A R,k D I A,k A A F,k A D T,k D R S,k D I F,k B J L,k B M G,k B M J,k B M L,k D J D,k D L E,k E E Q,k A B K,k A M D,k F S O,k G B G,k E E G,k A B J,k A R F,k F S L,k F S Q,k D J T,k D K I,k D R M,k E F G,k G L M,k F T T,k E Q L,k A E L,k F B G,k B T J,k B T I,k E Q G,k G L L,k A A T,k B M D,k B Q R,k I B T,k B J A,k D O M,k A D O,k F F E,k F E T,k E O R,k B Q F]),
  ([P B F J,N D E I,P R S T],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k I A M,k I B J,k I B S,k A A F,k A D T,k A A E,k D I F,k D I I,k B J L,k B M G,k B M J,k I D A,k D L E,k G Q J,k E I G,k F S O,k A O R,k D M G,k E D L,k E E G,k B F A,k A O Q,k F S L,k E D K,k D Q A,k D J T,k D I S,k G M F,k I B R,k D K S,k D K D,k E E O,k E E R,k F L K,k E O R,k B Q E]), ([N D E G,P F K R,N B F J,P A D E,P M Q R,P B D G,N F K M,N O Q S,P M O R,N E G I],[k A A A,k A A B,k A A G,k A A M,k A A O,k A A Q,k B M G,k B M J,k B A R,k D I A,k A A F,k D Q A,k D I G,k A M D,k F S L,k E I G,k A Q Q,k D J D,k B B O,k D K S,k F J O,k D K F,k E J M,k B M T,k F J L,k B R T,k E S F,k E S K,k E K I,k E K J,k D G I,k B O S,k G O A,k E M F,k D M Q]),
  ([N Q S T,N D G O,N F K M,N E G I,N B F J,P J L O,N J K Q,N O Q S],[k A A A,k A A G,k A A J,k A A M,k A A O,k D K S,k D L M,k A A F,k A A D,k E I G,k E K J,k G I L,k A G F,k D A L,k B I M,k F S L,k E S G,k B S I]), ([P J K R,P M O Q,N B F J,P A D E,P B D G,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k B A R,k B D L,k D D O,k D E D,k A A F,k A M Q,k A O R,k E K G,k A B K,k A A D,k B G K,k B A T,k B D Q,k D I F,k D I G,k A L S,k E R L,k D J D,k A M A,k A O Q,k A Q F,k D Q S,k B G J,k B E K,k E K S,k G M A,k G M F,k D Q E,k E G R,k F S M,k I D D,k D A A,k D J L,k A B L,k E R I,k E J D,k D A T,k D B A,k B A A,k D R D,k E I L,k E I O,k A T T,k A G Q,k D I S,k G I M,k D Q O,k I D E,k B R D,k E J J,k G O A,k E I F,k D J J,k B S O,k E J A,k B R R,k E K K,k A Q D,k E T I,k E S E,k B I L,k B Q E,k F G I,k F M E,k D K D]),
  ([P D E G,N D E L,N J K R,N G K R,P L O R,N G J L,N B F K,N B F J],[k A A J,k A A O,k E R I,k E R S,k D B A,k F O Q,k G L L,k B Q F]), ([P F K R,P L O R,N J M O,P B D G,N J K R,N F K M,N B F J,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L Q,k D D S,k D I T,k B A R,k D I A,k A A F,k A M Q,k D S A,k B A T,k A L S,k D R I,k E E Q,k A Q Q,k D J D,k A M A,k D J F,k A M K,k E T K,k E S J,k E S K,k F S M,k E J K,k E J O,k B R T,k I D G,k B K J,k F J L,k B M O,k B M T,k F J K,k G I A,k B R R,k E O Q]),
  ([N B F K,P E G L,N F K M,P B D G],[k A A A,k A A B,k A A G,k A A J,k A A M,k D I A,k A A F,k E R R,k A Q Q,k F J L,k E S K,k B R T]), ([N J L O,N F K T,P A D E,N A K M,N F K R,P B D G,P E G O,N B F J,P R S T,N I L M,N G J L],[k A A A,k A A G,k A A M,k A A O,k A A Q,k B L O,k I A O,k I B E,k B A B,k D F Q,k A A F,k E Q J,k D I F,k A K I,k D G B,k G A Q,k D F O,k D J T,k F S O,k G A I,k E F G,k D K E,k G E L,k F O D,k F O F,k B S D,k F B I,k F B K,k F B D,k E Q I,k B O S,k E M F]),
  ([P J L O,N G L O,P B D G,N B F J,P L O R,N F K R,N J K R],[k A A O,k G A J,k G L L,k E S F,k B S A]), ([N I L M,N A K M,P B D G,N B F J,P A D E,N F K M,P R S T,N J K R,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k I A O,k I B E,k B L Q,k D D S,k B A R,k A A F,k G J A,k D A K,k A L S,k B B O,k D J D,k D A S,k A M D,k D K I,k A Q E,k F S M,k A M J,k I D I,k F T T,k G A B,k I D L,k D B A,k D F Q,k E R I,k G A Q,k B O F,k I D K,k D Q D,k F J O,k F M S,k B O S,k B S D,k E M F,k F B K,k E Q I])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F K R,P B D I,N B F J,N O R S,N E G J,P G I O,P J O R],[k A A A,k A A B,k A A G,k A A O,k D D O,k F T Q,k A L S,k B S R,k F T S,k F B J,k D B G,k G A O]), ([P M O Q,P A D E,P R S T,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k D E D,k A M Q,k A A D,k B G K,k D I F,k D I G,k A F B,k E R O,k A M A,k D R M,k E F G,k E F S,k E K S,k B E R,k B I F,k B I S,k E J S,k I D F,k B B A,k D I T,k G I S,k G J A,k G L M,k D J M,k E B K,k E J K,k B R D,k B O Q,k B R I,k I D M,k F J A,k A T A,k F S L,k F A R,k B M G,k A G A,k E L R,k E R I,k B I L,k I D O,k D M O,k E R S,k E T L,k F O O,k A I B,k B S R]),
  ([N E G J,N A F K,P D I M,P A D E,N G K R,P F R S,P R S T,N D E I,N B F K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k I A O,k I B J,k I D B,k I D Q,k D A T,k D D O,k D E D,k A A F,k A A D,k B A T,k A F B,k A L S,k E R O,k D J T,k D L E,k D J F,k B I F,k E I S,k E S A,k A K O,k B M Q,k F G Q,k D B K,k E L R,k E O M,k B I L,k D O E,k F O R,k E T R,k F E O,k B Q I,k E O L,k E Q B]), ([N J K R,P F K R,P R S T,N D E I,P A D E],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k I A O,k I B J,k I D Q,k D D S,k D I T,k A A F,k A M Q,k A B K,k A A D,k B A T,k A F B,k A L S,k A R L,k D R I,k E E Q,k G F Q,k D J T,k D L E,k A M A,k D J F,k B I F,k A R K,k A B Q,k D Q K,k G I S,k E J K,k E I S,k D R A,k B S L,k F I S,k I D R,k E O A,k B M G,k G G J,k E S A,k E S B,k A G L,k F G Q,k B S B,k B I L,k F Q Q,k E S S]),
  ([P E G J,P J K R,P R S T,P O Q S,P I L M,N B F J],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I A O,k I B J,k A A F,k E R I,k B D R,k D I F,k D L E,k B J L,k B M G,k B E S,k F S L,k G G J,k A R A,k E G K,k F Q L,k D I L,k D Q J,k G D T]), ([N B F R,P B D I,N M O Q,N E G I,P M O R,N J R S,P J K R,P G J K],[k A A A,k A A B,k A A G,k A A Q,k F E M,k D A I,k B M E,k B S E,k A A F,k B A T,k B D R,k A E J,k A L T,k A D J,k F E J,k B F T,k D L B,k D J F,k B E S,k E I O,k F E K,k E I S,k E I I,k E T R,k B S S,k B S L,k G O B,k E I E,k D L K,k B L T,k G K B]),
  ([P J K R,P A D E,N D E I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I A O,k I B J,k I D B,k I D Q,k D D O,k D E D,k A A F,k A O R,k A A D,k B A T,k B D R,k A F B,k A L S,k E R O,k B F T,k D J T,k D L B,k D L E,k A O Q,k D J F,k B I F,k I D T,k B E S,k D Q A,k E I S,k D A T,k B M Q,k D B E,k B A A,k E B A,k E I I,k E I O,k E L R,k E J F,k F G Q,k D I L,k B I L,k G O B,k I E A,k D L K,k D O E,k G D K,k G D R,k G D T,k G J O,k E T I,k B O M,k B S L,k F K K]), ([P A D E,N D E I,P R S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k I D Q,k I E B,k A A F,k A E Q,k A A D,k B A T,k A F B,k G J A,k I D S,k D L E,k D J F,k B I F,k B Q O,k G I S,k G A L,k A O B,k E T G,k A M E,k B S B,k G A A]),
  ([N M O Q,P E I L,P M O R,N E G J],[k A A A,k A A B,k A A G,k A A Q,k D D O,k A A F,k B A T,k A L S,k D J T,k D J F,k F J R,k E I S]), ([N J K R,P L O R,P F G L,N E G L,P B D G,N J M O,N F K M,N B F J,P R S T,P J L O],[k I D I,k F T T,k I D L]),
  ([N D E I,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I A O,k I B J,k I D B,k I E D,k B A R,k D D O,k D I A,k A A F,k A A D,k A A E,k D I F,k D I G,k A F B,k B J L,k B J R,k B J S,k B J T,k A L S,k D J D,k D L E,k G Q J,k B I F,k E R I,k I B O,k D A T,k I E E,k A M G,k E F G,k E K S,k E J O,k A E L,k F A I,k F S M,k E S M,k E S O,k A K T,k F K Q,k D B A,k A I G,k A J R,k D B J,k A K G,k A K S,k D K I,k A M B,k F S L,k E I G,k B K D,k E J L,k E T F,k E T T,k D K D,k E K K,k I E F,k E F E,k E I O,k G M F,k G O A,k D K S]), ([P M O Q,N K R T,N E G I,P M Q R,P D E I,N K R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k A F E,k D B L,k D I A,k A A F,k D I F,k D I G,k A D B,k D T I,k E R J,k E F G,k E K S,k G M A,k G M F,k G J L,k A E L,k F A J,k E D K,k D A O,k E S Q,k E I F,k F A Q,k D B R,k D D B,k F S L,k G O A,k B R A,k D L M,k G I L]),
  ([P J K R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I E G,k B S E,k D B L,k A A F,k A O R,k E K G,k A B T,k A A E,k B D Q,k B D R,k A F I,k D T I,k E R J,k D L E,k E A G,k G Q J,k D T R,k E A A,k E D M,k E E F,k B E S,k I E I,k E D G,k B F T,k D D I,k D L B,k D D G,k E D R,k G O B,k F G F,k D L K,k D B S,k G K B,k E I E,k D A Q]), ([P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I A O,k I B J,k I E G,k I E J,k B S E,k D B L,k A A F,k A B T,k D R S,k B A T,k D I F,k A I D,k A F E,k D I T,k G J A,k A F I,k D T G,k E R J,k D L E,k B F K,k B T G,k D A S,k D J M,k A D T,k G I S,k E D I,k E A B,k E E G,k E E Q,k A O B,k D I L,k F T Q,k A M E,k D D F,k G A A,k A L K,k F D M,k F A J,k D O L,k E F G,k D B K,k D J F,k D J T,k A L Q,k E D R,k F S L,k A I L,k F G E,k B K R,k D A B,k E O I,k E A O,k E Q F]),
  ([N F J M,P E I M,N G I L,P D E I,N J K R,P G I M],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k F G F,k F A J,k A B T,k D R S,k D I F,k E A F,k F J F,k A E O,k D I L,k D A M,k E F K,k G I R,k D L Q]), ([N E G I,P D F K,N D F J,N J M R,P B F J,P F J M,P B F O,P B K M,N J K R,N G I L],[k A A A,k A A G,k A A O,k A A Q,k I E K,k B K R,k D A M,k D A I,k B A T,k D I F,k D I G,k G I R,k A L T,k A E O,k D L Q,k E E T,k E F I,k E F K,k D J I,k F E I,k F T B,k F T M,k D O O,k D B F,k E Q R,k E M M])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N I M O,P D E I,N J K R,P B F J,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k D B S,k D E O,k B S G,k D E F,k A A F,k A D T,k A B T,k B A T,k D I F,k D I I,k D T L,k F A J,k A F I,k D J T,k B A S,k D J F,k D K R,k A E O,k A L D,k D T T,k D O K,k E E K,k A E D,k E O G,k F G J,k F S L,k I E L,k E A J,k E D T,k I E M,k D S T,k F J T,k B J Q,k D T Q,k F Q E,k D I L,k D G T,k E F K]), ([P K O Q,N J M R,P D E I,N E J M,N D E G,P B J K,P B K O],[k A A A,k A A B,k A A O,k I E K,k D B L,k D O L,k E F K,k A B F,k D G T,k E M R,k F Q E,k B J Q]),
  ([P F J M,P E G I,P D E I,N J K R,P G L M,N E I M,P J M O,P B F J,P M R S],[k A A A,k A A J,k A A K,k A A O,k A A Q,k I E K,k D M K,k F D K,k F E D,k E D T,k B B B,k B S G,k D B O,k D D S,k D E F,k D I G,k F A A,k B B G,k A F I,k A L A,k A M S,k D S T,k F Q D,k I E Q,k A T O,k D I L,k B O E,k D T Q,k E D I,k A K B,k F K A,k B J M,k B O A,k E L S,k E M R,k G G R,k A B G,k D L Q,k D O O,k G M D,k F E G,k D D A]), ([P J K O,N G I M,P M R S,P B F J,P G L Q,N J K R,P D E I,P A D E,P D G J,P B D G],[k A A A,k A A G,k A A K,k A A M,k A A O,k A A Q,k I E K,k E A T,k B S G,k D B O,k A A F,k D M F,k E D I,k F D J,k A B K,k D I G,k D I J,k G I B,k D Q Q,k E M R,k E L S,k D Q R,k B E T,k D L Q,k A B G,k A F S,k D L G,k G M D,k D O O,k D O G,k D E S,k G J T,k F E G,k B Q M]),
  ([N J K S,P A D E,P D E I,P B F J,N A K O,P I M O,N B K O,P Q R S,P M R S],[k A A A,k A A K,k A A M,k A A O,k D D T,k G J Q,k D O S,k G L R,k D O R,k B T L,k B T F,k E R B,k F E A,k E L S]), ([P E G I,P I M O,N L M Q,P G L M,P I L M,P J M O,P B F J,P D E I,N J K R],[k A A A,k A A J,k A A K,k A A M,k A A O,k I E K,k A F A,k B S G,k D B O,k D E F,k G I O,k D T K,k A D T,k D R S,k A A D,k G J A,k A F T,k D S T,k D L L,k A D S,k I E R,k F J F,k F J G,k A F G,k B J M,k B O A,k A F F,k E M R,k B I G,k A B F,k I E S,k D I L,k D O L,k F D M,k F M J,k A T E,k G I R,k D L Q,k D R O,k I E T,k D M I,k D O F,k I A E,k G O F,k G I T,k D L J]),
  ([P B K O,N E G I,P M R S,N I J O,P B F J,N E I M,P Q R S],[k A A A,k A A G,k A A K,k A A O,k A A Q,k A A F,k A D T,k E F K,k D I G,k D I J,k A E D,k D I L,k E E T,k A O K,k E D I,k B E T,k G M D,k D L G,k D D A,k E E D,k F T J,k G J T,k D A R]), ([P D E I,P B F J,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k I E K,k I E O,k D B O,k A A F,k A D E,k A D T,k G J A,k B A T,k D I I,k D T K,k G I S,k D T G,k B F T,k D G D,k D J T,k A D D,k D J F,k B G B,k I F A,k D L L,k A D M,k D A S,k E E K,k A D A,k F S L,k D A M,k G I R,k D L Q,k I F B,k F D Q,k F E B,k D I L,k E E L,k F S R,k B R E,k B R F,k G I T,k G J Q,k D L J,k E D O,k G O F]),
  ([P A B F,N A K O,P B F J,P Q R S],[k A A J,k A A K,k A A M,k A A O,k E R B,k D M I,k D R S,k G L R,k B T L]), ([N E G I,P A D E,N A B F,N B K O,N G I L,N I O Q],[k A A G,k B M G,k D A S,k E L R,k F D T]),
  ([N B K O,P Q R S,P M R S,P B F J,N D E I,N M O Q,N I O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A A F,k A D T,k F E B,k A B T,k D R S,k B A T,k D I F,k D I J,k B F T,k D G D,k D J T,k D I L,k A B S,k D J F,k A E O,k F E E,k B F D,k D R O,k F E D,k F S L,k E D L,k I F E,k F J G,k F J I,k A B A,k B J R,k B J B,k B J E,k I F F,k A F D,k F B A,k D E O,k F D S,k I A E,k B O O,k G I T,k G J Q,k D L J,k E D O,k G O F]), ([P E G I,P Q R S,P A D E,P B E I,N F O Q,N D E I,N M Q R,P M R S,N J O S,N F K M,N E F K,P B E G],[k A A A,k A A B,k A A M,k A A O,k F J J,k D E D,k D E S,k E B L,k G J T,k B O O,k F E F,k F L T,k D O O,k E Q Q]),
  ([P Q R S,P B F J,P M R S,N D E I,N M O Q,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I F G,k D D O,k D E D,k A A F,k A D T,k A B T,k D I G,k D I I,k D I J,k E F K,k A L S,k D G D,k D J T,k A D S,k A E D,k A B S,k E E K,k D I L,k E E T,k F S L,k A O K,k D M F,k E D I,k A O J,k A B A,k B E T,k G M D,k D R T,k D L G,k F J L,k F J M,k E E D,k B J B,k B J E,k B J R,k I F I,k A F B,k B M G,k E L R,k E B S,k E D B,k G J T,k D A T,k B R F,k E M Q,k F B E,k A B F,k D O K]), ([P B F J,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I F D,k D E F,k A A F,k A D T,k D R S,k G J A,k B A T,k D I I,k B F T,k D J T,k D J F,k B F S,k G I O,k D L L,k E E K,k I F J,k F S L,k D G T,k D L Q,k D E J,k G I R,k B L A,k B O J,k B R B,k F J I,k F J M,k F K G,k A E T,k E D T,k F E D,k D R T,k A O J,k D I L,k D O L,k E O E,k B J Q,k E M L,k F Q E,k D T T]),
  ([P G I L,N A D E,P E G K,P M Q R,P I L M,N E K M],[k A A A,k A A G,k A A J,k A A Q,k F K E,k F S L,k D I G,k B J L,k E E J,k E R S]), ([N A D E,P G Q R,P M R S,P J M O,N B F J,N I L Q,P M Q R,P I L M,P J R S,P I Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D B L,k D E D,k A M Q,k D R S,k D I G,k E R J,k A M A,k B J R,k B K A,k E J G,k F J I,k F K B,k F M R,k F J S,k A Q M,k A Q L,k D S Q,k F R J,k I F L,k A T F,k B L A,k A K J,k E M J,k E M L,k D T S,k D T T,k E R T,k D J B,k F Q E,k D M R,k G B O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P B F K,P B D J,P J M O,P D G Q,P G Q R,P M R S,P I L M,P E I L,P A B F],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k A B E,k D R S,k D I F,k F J I,k D M M,k A Q I,k F J M,k D R T,k D S B,k A O J,k G B O,k D I L,k F I Q,k D O L,k F D R]), ([N G I L,P G Q R,P J M O,P M Q R,P G L M,P I L M,N I L Q,N B F J,N J K R,N L O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k A T F,k B L A,k B R B,k D E J,k D B O,k D E F,k G I O,k A A F,k A B T,k A A D,k G L M,k D I G,k A T E,k G I Q,k E R J,k E M J,k E R L,k D L L,k A B S,k E M A,k D L D,k D L O,k B O J,k A A S,k B I G,k B I K,k F K B,k B J K,k F G S,k I F O,k E R R,k E R T,k E T Q,k F K J,k F F S,k G B F,k D O A,k F B T,k F D A,k F D E,k D I L,k F I Q,k E M E,k G G G,k F S I,k D M E]),
  ([N G J M,N A F K,P D L M,N I L Q,N E G I,N E F R,P M Q R,N B F K,P G J K,N D G J,P I L M,P E I L],[k A A J,k A A M,k A A Q,k B R S,k F G Q,k F J R,k A A D,k F K B,k F R I,k A I A,k E S B,k A G T,k B J A,k B I T,k E O K,k E T D]), ([N B D I,N D G M,N E F S,P M R S,P I Q R,P I L M,N D E G],[k A A J,k A A M,k A A D,k B I L,k B I O,k F F O,k F I K,k F S E]),
  ([P A B F,P E G K,N A F K,N I L Q,N E G J,P I L M,N E F S,P M R S,P I Q R,N D E G,P B D G,P G M O,P E J L,P F O R,P O R S,P F M R],[k A A A,k A A B,k B B Q,k D O A,k D M S,k B A R,k B S E,k F B R,k D J E,k I F S,k F A E,k E R G,k F A D,k E O J,k B K K,k E M D]), ([N Q R S,N B F J,P I L M,P J M O,P D L M,P G L M,N J K R,N L O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k G Q J,k B B B,k B S G,k D B O,k D D S,k D J A,k G I O,k A A F,k A M Q,k A A D,k G L M,k D I G,k D I K,k D G T,k D L A,k D L Q,k D J Q,k E R J,k A L S,k D L L,k A M A,k G I R,k B G O,k E J G,k B O J,k I F M,k I F Q,k F J S,k F K B,k A B K,k F S L,k G G J,k A R D,k D R G,k E E J,k F T F,k G A S,k G B F,k G D S,k A R M,k E O M,k E O O,k D Q F,k D Q T,k D Q G,k D Q J,k A S F,k F K D,k F G T,k F R J,k B I F,k E S A,k I F R,k B A E,k E I S,k E I T,k F L F,k B A D,k D L E,k D L G,k B M O,k A S I,k E I R,k D Q L,k B O T,k I F T,k E M I,k E O D,k B K K,k F G B]),
  ([P E G I,P G L Q,P M Q R,P Q R S,N A B E,P G I M,N B F J],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E D,k D I G,k E R M,k E F I,k E K T,k B J B,k F A G,k F J J,k F L M,k D S B,k G B Q]), ([N A B F,N G I L,P M Q R,P Q R S,N B F J,N J K R],[k A A A,k A A G,k A A J,k A A M,k A A Q,k A B D,k B J G,k D B O,k D D S,k D E F,k G I T,k A A F,k A B T,k D I G,k E R J,k A M R,k E M J,k E M S,k E R O,k D E I,k A B S,k E F I,k A B R,k B L A,k B L B,k A B B,k A B A,k E J T,k B J J,k B L I,k I G B,k A D L,k B M G,k F B B,k E L R,k B J R]),
  ([N E G I,P M Q R,P Q R S,N B F J,N M O Q,N I M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D A Q,k D A I,k D B L,k A A F,k A A D,k B A T,k D I G,k A L T,k E R J,k D J T,k D J F,k E K T,k G M D,k A F B,k F S L,k A G B,k B M G,k A G A,k E R I,k B I L,k D A T,k E I J,k D I L,k E L B,k F S R,k F S T,k B S L,k D B E,k E T I,k E K L]), ([P G I M,N G I L,N B F J,P J M O,P E G I,P Q R S,P A B F,P M Q R,P F J M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k A Q I,k D B L,k D E D,k A A F,k A B T,k A A D,k D I G,k A Q G,k E R J,k A A R,k E K T,k G M D,k D S G,k A B J,k F J J,k D R E,k D S B,k D S D,k E R R,k A O J,k F S R,k G B M,k G B O,k G B Q,k A B E,k D I L,k D I Q,k D K L,k G K K,k G O G,k F L L,k D O L,k B F M,k D E K,k B L E,k B R L,k G E I,k F L O,k E M A,k E R L,k B O K,k F D R,k B I G,k G J M,k F I O,k D G R]),
  ([P M Q R,N J K R,N M O Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I F K,k B M F,k D B O,k D E F,k G I T,k A A F,k A A D,k B A T,k D I G,k A D R,k E R J,k B F T,k B S T,k D D J,k D G D,k D J T,k D J F,k B L J,k B O M,k B F S,k G I O,k I G A,k D L L,k E F I,k E K T,k G M D,k I G E,k F A G,k F A L,k F S L,k G Q A,k I G D,k I G F,k B L B,k B R E,k D E O,k E M A,k E R L,k B I G,k A F F,k F G S,k F J L,k E B E,k D S B,k D I L,k D I Q,k G B J,k G B Q,k D R O,k D L G,k G O G,k F L M,k E R F,k B F M,k D E K,k B A O,k E B I,k F L O,k D G R,k B K T,k G J M]), ([P D G L,N F K M,P Q R S,P F I M,P A D E,P G L M,P I M Q,N D E I,N D E L],[k A A J,k A A M,k A A O,k F F Q,k A F F,k F J L,k D O T,k D Q B,k E O E,k F T A,k G B R,k D O L,k F L T,k F D L]),
  ([N D G I,P F I Q,P Q R T,P E G I,P M R S,P Q R S,P F I M,N G I M,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A F A,k B K F,k B R F,k B R G,k B R I,k B A R,k A A F,k A F D,k G B K,k G D A,k B A Q,k A B M,k D S B,k D S L,k B Q T,k F K I,k F L B,k E L B,k G K E,k D I L,k E K F,k D L G,k B D E,k F S B,k D Q L,k G G A,k G G I,k B R L,k F L Q]), ([P F I M,P B D J,P A B F,P I M Q,P Q R S,P M R S,P A D E,P G L M,N D E L,N B F J,P Q R T,P E G I,N G I M,N I O Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k A O E,k B B R,k D B L,k D E D,k A A D,k D I I,k I G J,k F T D,k E R J,k E R L,k B I G,k F F Q,k F G S,k I G I,k A Q S,k G D F,k E L B,k D Q I,k D I L,k F L T,k F B T,k D M T]),
  ([N E F O,N D G I,P E G I,P Q R T,P J K O,P G I O,P I M S,P M R S,P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k A F A,k E G I,k B Q S,k B A R,k A A F,k D T B,k A B T,k A A D,k E G J,k B D M,k B I E,k A E R,k A G E,k B K F,k B R E,k A J L,k A S M,k B A Q,k F K T,k A B S,k E L F,k A B M,k F L E,k A G M,k B Q T,k F G M,k D G D,k I F J,k B R Q,k B I R,k F L B,k E R M,k E M G,k G K E,k I G K,k E K F,k F J E,k D L G,k B J B,k B D E,k F S B,k D M E,k G G B,k G G I,k G K R,k F L Q,k B R L]), ([N F I M,P E G I,P Q R T,P M R S,P Q R S,N I O Q,N B F J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B A R,k B M E,k D D O,k D E D,k A B T,k D R S,k A A D,k B A Q,k A D R,k A L S,k A M S,k E R M,k A B S,k E R K,k B L K,k B L L,k F J G,k F G D,k G J Q,k B J B,k B I G,k A O T,k E R L,k A O S,k B Q T,k B R I,k D L T,k F K I,k E L B,k D I L,k I G L,k D M A,k D M B,k D M D,k F T G,k G B S,k G B T,k G E T,k G K G,k G L E,k G D B,k B R L,k D F L,k F L I,k G D G])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J K O,P B D I,P M R S,P A D G,N M O Q,P Q R S,P Q R T,P G I M,P E G I,P G I Q,P F J O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k A O J,k D B L,k D T A,k E K B,k D I I,k F J T,k D R T,k A J K,k A B M,k F M K,k F J J,k G D F,k D Q I,k F L D,k F L E,k F L Q,k B S L,k B R Q,k D R J,k E E T,k G G I,k F D D,k D Q L,k E M B,k F S J,k E Q T,k E T E]), ([N D G I,P E G I,P Q R S,P M R S,N M O Q,N M Q R,P F I M,N I O Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A F A,k B R I,k A A F,k D R S,k A A D,k B A T,k A F D,k B F T,k D J T,k F K F,k D J F,k D L J,k A Q G,k D S G,k D A E,k F K D,k A O D,k A G B,k B K E,k I G J,k A G A,k A B M,k E G I,k B I L,k B D G,k B R L,k I G O,k D I L,k D R O,k E L B,k E R D,k F K I,k F L Q,k D Q B,k G B R]),
  ([N J K O,P I L Q,P J M Q,N D E I,P Q R S,P J M O,P M R S,P D G L,P G I M,P E G I,P E L O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k B D O,k D D Q,k D I L,k A A F,k D R S,k E G Q,k A L S,k E F K,k E L B,k F J F,k B F R,k F D L,k F D O,k A R A,k A Q J,k E K L,k A F F,k F J J,k A M L,k D L J,k D S B,k D S D,k G O F,k G B I,k G B R,k G E I,k F L R,k F L S,k B A M,k B O K,k D G R,k G J M]), ([P G I M,P D G I,P M R S,P Q R T,P Q R S,P J M Q,P E G I,P D G L,N D E I,P E I O,N L Q R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B E J,k D I B,k A A F,k D R S,k D I I,k F J T,k E L I,k D J T,k F J F,k A Q I,k F T E,k D S G,k F K D,k D E J,k D E K,k A L I,k I G R,k A L M,k A O J,k D T Q,k A L L,k D R T,k F F R,k F J J,k G D F,k D S L,k F M D,k E E T,k G G I,k F B O,k D S S,k F F T,k F S J]),
  ([P F O Q,P E K O,P G L M,P D G L,P M R S,P Q R T,P Q R S],[k A A A,k A A J,k A A M,k A A O,k A A Q,k E E T,k G G I,k D I I,k F B O,k D S S,k F G A,k F S J]), ([N E G L,P D G L,N D E G],[k A F F,k A F G]),
  ([P E F O,P I M Q,P F I M,P G L M,P E G L,P Q R S,P M R S],[k A A A,k A A J,k A A M,k A A O,k A A Q,k D S L,k F D L,k D I I,k E F K,k G D F,k F T A,k F J L,k D R T]), ([P E G I,P Q R S,P M R S,N M Q R,N M O Q,N L Q R,N B F J,N I O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D B L,k D E D,k A A F,k A A D,k B A T,k E R J,k D S T,k B F T,k D G D,k D J I,k B O Q,k D L J,k I G M,k I G Q,k E R L,k B I G,k F F Q,k I G S,k I I A,k D E O,k D E S,k I I B,k F L T,k G B R,k I G T,k D S B,k F M L,k F K K,k E L B]),
  ([P E G L,P J M Q,P Q R S,P I L M,N E G I,P B D G,P M R S,P G L M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A J T,k D T F,k A M Q,k D I F,k D I I,k E I B,k F S L,k G G J,k B J L,k A M A,k B E I,k A R A,k G D F,k E J I,k E L B,k D Q I,k D I L,k F L E,k I A T,k A K K,k E E T,k F M B]), ([P D G L,N G J L,P J K O,N D G I,P I L M],[k A A J,k A A M,k A A Q,k A G K,k A G B,k A A D,k G G J,k B I F,k E A T]),
  ([P G I L,N G J M,P I L M,N D E I,P J K O,N E F O,N F O Q],[k A A G,k A A Q,k F T I,k G G J,k B O J,k F L E,k F J R]), ([N B F O,N F O Q,N E F O,N M Q R,N D E I,P B D I,P M R S,N J O S,P G J K,P J K O],[k A A A,k A A B,k A A G,k A A Q,k F D G,k B M E,k B S E,k D D O,k B A T,k A E I,k F B S,k A L S,k D J I,k G J T,k F T M,k B M A,k E T R,k F T J,k B S M]),
  ([N F O Q,P J K O,P M R S,N B F J,N E F O,N M Q R,N J O Q,N E G L,N E G I,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k G Q J,k B L R,k D A I,k B D K,k D B L,k A A F,k A A D,k B A T,k D I J,k A O J,k A L T,k E R O,k E R J,k B E F,k D J I,k A I R,k A F B,k B E G,k F T M,k F T L,k I I G,k I I F,k A J R,k B M G,k A G A,k B J R,k E R I,k B I L,k E L R,k D A T,k D B F,k D B G,k E I J,k F T K,k B E T,k D I R,k D L G,k E J E,k I I I,k D O D,k G B T,k G D E,k G D G,k G J Q,k E T I,k B O O,k B S M,k F L J]), ([P F K O,N E F O,N M Q R,N G O Q,P I L M,N B F J,P E L M,N E G I,P M R S,P Q R S,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D A I,k B S E,k D B L,k A A F,k A M Q,k A O I,k A A D,k E L B,k B A T,k D I F,k D I I,k D I J,k A L T,k E R J,k A M A,k E K O,k D I L,k D J I,k A Q T,k A F B,k E J I,k I I J,k B I F,k D R J,k E E T,k A E E,k A E G,k I A T,k F A B,k E R I,k E R S,k F B M,k D A T,k D B G,k D B I,k F J S,k F M G,k E I J,k F D G,k A F K,k B J R,k B E T,k B I L,k D L G,k F B S,k E J E,k G J T,k B O O,k F M F,k B S M,k E T B,k E T S,k F D D,k E R A,k B O R,k E M K]),
  ([N F K O,P M R S,N B F J,N M Q R,N G O Q,P Q R T,P Q R S,N E G L,N E G I,P I L M,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D A I,k D B L,k A A D,k D I F,k A L T,k E R O,k E R J,k A R A,k F S T,k A F B,k F S L,k A G B,k A J R,k B M G,k A G A,k B J R,k E R I,k B I L,k E L R,k D A T,k D B F,k F S S,k D I L,k D R O,k G O F,k E R E,k E I Q,k G J Q,k B O O,k F M F,k B S M,k E T I,k E T L,k G B O,k D M R]), ([N J K R,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I F K,k I G G,k B M F,k D B O,k D D S,k B A R,k A A F,k A A D,k G J A,k B A T,k D I I,k B G I,k D L R,k A D R,k E R J,k A L S,k B F T,k D D J,k D G D,k D J D,k D J T,k D J F,k D J I,k B G B,k B L M,k D L J,k B E G,k B G E,k D L L,k A M I,k I I D,k E J Q,k A F B,k B I F,k I I E,k I I L,k D R T,k E L B,k I I K,k D I L,k D S J,k D S L,k F T L,k F T M,k G D F,k I I F,k F S L,k A G A,k B M G,k B I L,k E R I,k D A T,k D B F,k F T K,k G B T,k G D E,k D I R,k G J Q,k E T I,k G D G,k B O O,k B S M,k F L J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N E G L,P M R S,N M O Q,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I M,k B A R,k D B L,k D D O,k D E D,k A A F,k A O K,k A A D,k E K B,k D I G,k D I J,k B A Q,k A L S,k D J T,k A O J,k B F D,k D R T,k E D L,k E I M,k G D D,k G D I,k G D Q,k E R J,k D A T,k G G J,k D S L,k D S O,k D S Q,k E R I,k A J R,k B M G,k I I A,k B O J,k B I G,k E R L,k B Q T,k F L B,k F M M,k B B K,k B R I,k F Q J,k D K T,k E K D,k G J F,k D L Q,k I I D,k E K T,k G J G,k F J J,k B R E]), ([P M R S,P J K O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I M,k I I O,k D B L,k D D O,k D E D,k A A F,k A O K,k D R S,k D I G,k D I I,k D I J,k B D Q,k A L S,k D E B,k D G D,k D J T,k A O J,k B F D,k E J B,k D S E,k F J G,k F K A,k D R T,k E D L,k E I M,k G D D,k G D Q,k A I E,k A L M,k F S G,k F J L,k G G J,k D S L,k D S Q,k A L B,k D S S,k A J T,k F R E,k F R D,k G F T,k G G F,k F L A,k B E S,k B G F,k D F S,k D L F,k D E L,k G G E,k G J D,k D L Q,k E K L,k I I D]),
  ([P J K O,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I I Q,k B A R,k D B L,k D D O,k D E D,k D I E,k A A F,k A A D,k E K B,k D I J,k D K R,k D L L,k B A Q,k A L S,k B F T,k D D J,k D G D,k D J T,k B G A,k B G B,k B G D,k E A E,k E I D,k B E O,k B D B,k G O M,k B E Q,k E D G,k E I I,k B I A,k E R J,k D A T,k D L G,k B O G,k E R I,k B E T,k B M G,k G D M,k D S Q,k F Q J,k F Q O,k F Q S,k A F F,k B B K,k B I G,k B R I,k E R L]), ([P I O Q,N D G I,N B E I,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k B B S,k I I M,k I I R,k B Q S,k B A R,k A A F,k A A D,k E I G,k B D A,k D I L,k A L T,k B A Q,k B S T,k D G D,k D L D,k A T J,k B Q T,k G K M,k G L I,k G M L,k A S S,k G E D,k E D L,k E I A,k E I M,k D S Q,k G L A,k D A T,k F R D,k G G D,k E R I,k A L J,k D S S,k B M G,k E S T,k F S A,k F S D,k B I T,k G K L,k F I J,k D L Q]),
  ([P G I O,P J K R,P O Q T,N J K O,P E G I],[k A A A,k A A J,k A A K,k A A M,k I E K,k F K S,k D I L,k A O R,k G M L,k A O Q,k F S G,k D S A,k D S S,k F K I,k G G G]), ([P B E I,P G L M,N B E G,P J K R,P K R S],[k A A A,k A A B,k A A K,k A A Q,k B M E,k D B L,k D R F,k A D Q,k E M T,k E B O,k B J B,k F K A]),
  ([P E G L,P K O Q,P O Q T,P J K R,P G L M],[k A A A,k A A J,k A A K,k A A M,k A A Q,k I E K,k A O R,k D I F,k F K A,k G M L,k A O Q,k F S G,k D S A,k D S S,k F J L,k G G G,k A R A]), ([N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k I E K,k I I M,k I I R,k D D O,k D E D,k A A F,k A A D,k D I L,k A L S,k D G D,k D J T,k D L D,k G M L,k I J B,k E D L,k E I M,k D A T,k G G J,k E R I,k B M G,k I I A,k E R M,k I I T,k B I G,k I J A,k E R L,k B R I,k I I S]),
  ([P K R S,N G I M,P B D G,P J K R],[k A A A,k A A B,k A A G,k A A K,k A A O,k I J D,k B E E,k D E D,k E D L,k B E D,k E R L,k E G S,k B R D,k G J L]), ([P E G I,N E G L,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k A J M,k B A R,k D E D,k D I B,k A A F,k A O R,k A A D,k D I F,k D I G,k D I J,k B A Q,k D S T,k A O Q,k E K S,k E L L,k G M A,k B E R,k A F G,k B J M,k I I A,k D S A,k B I D,k E K B,k A F K,k B I G,k F J J,k D I O,k I J E,k G M F,k G M I,k G M J,k G M K,k G M M,k D L M,k B Q G,k B S K,k D E R,k D F D,k D L G,k F R K,k G I L,k G J K,k B D E,k D Q J,k D Q K,k E A R,k G Q K,k B Q T,k E G E]),
  ([N K R S,N E G I,N E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k B A R,k D I B,k A A F,k D I F,k B F Q,k D E A,k B G K,k B A Q,k G M I,k E F G,k E K S,k E L L,k G M A,k G M F,k G M J,k D S A,k B G J,k D A J,k B I D,k D D L,k D K B,k I E I,k E G T,k D L M,k F A L,k F J M,k D J S,k B Q G,k B J R,k B O I,k F R K,k G I L,k D Q J,k G D O]), ([N E G L,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J F,k D D O,k D I A,k A A F,k A O R,k A B T,k A A D,k D I F,k D I G,k I J G,k A L S,k D B J,k A O Q,k E K S,k E L K,k B E R,k B E E,k E D L,k E I M,k E A M,k A Q Q,k D L A,k E K B,k B E D,k B R Q,k D A T,k F G K,k E R I,k B I G,k B J L,k B M G,k B M T,k E B D,k F S L,k G G K,k G I G,k G I I,k B S I,k D K G,k B O B,k G M S,k G O L,k G G D,k D Q L,k F S E,k F S G,k B O R,k E M F,k D M O,k E S L,k E T K,k B I O,k F I K]),
  ([N E G I,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J I,k B A R,k D I A,k A A F,k A O R,k A A D,k D I F,k A J O,k A J T,k D J D,k A O Q,k E F G,k E K S,k D S A,k A E L,k A Q Q,k F S L,k F J L,k F J O,k E S O,k E S Q,k D K B,k B R T,k B J L,k A F B,k G M J,k B I F,k E D L,k E S D,k E S K,k E B O,k D M O,k B O R,k E M F]), ([P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J I,k I J J,k D B L,k D E D,k D I A,k A A F,k A O R,k A B T,k A A D,k D I F,k A O Q,k A B S,k E K S,k E L K,k D S A,k A Q Q,k D G T,k F J J,k F J L,k F J D,k B A K,k B L F,k D G G,k D E I,k A B R,k G M J,k F J M,k B E E,k E A M,k E D L,k I J E,k B E D,k F G L,k E M J,k E R J,k B I K,k D R L,k B I L,k D M O,k B O I,k G J L,k E T L,k G J K,k B O L,k F I L,k D G L,k E T O,k G M S,k G O L,k B J E,k G G D,k F S F,k D M E]),
  ([P I L M,P E I L,P D G Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D E D,k A A F,k A B T,k D R S,k A A D,k D I F,k G J A,k D J D,k F J I,k E F G,k E G O,k E K S,k E L K,k F A G,k F A O,k F K E,k F J M,k D G T,k D L Q,k D S A,k D S B,k G I R,k G A R,k B L A,k F K L,k F K O,k E M A,k D F F,k D E J,k F A T,k G L L,k G O K,k F I M,k B Q Q,k G B L]), ([P G I L,P D G Q,P E G I,P D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D E D,k D I A,k A A F,k A B T,k D R S,k A A D,k D I F,k D I T,k G J A,k D J D,k F J B,k E F G,k E G O,k E K S,k E L K,k F A G,k A L R,k A Q Q,k D G T,k F F L,k F F M,k F J D,k E A D,k E A M,k D S B,k F R M,k G A R,k D K J,k F K L,k G B L,k B L D,k F I M,k E M A,k F A T])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B D G,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B S E,k D B L,k D E D,k A A F,k A D A,k A B T,k D R S,k A A D,k D I F,k B B B,k G L M,k B I F,k B I K,k E F G,k E L K,k D J Q,k B T J,k I J M,k D G T,k D L Q,k F A O,k D E I,k G I R,k F I I,k G I O,k I J L,k B L A,k D L L,k B O J,k E M O,k A F I,k E R J,k F A K,k D M L,k E D T,k A A T,k F Q E,k B J D]), ([N G I L,P B D G,N D E G],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k B S E,k D D O,k D E D,k A A F,k A B T,k D R S,k D I F,k B B B,k G J A,k G L M,k A L S,k D R R,k D E I,k D J D,k D R M,k E F G,k E L K,k D J Q,k B T J,k G I O,k F A G,k D G T,k D L Q,k A M K,k F A O,k D L L,k G I R,k E J O,k A T F,k B L S,k B R B,k B T B,k A T E,k A D I,k A F T,k E R L,k F A Q,k F B F,k F A S,k E B D,k A E A,k E D T,k E Q G,k F B G,k A T G,k E E S,k B A F,k E L T,k B Q Q,k D F F,k B K I,k G L L,k G O E,k F A R,k B S J,k E D O,k B A L,k F K O,k D G R,k B O J,k G J M,k E L S,k F Q B,k B J Q]),
  ([P E G I,N D E G],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k I J D,k I J K,k I J O,k D I A,k D I F,k G J A,k I J Q,k E F G,k E K S,k A E L,k F A G,k A Q Q,k E S R,k F J D,k B R I,k D S A,k F K L,k G A R]), ([P E G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D D O,k D I A,k A A F,k A B T,k D R S,k A A D,k D I F,k D I T,k G L M,k A L S,k D J D,k E F G,k E K S,k E L K,k B T J,k A E L,k F S M,k D L A,k A M K,k F A O,k E S O,k A K M,k E J O,k I J R,k A F E,k B J L,k B M K,k A F B,k F T R,k G G S,k B I F,k D Q A,k I D J,k F J K,k F J L,k F J O,k D M O,k B R R,k B A I,k G I F,k E B B,k G L O,k G O L,k D G L,k G L L,k B O S,k B Q Q,k E M F,k E D Q]),
  ([N D E G,P B D G,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k I J S,k I J R,k I J Q,k B A R,k D D O,k A A F,k D R S,k D I F,k D I T,k D J A,k G L M,k B J M,k B M T,k B M K,k B M M,k A M D,k A L S,k D J D,k E K S,k E L K,k B T J,k G E B,k E J M,k F S M,k D L A,k D Q J,k D K G,k B M O,k F T R,k G G S,k G O E,k G O L,k A I S,k A R Q,k F J K,k A R R,k B R R,k G I D,k D Q L,k E S A,k E D T,k F S I,k D M O,k B Q A,k E M F]), ([N A D E,N J M R,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k I E K,k I J D,k I J S,k B K A,k B A R,k D D O,k A A F,k D I F,k A L S,k D J D,k E F G,k E K S,k E L K,k F S M,k D L A,k A K L,k F Q F,k B K B,k F A K]),
  ([N J M R,P F K R,P B D J,P D I L,P D E G,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k A E T,k I K A,k D I A,k A A D,k D I F,k B G K,k D I T,k E F G,k E K S,k E L K,k G I S,k A Q Q,k D L A,k B R D,k F B E,k E L R,k D M O,k E S L,k E T M,k B I O,k F I R]), ([N E G J,P J M R,N I L O],[k A A A,k A A B,k A A G,k A A O,k A A Q,k I E K,k I J D,k I J K,k B A R,k D D O,k A A F,k D I F,k G L M,k A L S,k D J D,k E K S,k D B D,k F S M,k E J B,k D B A,k G O L,k G L L,k D K G]),
  ([P J M R,P D E G,N I L O],[k A A G,k A A J,k A A K,k A A M,k A A O,k I E K,k I J D,k I J K,k I J S,k I K D,k A A F,k D R S,k G L M,k D T D,k E R I,k D B J,k B T J,k G G T,k E D T,k D L L]), ([N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I E K,k I J D,k I J K,k I J S,k D A I,k B A R,k D I A,k A A F,k D R S,k A A D,k D I F,k B G K,k G L M,k A L T,k D B J,k D J D,k D R M,k E F G,k E K S,k E L K,k G I S,k B T J,k A E L,k F S M,k D L A,k D L Q,k D A O,k G I R,k F B E,k D A M,k F S L,k B B L,k B S I,k D B R,k E S Q,k A F B,k B I F,k F A R,k I J T,k A G J,k I K E,k B I Q,k I K A,k I K B,k E L R,k F T R,k E Q G,k A G I,k E R I,k A G G,k D B B,k B I O,k G A K,k E S G]),
  ([],[k A A A,k A A B,k A A J,k I K F,k D E D,k I J R,k D S T])
]

private def rupSteps : StepTree := .node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [N B D E] := ⟨N B D E, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 1 2 3 <;> first | rfl | exact absurd hv p7⟩
  have he8 : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 4 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he9 : EvalCl fn [N D E F,N O Q R] := by by_contra hne; exact p9 ⟨(by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨N D E F, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he10 : EvalCl fn [N D E F] := ⟨N D E F, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 3 4 <;> first | rfl | exact absurd hv p10⟩
  have he11 : EvalCl fn [N O Q R] := ⟨N O Q R, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 11 12 13 <;> first | rfl | exact absurd hv p11⟩
  have he12 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p12⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.main

end OMACombCase1


namespace OMACombCase2


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,false)],[(1930,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40780372d94100d00a9860040340325d901002d40321d801002cc02e1d901002c402e1d801002bc02a1d801002b439c0261d901002ac3940261d88100c00dcb530400ba00a87570400b800a87550400b600a87530400bb009875404000000bf040372d0c10019c03ea11410019403aa11410018c036a114100184036a10c101f00da8410407402ea114101b00ba8410407803e9d14101c00ea745040680369d14101800ca7450405802e9d14101400ba7410404802a5d1c10028c03a1d0c1002840361d0c1001fc02e1d141001f402e1d0c1001ec02e1d041001e41a402a1d1410043000d100a754104007406400a87430403002e190c100a00b864104028039d904100800a764104018025d90410032400c6002340065000000f04021d910100188021d904100180021d504100284025950c1001fc02595041001f401d9504100800a87350401802a1ccc100b009873404000000cf0402a1c8c10060098726040100261c90100000007c1009872204006700b432304006500a432304010021d054100000023c100874130404402d0c54100f00a43150403401d0c44100d00a42150402c0210854101500732110404c014c84c101100532110403ce004321504034c004321304028010c814100800432030401401884101003005210204000000af0400001fc1000002f040000005f04000013c1 0x47c03ae1da01007b836e1da01007b032e1da01007a88903e61da01007a08883a61da01007988803661da01007907f83261da01007887f02e61da01009943aea56010098c36ea56010098432ea5601008fc2ea59601006e07c8261d9601006d87c0261d8e01008e42ea54e01007b0261d4e010049026194e01006b87a0261d8a01008c42ea54a0100790261d4a01003f026194a0100780261cca01003e02618ca01006886f0261d8601006e8261d4601006e0261cc601005f06d8261d8201006d0261d4201003b026194201006c0261cc201006b8261c82010039826188201006a8261c4201007bc32884201007b426084201007ac25c84201007a4318842010079c2d88420100794258842010078c218842010078431484201006fc2d484201006f425484201006ec21484201006e419484201002e403f72c41002dc03b72d41002d403b72cc1002cc0372e9c1002c40372e941002bc0372e8c1002b40372e5c1002ac0372e541006ac036ea401006a4032ea4810069c032ea4010028c0372e1c1002840372e141001fc0372e0c101900da9850405c032a6141001e40372dcc10049c03ea1d410049403aa1d410048c036a1d4100484036a1cc1003fc036a1c41003f4032a1c41003ec02ea1d41003e402ea1cc1003dc02ea1c41003f03d402a61c8100207f003e43c802a61c01001800372d9c1) (cond (Nat.blt j 3) 0x1feb321904037ffea321904037deda321904037beba3219040379dba3219040377db93219040375eb83219040373da83219040371ed7321904036feb7321904036ddb7321904036bda73219040369ba732190403672f7a873219040365a86321904036312ba763219040361db5321904033fa95321904033da85321904033ba7532190403390ff7653219040337336fe43219040335334fd43219040333332ed43219040331330dc4321904032f32efb4321904032d32ceb4321904032b32adb43219040329328cb43219040327326fa43219040325324ea43219040323322da43219040321320ba432190402ff2fe1bda9432190402fd2fc265a8432190402fb2fa2bb87432190402f92f827576432190402f72f62fa65432190401f5edcba090401f3edcb4090401f1dcba40904023ceda74090402f0a86540904027ba8752090402e8ea432090401e7edcb1090401e5dcba10904007ddc981090401e1dcb4109040227fa84109040225ea84109040223da84109040221ba84109040277267a8741090402a7fe431090402b50feba980402b30edba980402b10fcba980402af0ecba980402ad0dba9680402ab0cba96804017a0fe97680401780ed97680401760fc97680401740ec97680401720dc97680401700cb97680401f80fd87680401f60ed87680401f40ec87680401f20dc8768040 (cond (Nat.blt j 4) 0x1010abae1d5241010a36e1d5241010990efea1d5241010910e7aa1d5241010890df6a1d5241010810d6ea1d52410129bb719524101293f6d952410128bb6d9524101280df772d95241011fb72595241011f36e595241011ebb6195241011e372195241011dbae195241011d3ea195241011cbaa195241011c36a195241011baea195241011b08bfb5d95241011a88b76dd95241011a08afe9d95241011988a7a9d952410119089f69d9524100cffb72e8a4100cf772e58a4100cef72e54a41010e3fb50ca4100cdfb72e864100cd7b72d064100ccf72e9064100cc772e10641007a77261064100debfa9d064100de3f69d064100ddbb69d064100dd3729d064100dcbee9d064100dc3ae9d064100dbb6e9d064100effb61d064100ef7b21d064100eef721d064100ee7ae1d064100edf6e1d064100ed4e97ea1d064100ecce8faa1d064100ec4e876a1d064100ebcdfeea1d064100da0df6a1d5064100fbb7195064100fb2a195064100fa86b69d95064100dd7aa1cc64100dceea1cc64100dc6a1d4c641006969d94c64100db7ea1c864100dafaa1c864100da76a1c864100d9eea1c864100d96a1d48641005e69d94864100e97fa90864100e8fb690864100e876e90864100dffb610864100df4bc7aa1086410031770076421040379365335a8742190403773a616976542190403a1 0x100ebd89d4c281008e4e8d95d08281008dd4dd0828100dfd95cc828100df595d04281014c151d0428100e8d89d0428100ddd95cc428100dfd89cc4281016acdcd95c8428100d9d2afb72e6241012a7f72e92410129fb72e924101297b72e124100cf7b726124100cf7b6e6124100ced1ff72e61241011f7b72dd241013a3fb69d2410139bb729d24101393fae9d2410138bf6e9d24101383b6e9d241012f91c772e9d241011bf72e5d241014b7fb61d241014affb21d241014a7b721d2410149ffae1d24101497b6e1d2410148d18f72e1d241014853c7faa1d241013fd3bff6a1d241013f53b7b6a1d241013ed3af72a1d241013e53a7eea1d241013dd39faea1d241013d53976ea1d241013cd38f2ea1d241010c7b72d9241011e7fb699241011dfb6e99241011d50af72e992410128fb721924101287b6e1924101097b72d5241011bbfb695241011b3fae95241011abf6e95241011a3b6e9524101198fef72e9524100fe772e55241011c3b7215241011bbb6e15241011b0fcf72e15241011a8a9ffa615241011a0aa7b261524101198a9f726152410119bb71d524101193b6dd524101188f9f72dd524101183f69d5241010fbb69d5241010f3ee9d5241010ebae9d5241010e36e9d5241010db725d5241010d3ae5d5241010cb6e5d5241010c3b61d5241010bbb21d5241010b3721d5241))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101395dad4ca81012e5d9690ac1012ddd968cac1012fdda94ca8101a919661ca8101a898e61ca8100d95965d0a8100d8d8e5d0a8100d854e5d0a8100cfd2a594dd0ac101a861d36c6c101afdaf90cb6c6c1016f72eb686c1011ce613686c1019e61d3686c10199ea1f506c101295d8b506c101a950f6d0681019c61d32c6c1019be1d2e86c10189e192e86c101ab9952e86c101aa60cae86c101a9dccae86c101a958cae86c101a8da890cae86c1017ba9d2dc6c1017b29d2d06c1018f61d2d06c1019edccad06c1019e54cad06c1019dccae10681018961d6906c10188e1ce906c1014c25ca906c1017fe1ca906c1010f5d8a906c1019ae4ca906c1019a60ca906c10199dcca906c1019954ca906c10198e0ca886c101991952606c1018fd4ca506c1017d18a61c681017c94a61c681018e4ca5d4681018dcca610681018d4ca5d0681018cd8ca106c1018c54ca106c100fd5949d06c1018b4fd58c9d06c1018ad4c9d06c100fbd949cc6c100fdd89d4c681018910cae82c1018890cac42c1016c61d6902c100f95d96902c1016b61c6902c1016ae1d6842c100efdd96842c1016dd69e1d2842c1016961ca842c1014ee10a842c1017c10ca842c100fc5da8c828100fbdda904281017a4fb5da8842810179e56884281017959608428100eb58c9d02c100ead8c9c42c100e9d95d4c281 (cond (Nat.blt j 7) 0x101caf2df692c101fa721f692c101f9ee1f692c101c972db692c101df721b692c101deee1b692c101bff2d7692c101de2dd7692c101dda1d7692c101ff3197692c101fead97692c101fe2197692c101fd96e5d97692c101ec61f6e928101fc9976e928101eb5df6a1f2d2c101d9a1d72d2c101fb25972d2c101faa1972d2c101fa16add972d2c101f9a597292c101f92197292c101f89695d97292c1015de632e928101dee1f2e928101ef1972e928101cc15ce616e92c101cc25d6e92c101cba1d6e92c101ed2596e92c101eca196e92c101ec15cdd96e92c101eba596e12c1015bdd9790ec101a9f2eb50ec101a972e350ec1014f726350ec1014f6e6350ec1019ff2df50ec101cb6a1f50ec1019ef2db50ec1019e72d750ec1014f5d9750ec1019d72f690e81011dee7610e81011d71b610e81011ce5b610e81011c657610e81011bd97610e81011b657210e81014b5d96e8ec101bd6a1ed0ec1014a5d96d0ec1014a5dae94e81013ee62e90e81011865ee10e81010fe5ae10e81010f656e10e81010ed96e10e81010ee1add0e81010e656dd0e81010dd96dd0e8101afe1d690ec1013cdd9690ec101b899661ce81010b596610e8100e8ee75d0a8100e87175d0a8100dfe571d0a810139dd96e8ac100dee56dd0a8100de596dd0a8100ddd8edd0a8100dce56d90a810139ddae8ca81 0x101bbf276ea2810018b0dbe876a040060c72e75dac100182fcbda86a040060b72f69da810018a8060af2f61da810018a6c9d876a04006292e761da8101aee63b2d68101af6632e9681001821dcbfe4b040061b369ff92c100186aba7fe4b040062ef61ff92c1001866ea7fd4b0400619329ff52c1001862ba7fd4b040062cc18a3a87fd4b040060fba9fed2c100183cda7fb4b040062b4187da87fb4b040062afa1fe92c10018a9d87fa4b0400629ee1fe92c10018a5061d6a1fe92c1019de63fb52810018e465fed4a0400638997fad281019df263b52c1001828ca7ed4b0400609ae9fb52c1001877c87ed4b040061d6e1fb52c10018730618ea1fb52c100182a667985ed4b040060aa5d7b52c101997663ad2c101997263ad2c101fdb69fad2c101fd329fad2c1001865d87eb4b0400618c1833a87eb4b0407fca75eb4b04077fdcbea4b040635d98ea4b040635c98ea4b040060e761fa92c1001837c87ea4b040060d6e1fa92c1001876865ea4b04062798eda4a040061c997b6928100187065eba4a04076bcbadc4b040061b2597712c101d9f2eb6d2c1017ff2636d2c101ec329f6d2c1001821c87db4b0407ff7efa87db4b0407b6c85db4b0407b6c75db4b0407b4875db4b040060eb1976d2c1001838965db4b040060da1976d2c101cc72e3692c1017a7263692c1017a6e63692c1)) (cond (Nat.blt j 9) 0x15fa0003b5d14100eda45043fb5da0122c018b55dd385fa5c0feda6804fc82594ca0111ba45a72dfb52c10fea86804bed6b4183b7ef3eb02e5750ec1a65d43b040254c9010ba65280418363e6011d42ec2ac28418fb0628d88d5b52dc58403b61d413e67be59b816a8fa09d83882614ca017f17e962a1750ec1066f1a816b9ca85a07b61c86417b20b9532804c84b96a575cec1060c8194c82017bd327410a054a610681ed841090400feca88043fb2da010fecb98055a02e91982b0036a1dc15f353d4a75a33b77af00feda40463b80b6532804ae5e94912e729da810fb9658046069144b5ab400a64a20feda98057b4ec448f2bfb5e816aa574a96d43b042ac2e58ca01017a4eb5ecc3f2a1a010fca76806a1b50ec10fc6a40018b5dcbfeab040062cf72fb6ac10019b3edfba9a040066c7b3eea6810019afdceba9a040765ec9fd8b040761ed9fa8b040761ec9fa8b040761eb9fa8b04073dc9fed8a04073db9fec8a040735e9fdc8a040737c9feb8a040735c9fdb8a040733c9fea8a040733b9fea8a04072be9fda8a04072fcb9ed8b04072ddb9eb8b040061bf72faa2c101c9f727aa2c101c9f6e7aa2c101c972e7aa2c101c8727b7228101bff27b6e28101bf727b6a28101be767b2a28101beee7b2a28101bd767aea28101bd727aea28101bd41839cb9da8b040060df2f6ea281 (cond (Nat.blt j 10) 0x440ee062bfb61cc641b87d43b041f01ec06be6b607a07b02db61ce81b6d875a05dacf659732a0406e33a10a90975328040064c6db6a4e81b6da83a04cac182fb97d43b043fb716010620cb96580432e58a0100cb96404f5ba43e43c659832a04025cc981063a832d94a01062dedb6a1681b65d43b06db6a56814322254a906c10cb9528042a10062d818b4b6d852a04031949010edb61ca813000679e14a906c1303fb726015ac0fedc6804186b0618dd4a906c146cc6da75a04296e1750ec13032e14a0106531080594b61790ec11737bd017916f018225c0066f0029d04c15b8629751a058a5d0681629531a04fdf6e5d0241853a41b0418350791c0617c05899066066a018620687366ae1b50ec1009632205a6c32e4ca01061fca76324191ddd8f568e1a9d4e81532740b041a41801869060e432e196014ac434272ff6a28168187f163862a41b0717618a81729d86e43b0403f1540262488d9dd032e1d6011e3cbfed8a0400fedb78057c83fb6e6017a90fcb768054b13983f2e4a010fcb938043f2e56010fcb96804cb1af16e84b160feda8806e76a1a8141bf9ab96d43b040254c981009632604186f0619cb09632080472d9e8f801822108e2e7690e810fed86805d886c80663727eda410904bf0c9504281340064e97f9591c90fe02e9d4e017fb3fb865a43b04a01b84fdee769da81 0x106f22c5ee00edb85059ad8e57ec02e19401068ac02e18881063bc3f6dda0100cba84059cc02e5d4c1181b2806680197c16643e95ba83a05bdb7ed4b0418340609a56e90e813b395b832a053b9c900114a5d46814363ca00965220549407ae66a0fdb62804180025d498106593b6dc864100b7420043f6d0a0100edb4505fe8806598d1c3edb741905cb50bc88d5017b93f93f11241aa1513c96d43b0725b692c11230fd0ecc9da76a04037639bd12c800096526065add4a812ddbc0413b98e97998add068162b751a076dfa92c17fb103803e05c9da43a046983f24ca010051241bfa9042410d29c06726ac96b875a07276a1a810c96528040062c8187a315d86b3b6e5d241edb9729056c1c8825d042010649c18377391c3f6d960100db9650596e1ca810cb9648041935069d049fb6e552410710018a91a36fb665062e538c1871db9ea7b05aa95b0036e61415af66d2c3f2d960112a0b81bc1be3e2edb952904390192b016c83fb72a015ad0705fb0f50fedb68043fb6e2010af0ad1419736f55a96a54b9cbfedaa0418be0cba8680432e9da0112d22a7b0001a9907a71a0cbacacc32d94e013b80170786818630cb96380440cb63280560ad0bf7ab505097320805dd8b3b206d243c818a84b2012bcfd76e5d0641001aaf060f42a42ede9d07b7441c925188cd0b200431010425cc4201245)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x166c7600f200b765304036e590100db7640402e594c13083465402e615c113c0feb858042996a9f99f81eb0036e1d01dbfea8a040061f520668c3d85f002e194c1140061c418214a7066b44c47cc02d94d0100b863304032e1901345dc027d062ac18a906b84b976fa9da81dbfe86a05feccec19a3001972060984d49e18e819300b70fdb958043f6e5a014803b6d94172b27730506b9db06bf003b591c1061d8a06a664064e9090914306290d3300cb6428049f401e600b9651059a4347307b577065ec48c6889dc0061b03949e9bc1e98197057a0199c78c3254ca0147600c9654041ec2a85f0006db819e24a81ac06b141a14e0187c401a8006595c8402dd9441408248901aef06b9002e19441736dba92c1072066881972065a818785f056e470067801da16e9ca81eda721904026562767d0a86803f6e1010fdb848043f6e16010fdb868047ec18fb06aec18f306ad5aec5d41863182d032e9d6010cba538042066e4c4a37fb01f8019683e4061cbb6e906410fc52d0659439118c0063b9ad8fa89143f6dd6015002e9d4013e242e47873c52a7f20f90e1875da3b04196101a901881b802e1d44153f53d0619c193f06594196186ba43a061ae9d6817370f4019f01b3806cd819ae0985318040194c90165ba32a0616e9ce81965ba3b04ff5f9c3f2596011c0369cd410636c183d435010 (cond (Nat.blt j 13) 0x4182c52606c1eb70187c001ba876f26b066a5c94c9c03f6e9416e872e07d066f802e9d8011780feb768041b81a2e06d7be0601c9b81a118079019360819461eb06688183a0e8612906a8076b26706695c84c8c280aec03ae1d8185ba43a0419b30608c977b1e0063fc6a01a29875e43b040066841d8180a0019a06fc2fe066d94894a94a003add14136f4230649418ff064be596d0ec1c65d43b0596e90e811a8606cdff36ebf92c10698d6ec18f7629731a06e5f90ec101bb8981a0f65328050c5a1b536900eda4304192600a85350418f5193e5de45e819b976f4734a3441937853a40b060ca902c166796b832a0432588201010a819f6c6d875a07add48641ea75219046ab1b6dd681dbfea7a07f690424100fea45048c818e5067cf61f90ec100196771af41a7d06cb5fc5cdcbee5ae9d6810b0063885c83fae5a010feb8680769f90ec100edb87042e9cca0165ba73a046888a03194ca01228c6da85a071b6a56811e81711a7177172c6d852a06e5790ec10688c68c06b00f60f50e61e7002993bd6f52d7f6dd064106ea4bc9db76a05eec19794e17f10a826d0019b8064d8b0db65280436d94e01c9db65a0401d948415b6060c818c183006e8dfc9ef1ed82f92f028c4f49b09a1ee1fb2e7a9da810db8758043fae5601edb8419052a0006694197b064b5aa403b6e9c14c1a261672aa 0x10717380b74320669b17690e81063ec8661225222141f419730b006a8598e5ae9ce816c0258c9011b006b849a2e1b90ec116a018ae9068196ba42a041abd004c829d96e90a816eb0db6508040067b5da43883d01ae722836b7a32290e171a0aa0ac1d8ec4bc27eb062841a6b6750019a606fe41a224ea06598dd901c1c234ee1e10a810c672674069a8025d4c81009753405fd1fb8c068b91346889d931e15019360019ff0718419e517ae5cc6415b65b4285274446fd2064d00066841961067f46141c380678c18a1061ec1a2b371061a4b0c96538053b81bfd1bb0a2eb97419056cd6c47eb95419049c0d1bb381930001bf0065f419f997ba53a0401d504c1667669068fc025d4c017ea7e4062f9ef832e54e010688cda72ffaa2810c96438043258ca0106fce5ae94e811e70777b5b95ea4b04025d4901069fc41712650c63208046bf1b61ce810648c05f45fa1fcc6d872a041a7d001bb3064b81a3476a4b80f61f962263a86ba53a041a3f001a2a066c9cb8cc0036e99c17670679c2e94ca0107b200369d9410c206c2e50f0066fde9c00689819ae72a32c062b81a3610029d95417ed06cb08094a54cc193d064ed0bcfac19f1001addc89b819ac72832a142849909d01b9f91198c5c491d067c1ec0006ea81c2f06ff07c019a70ed0043103052a12b86bc19c1a41864060f819ee)) (cond (Nat.blt j 15) 0x1072e41b2a06c88021cc981073d4029cc8416e0fdb721904a066bd15e100a410305113e0c5320804791f6ce8ddbc19270168819be7402e1ccc120260c8201101b36776009732405bc97d43b041be701ac61cae86c11ae221ee90e8172d0003b6e8c100feba505ae19c802a0c8c1feba21907b6e84241065e57de0ca842c1db7ea3b05cf44b4f0019f800653260432e10e010718c1aa40b900edba5057a579d8950bd38c18e3071ea1ed8ca81066f81caf495b8f26c6a8001abf2297b52780608cbf499c1a3d7b93bb2281327b3164071072f41b3506ccc1b3106cb46a8bec0314c9015ea0652ee066f15b325750ec16903e5c5d872a071761ce810669401d8c84107d141a7ceb872190402e1cd4173c065d032594201263001a6a562185d84067925ee90e8196ba43a048d48f404b54b35bb5a923c001934061019e59ce5ee0ca8106bd00248066a40064e03ac29519818e0066e9ac96c9624406bd82066a083e01383b20018bf6b106adde8460e42a02210b63208041ab427e3ae2f327d2b500193500b63240402d90901db6e43b076dbf92c10668400e3062e3176d8a812c0069c01a2277e3a07627b80f700eb985043fae12010fb0bd3360f20bc06fe04e03f25420100ba95005ba3b6e88641865ba2b056ba596e8ac106acc5b1c843944d36dfe92c11a606699680067f06a95dbf176a0e81 (cond (Nat.blt j 16) 0x65ae1ce81091d0ba5db81bba0af0bf001aa312d12e964ba1b05db81ae42e7326410a042bc1d4006da06d41841f81fc18266c1b2a072f01834681b7806dc01d64007521704e101ea1d6e86c16f06e86aa06d89da9da1db1f80bbc1b7006ed02a7176dce8127727b72f103b9412801ee01b7c060c01cb80a40685f2060e01822061a01901f8195df1e884f076a82ed106b1326e26aeda730905d9e1ae9ce8106db0006da43e88c01a393ef0debdcca842c11230e9001b81ac398295c9c197106a7b9001b6e074e81b7607e060c81cfd72077a1f51fe00732010499e1ee90a81066f94f996610a810f4068cc19c184388006ce81b6a074d9306bf018261a77f8070341b70063d8032e19810cb65080418e865ba72a04029c84c106f875ba2b042e01b3100db8600432e18e01c9db86a04ce41f18e19d81bc2d8194dd5cc0a941b05881934639842a043194c20176e7a6001b2f06bc4806f4d6f4182306500fedb6041ce90739c19f80777321f50ec1ca7d43b041cc1a81a5799906133f00c872205a00ca726041b6a06363a08190976a06d801d0cdc98c05c19f300fedb405ada1cee86c172f06dd7175cca8106bd7eb43a0403fad141067f84ef6df90ec13b116b1f201f8002e9c5016c029c40c176073806cf9426f1e05aa6be87ba31a05dfc028c40c1001a3300d74320419fa32c0002e1c8c1 0x48220001bbf06aa44981c3506dcd7dd6fcdd07fc03194d016b20709061a50ee2c1be2004ac7801aeb001bbc4e236a4e42f606a9848c5fc1d75070c81da206fd869801cc808107084f365629831a04706ef87a801d4c8410c65208047e04981ae61bbedba409049de0c6902c1774527310a040063c81b68072f419f8068c0025d480136609ad41a2306b84de56cdaac07bc109c98b8325d4a013343bb06cacb9cddb25fa92c101db4ddc6d25ee14e8100187b063ac18a92e562d96ba85a065ae14e8106aec9acdcdab5ed4006ea828c3a82b838038418a607d00fecb104187f063b4f9c1889fc0372e04100ecb8304187537e00fdb850403fae141241d3e069bc3b0732e1034ad0ea16806fcd9ede9ffae10641075cc01ba4b9069f4006e881b7a0e90e00ed0097631045902c52a41be5fd8721904006dfc3982f5b8d9658ca810e9001b7d1ea0bd061c4a0b7141bb30c39da8c9a01d7bdc652190419f806d06de1fc887ba0128cad14ce19690ac1067e8006eac18370790b307a0b907d627061b401d940417ec7ae7b07b606dd0432161280ac4a8a196842c13a206dd41d7706f96eb14c6810e9019edb260065dddec1d64001ba4075c073b7fe87219051ed1c436791be23e652ba1b041d70001b692fa12a1801d94c41069a0021d4d4114006db86ec2b81c97f1ac8021d49412ae2f61e93bd))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x4dd01c67c97da4b05a3e51e706de90a8006fac18ed0739cbd41c7f3a73b9072bcee018f5151a53e45841d81c7506ef47204d8928193d190f41ce9072c41c2d0708c4071a4ea4ca8259482013382635267e237b5b6527410a04ccc006fa01bf8070c003fb71013b53b4063a41ce32f1071ec18f1064e402e614c146443806ee003aea1013624f313b130ebfedaa043f1a98e801ca806febfed8a041ca90ea0726a35c03fb2d8106ea802594901066adbeccb4536862d78ea88d580075201041c3a7fa7e80c6edcf9cea5d2e86c1060bc4b407f806db0ff087e2241b60001d6e32b6f7070841ded06fe41c670ea127128063852dc4c418e5063b419351fa181d2f6cac41b8ed1ecdfd46d0298decd7f17f70ba8538041bec065b1eb06e06e86dc1c36327510a058a614681851a40b040074981a721f56f206ff01de80718818e006e80193066866c37633f2053a13c1c327e0101be87f2076ec1b66067b82f06ccfd94c9c42c17bb0087103041b38001a2d0699419651b20cfc86c0fcc006fe01de4068b830699019641b1639752a046bcfc06b8fc4006f887d9fb0d8c01fb06afc1bed42542b225008753704e908971b6e56811f395b873a04cfd0a4be0ea8de8ea08941c28001be112106dd41d7a06aadf1284e94e70fec9680468cbe8db851302a063c66036a10206bb8fa44b0cd4d881be41f0 (cond (Nat.blt j 19) 0x41baa069a29cad02c1060865729ca81071ca569cca81edca73905cd03f72a601300070c81aa4061a81c705f406da93070a01ce0064c8eb01cee4ba064e81dba063e9600dc95204a0fed95804193e730a86b43b041be1071ac36a19601064b3fad04241865b43b05fdb67ae1a8196cb73a043658ca01001cf8068a8eac1a7a061801c665ea06d80ea819fea86e43b041b3556f56bdcfba8a061b2d0e810dc8658040063852cccc4700cb952040069cc1839070fc1cf10688c1d6906d841caf4b9064bd4c418f33a4062fcbf06884907e00073901922073f0ca91062e818e04f6063f12c81be8073c01abc069c819bc064901928068888060e01c62070c12c01c78060e81aaa1cef8cfdca91a87ddcb86060d81ca695b872a065721ca814300fdc958050877279dac133a6b856206ca80070d4ef419f1531001b6006ae018b406f881ab697b842a041c7106a8c1a6b066d41c29060cdc8432e50e0100b9841040259090196c872a065ae10a81076f43f725a013b0edc954905da9cb8ad41c7c46c6fe3b946e529731a041b79069c51b01c2d001bf006ff018f2073b0be81ca4063e81be2313f819622c1cb4072d8a3ac3be3bd46e46216636d06ee0f0f7381ec4ecd07f071e84a1ac9ac01901c2c181a680b606a8019a00b50075322054ac7ac6f1300dba43058e99f9a88edc325d4e013ab 0x1071fc1d37066a508c1d6553100eba83041afe070e818e0062f81d2e074a93e003150901641ead07a901be306efc1bbd06dadbff717ad2c16624434e70dca86804d10f07d0757c1d80072902941c7a074c819a43fe075814b198018bc073881cee064f0193200b4103041c210c1d169c8241ec796ca43a04a000372540195da72a049a72cb1b0460dca7680405745a03329facec163f5ef0dca7580772bad2c186ca43a0657290e8107407b20006bb018ae072d25769ce8106657963396ca73a065729ce8186ca73a041a81d8cd9ea76a041a6b5e506edcfea8a040071bc1b7b4bf06b9418a7072b41c01c65073f4196f3e9074ad3dc1977077dc193776f061072cc1cabdcea86a041e7e06bf01e660739094018fc101838a82b41b04192576a0a81064746001cf9069efb6d0424196cb43a06576d0e810606767aa1a81009281a76060c0006eb41c65066070ec1cf306594efc1d214ed065b46e01dfa065e41ded064b41dad00eda80058981ba406df09072b85841a32068e89ec036a198106484369942013e4a65b43b04196f761dceba6a041c7c0dc650805972d0e8165cb73a041a6d0609c0070f01b6806ab81872073892b17f81b74074b01a3e076901b7c06581d070c81cea064f01de406490032e6141073ec18f3063a41ae5072a5eccfe1b0dc965805807180ef4995cb73a06572d0e81)) (cond (Nat.blt j 21) 0x4182c4f500db9520418af0b85320e20e80ab0e9001d2e0f1073981e78070c01c2e6e06b60ec0b90f40e00e16b8060b02dc2a03a367b21a8125af48119001bac0aa5e6072d01bfa0ef073901e76241eed070c81c2e070b01e6a078f9e99e825f2e92817776bd470061a43721d60106df82cde075ca5b2e928106ed54ec36590a0195cba3a043b42e530baeb7fa4b0767adda81001ce6073c81ca2073b02896f81bf21ab0e7072f01d74067991801da256e079b819ae0ac07699ff9ff032e90e01965a43b0519c1e250ab7119832ea1601524074b5398197b4d13c026148813418fa074821698ca81281af1a72b41b0420a80ab062a819ac0ac0ae62406fb843305e80620b10038138838c2bd88c2c01bed5e7ba6e43b06e9f90ec127c066ac03ae9d410cba65805969cca81101bb00b786cb73a0400a10b40bc0b5282cc19a6620dcfeb8a041be5276001af8061f16f81ae60a707f0a6001d3b0dc95280418ea07d061e81ae40148c8074e418e906bd41879061dc506b8c1ca30b00619c2bc1c31073c402dc40c1064d00072c41bf9079b82c81ca7074fc19b142b075b54e41be900eba45059b16e373aea2810a0071fc37210e0100c85410480d3f4254c8201074c818ee063881c2a06180006f8c19635c1ba70739c1937063b41c29873cb1b04a063981d30001ca906dadf841956841bb50aa (cond (Nat.blt j 22) 0x1074cc91d4a54bc00fdc768045a41ab596c875a0431d4ca01875b43b0400a10e8b85e43b04e801c64001f6b073ec1c791c897ca43a05ed8cf45893881f81ba0eb87319056b81d6f001d3207bc44cc1d287c1d6c741de0068c92b01dee5ba068e93324065b01d62079c41e6f06bc81aee06ba1f901c3a62a071d819f024806a800372a1810a300c8534041ab64b313b7290641eba410905656c07856713c0ad00192d064a419253ff076ac1a7196c832a041d84e80071cc1ee806bac4b01d217bd067a432ea0e014ac5c1d64541d6827d00b8541041a69076e41cf906aede8e1f2e968106ce018f400ba413061b2d4e8187cb53a04192100dc8620437218a01341d3f0087321054f549cb06ac81da00699a5b61ca8162920007ac44841cf6341d3a2c1db04f7072b81b7606dc81b6c063a018b65f806cc01b2e77e074992881c2606df037254e0153d0954108054de572e9281009653405de04a8037258810fed9680588bfae9064100fecb5041883fb21a010739c1b3f001bf8064b81b6c062f818ac06c981b2477447947806ce01bf60680dc8638040070f03d499c1ea9068a0307498fcd1e49981f26064b2a19486411b606da41b21475001cf207498dcc3cc1ce80768019f246c079e819ba06ff82b97a8506c801af8066c018b4062a018361f2064a81928074c01d785620c8e8fb50801d2e 0x41ea8073c81d7e1d5d25a9042810fa081ca9077a418ad1c1ce5135021729ce81139387d9eb85a045852b41b045f4006ad99801d3a06ff81cec0a207a87ca43a041de3622074cc5ef657ad2c173e0d95328058844bc3c80076901ccfe018303e05fe5ee0b1076f81e2e1a5075e81e3206a913f81e6062c06ab01f2c069b01e3416a079914983881b7a061075d0d0ad074d9ca81cbc241ee5076f17e040608a1f2d0e8185cb43a042b01dbe141bea5fd56e075001bb1441ee1b2dd68156c0fdc868042a437214a016e2c85e43b041cab001ebb06cb9fd81d41b220a606eb3ae9486414fe075063c41973701dfb072a61b294a816beedca5390459c0073801f35075e05e41d6e078981a784f2078d18801aa00a50788819d7897c8fb01824076c93e81b6e541d6806ce8bac1c01ab80cb5328041eff068fd300edba1059f81f4037258017a577196dba5a065b2dd6817ef00edb43041ca6073901ba2752b41b0694ad06c1076a21d710ec10075320041daa873b41b04327e86a532a041c7a100077ac1dbb066a41a21531b40b040a53b41b0769790ec1066965b694a8107790006d06aa41a33790d81d7d534018f01d2a0a2072a01d3a06ac81aa00698140b600ca851043214ca01079bc60b30ca5328041c79183c8eac1c6fba5e43b065f2e96814f6061d41d770819c1a2d52e4300003ae90c1635))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x157012b06bf08941da00053202041aeb1091b10c1d3f074a5ccad02c1063b01e280018630c59c017d15eb06fc1d220197290e811ab17007480007884187d3fe0749deddeb773ae1a810dc6528046a018710669c1bf3001d2c077903c41e6e1e5076e81e7206b914f8cdc6a82cd8b98f81fab301bf206a881d34065e8187800cb96204036e58810e9081aa46ba1f107ca92941d2232a4f0077f96a58f58f85001d29181db706fbc19770668c1d31069fccd01da71ef67115e9dea7657a92c197cb43a05b1a812c1ef63b2ed841ba0b041dfa639001cfd527325638077e40076f01a7a061a98c01db21a207f921ee906813eb067956b568969d3a5747ed9ea85a047a41abe1e866a001db90a842d6230e60798c6e81daf0799c1ab9533079d59841ae107d841aa1076fc1865581b7906b9c1efa075ad9c58b41ab7101cf506fa418b9202cc1df50da8528065b6a168157d06684f0be12417f39301306b919b81d7c1b7076b01d6806ad038c1df006ec01c2c0a542a061881cfa075c81dbc62007df58c01e60060b818321320dc9608042ec2f080c2bc29c288276d184887958c41c37075841df1630001ae2075981c2a073b06a018b462f077c00060ac1b7307bd189c1ae166b075955e47120101ceb1a7a85b43b045ec32a14a013492002f723ad2c12c18ab001a7a06db81eef62206af19981d60 (cond (Nat.blt j 25) 0x4313810f5e95eac6da43a04186746f320068d41aa507ff019b123e075ecfd81a6d2ff001dfa08d57806c908d19e0dc0c9d79d7a07ec1df007e887801d3e074f01d3a07dd818b2062b01866060c15811d81e2a46e2ff2713e7068d01d2406a9018ae07fec19b04eb5a123d075e8fd41a6c2fe00c57706c8c8cd9dcdbcc9979885e75b51fa077bc1fa1081d3d074ec1d3907da418b1060bd4fdca51d419352a4567001df82d5d81b2223267636e3251f9077b81af66ec07ad1a8179475e65b41be064c0207c858e44d41e62078c81ab02e5728071b81ca6068c01a2e078d81e7a1ea371074c1ed1ee14d9ae93ec0295d41b2123167536d3241f8077b41af56eb07acd9fccbc1aff5e45b300da8620558d8c4400ba43004036d0cc1074b018b27f47b4576064c01c6a562372068a81aac079d81ca236d001df3197815c41afd22d6713693201f4077a41af16e707abd9ec1afb5601e6073fc3fb722015e05ae1b810afc1dac72212f071a0dc01a28069c01aa0079d0da7176a0a81c5db43a0469069c0077bc1dfb096f15b41af922966d3652fc1f0077941aed6e307aad9dc1af753c7252b4064941e275bd327425062c46d56c49b16e14f50981e6942412c064a56b41dab07ef09a81c210758c9b819e126f001d361ef36107e8c1de407dd81ab606c883ec1e285b02c1cfa201d3206ab18bc1daa 0x106cc5c9c1eef6bb06cec1bab62100cba830454a66a64a70a1001917f820719c283426b06feca99fad95af06cedabce9ccf84ad4941c63761101f9aac007f8418d7f41bfa5ae06ce89a9ab8e98cf4d0989c1ca65247600170625ad06ce49a5ab4e94cf08c01e2506cb5c8c1eeb6b706cdd7f01ba75fd0699ce850981eb90c24a36a3060f52902f81d6936007e074f5cfc1b215232c00615ac06ce09a1ab0e90ced7ec1a68078f81bee73e06dd94894801a2e001e2d07ee5506994dfc1eb7501816ac1b372676ab3a333a22e0788c1b2b72107ba5ad4d949b17ec7cc1b7706c8418eb070fc182bcbafe4b05800a8413041d390984108047846069901a2a078ea1ee94e8142100b8753041e645e606e9019f2629841a04b07a840318c90100d6168c1b2f23f6a337b332226077ec1b236f907b85ab41b2d06c957c81b7d5f347967947a197c58854991d57d57d01e3d0ee5bc0698c1baf079fc1de747c6e75f9001e242cc078d975a206cb88f9a88de8cc48941dfa06c89be01ee06ac06c917c41b7c5f21ea062d8580db018ba062e01e3407980036e18815aa75ba43a058f4707dc01cb8072f1cee90a813250c1a3b475675c6db85a050c0007ec07495f41b2923967d37532c5ed220077d41fa700a74150419b4538075f91971b6dce813324713f8267001dfc1fd1e2062c168c1df2062b81e2c)) (cond (Nat.blt j 27) 0x100282907a90188025d944106ac41eb7076f402e95041076901ab20065321045f01ea72b76b007ed81fb4070dc1c3562d07bd56069dc1a67069bc25d4420148b06fe945f9fedba49041bbf077a51d4af43b6e1a0107cd81c2c070a01e6a079881be662b851a043b6d8a010c1bb406cf2db694e817a95f901df03b69da01cbeda8a041bee6efecfda8a040501a64403eea1a010fba768059bc1bf20ed862804cfedb54907fb6d064186db53a041a3200d070941fa400dba450418700dba768041e2f06f9c700a0708b6e904241fba410906906d02c10edba8807b7eea281fedb409041e28061a000c1f7f000003f04023a078bc1b16dc9cd8981b636b73af36606cdc1b3972d07bd5b841b61061079ac26a342633c5a6438070cdda407c1801ad6d81b622726b63ae625239078b81c222ad241c6e060e018227f20a0ec1d72369069c01d663aa07b88407ed018ea0fba438041e6700feba7041a706b0481e80078d5d068622181c6b0a0e01a6d3a707afc1bff42c5b306cfc9bdacceacaa9fbcd981d63060d41d6f362236078ac1b3372907bc5af41b3506eb588c7ec50dd941b7d06c9cacd1069bc1a69068d50d01e6567527a350b53068941bb7079e41e715f36700a1941a3306f941a2bc6da73a050c90bc1eae27a27b27c001998801833075b41c690a0d9b5b106cf49b5ac4ea4d808d01e29 (cond (Nat.blt j 28) 0x15660edb65805ad01ff7cbed86a0549ddc83b194a01ecfda6a04000cba43041dff077f72ebb52c1ecafd4b05db0007bd01f2a0b20076211041abf07bc658a906c10a3d01e2c07006f67f067f81f20732068801bb206e06080c07f882999acbec1d01e3c72e181dfa141ebe2ea066a01f6e06bf8bfdaa9ab196e1ce8165ba83a041d41ab862b831a04d94d9000ac078a01adcb819fc0a22f772a077d81a81c03b6e56010a0077f41bad7fb081f6906be41efd6a52b853607006b859cc1eff00280bd5ca01df406ae01f3073295ba72a0656e9ce8172a410a041abd07bee56dcca8166e06691b0028c295406e9d006fcc19f506bd513ca07be41db965ca73a059769ce810edc6580429c406bc01f6095c632a0537e95f706f952c1db65b69ce8150007f07bc436994a0119bdc4638060b81be2077b3b7ee9a81275001e81f0b06df8720507ce81aea07bb9bd58d819b4077a8182c27b7ea1a8165da43a043b594a01001e01d81b7a00dba7304600dca7304032e9cc1067941ae56fd0fb6bed2c10778819ac62e7bc6ed181ef62772751ed078c01b3a001c41cc1b7500edca404037290c195ca42a043b7256017b75e506ecd1f9cee5b690e810ed962804006c06262700ba76204ad8f0ecb76805ba03b6dda017a1fecba4907fb5042410fec95806dcb506c195cb72a04006306e8c1b657a76be638 0x10ec865804385cf3b3f6e281004884902d81ef0061b3fb6dd2410719c30be060f41961079d43d41a3d06c956de5b6dce8153101fbdc5b5068ec5981e6f064fc193d062bc1f270ed003f81fbe07f801c2c07fd83b72a60106cb41fa506cd6e9f50ec143f07dc81eea067f8183810c861729ca810af0b80edc85804186443c068d01f22079a83a018aa003ee9cac42c1a72db1b07fb6c4241001f6f0f7079cc2d9de41a670660e106706c941b670ed6b20ad07f85706d941fb507ecddfc02d4c901241b2c07da84067d90dc18306ddbc1f7806ef030630af0b00b1a72d41b04be0007da019f4060e02ad2067c81bc00e907ef41c356ae7c7078f41e3b060204074d41adedca7219043b29da0100e5ac060b818b279eb4a7aeb5c872a05fac18b5001e6a068f83901fb8070c1aa5a0eba768041984078dc1e356baebf52c15a8060a818ae6ad729ce811400ea079981a3a0e00ae06306007ee81f603f5067b91e827b1763060b9c9480b5003a419ef079941a390bf0ad7c1fb907ecc1c2b6a40b307fdc1bf907ca432a1960134e0709857f2060d03fb2d6017aa63b7a90ec965807b3f6a68101ae43b2e56014b807c4f207ec9ed86a0400e1078f41a310b707eac1c230a567c00ba764042a81fee06fc01f320b9652805da1ce2e72a1a810eca868043b6a1a0106fe87066f1d8e19750ec107cbc1af1))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x4672807b069bc1a7100cb96004032e540196b872a065ae9ca8153e0e006dfc4cc1d81d42d848c01680a0c81caa071d0607ce25b2e8a8196ca72a05b1207e9064a0dd5ff41e761cda81eae069001fbd0a2c858c1ee11247e706ad41fa506ed41fbb0b50b606dcc0261898107fa81ff20b312e06e0a1e81c700a0e81f3406607298c07ab81eac064a0192c063b0607cc01cac139dba721905bf418a507ad5ef01fb506ec4282109fe83f8192536603b3eea281ecbfd4b05b374004fc1afd07aa5ac01a36fae0681065f0036d0c81065dc02e08441061d81bb6fedb219041d8fb5eb29cf6cac12ff004e418c1c6507ad43e1eec1aa90a81230a19c1c690a3bc406e9c1fab7b207f6f307e00ed864041ca0065d81a380e007c901fac584a9976dce8106ce4007eb81f6a13413607ac83d5ee01aa60a512006007188282c6003729dc1071dc1f2507dcc1f750a60a18c1c6500ed985043a02901ba40a3a81ff27bc95a632a0729b50ec14c29393360a4ecb0a188196c07a90895cba2a0657298a8195ca83a04cc0029884c106d892a5f841eea06cc0cb80372dc417b02c39c1ef9ba2d41b04007d844a41ea7069ec3d41fa10a384032615c13f21b50ec1181c716e37f07a20618c40e4070ec01260a0f81c62070d01ea4069e03c81f7e0a2f8bbcbb83b721a01101c6f070bdb85fb9e801861762 (cond (Nat.blt j 31) 0x11a807df803fb6d41072dda0a7d570639c18f358a1300c207bec182f722063ac19ef006c06b829f4244bf1b690a81073cc187b0ed9658046901f7a07fa81fee181be01e172206aa15908071f8283c085e02bc2acec801ad073b44eb1b6a0a8107be8de31b6d0e8117d001ea01a81aa07fa81bfa0660a18168002a58d4106eec5a1084283d602d123ec0a6a8283b1bc72207c94182b06be41cf13f444f063ace00c965004b6fc061a81aac06a894f80260c981071dc1c6d0a0d41bb51c5843072a45944c436e596010fb74007c841af507fec5bc18bf061b01aa5a82d41b05cf8282095ba82a041cafa73d41b042e807ffc6ed43a0418ba0fec658041cbd0bb001ee80658b25bb52c1533071b41bab0ab005e803b72481c95ed4b054a81ee4005e45b81eeb0a18c1cbb13d073841be954282f56f0096536044ddfe81ef40b396ca83a041bab141ff90096502042e5942017ee3a20ec9508041db45ed72e0b81393ab072802fc3b41a6c06ea81fa207fa1cf0017317106f8cf0a0a55a45a01ee53630a0f41cb5104dc4c9fd41aad12b0a09d4d8fac02d948416eb07bb81ae20a4a01c62070e01b7e06e8029a00a080408491b981ebc0a0064d8b07eb001710a0ec1cb396ca82a041b7c0a5f81ffe00a8213041b7d16407b84cfc4cdfc41aa912707ebf72a58a410796e707ba81abe0a490032a5481 0x1112865b2d4e810adcb5ed4b0439c6b00fecb549043b0c901ff6001aa106a8c1ff547c0eb0029e50a4ec7b87b078c1f60439074d8d0098652041c3d0a18d7dc1f692ff078dc797f6e90641401fe072e7a636107fe81dfc064984070f818620a0d01825060f41dbc076b1e9c1c7a07bc21b2e8e8196cba3a043911dc1db60e607fc000a8dc1fe5072cc287162a7f4074c5cac1ff7072c4015040017a207ee0187a2b5061ef6e94c6410a0ee5b2e96812e04731a9fecb4190401d4c44127adb87319041fe90bf001f3e1a10619072f4078b02074a86e9df01ca8060ec2864006fc78428b70e30618c1c310a0dc1fad1b3067fc40eda4380418fa125060e428620a0c81ca6070bb729042416600a1f4e8018670ba3a11ab17a006f06f828b40e006cb81c2e074b01ce0feda419045905b44fc8b81c2b13c0a1ec7ec4f45bc1925733074857b018a917040007ac86e86f01f3817b060f81b2c070b029720a8801e028720a1b8ffd6c9cd50d029bd070a930a2a81ff807ea06c828b20ba0be0a380b00edc96043d8e3ea96da42a04606fc0282e141cbc16796da72a041f2706bc65b6d0e810dba868046a418303300a0e41ca7001b261a01030b70fb07298182f0a0e001b53b937a06edc19ef1a7006d019f206ad0698282806ed801b307bf41b717240bc067c41b7d0f8369060b01c790a0d401b21b0)) (cond (Nat.blt j 33) 0x127e1a2009f43b725a01009ec5dc027a0edc76804027822c009dc5f802761f7001ff54b8001ff60ed843804007fd036e10e01001ff40cb743804007fd032d90e01001ff267c009b42f400a2804e400a28d1a400a28058400a285cb400a6d41f000a2a5a9400a1e8036610c100287c00b98430400a8a002e99141002a2700ba5450400a8947fc007ef402610d01001fbd00b743204007ef403190d01001fbb009643404007eec02550d01001f2d00b542404007cac0255090100287b5e200296800a94130400a7c08e800a7d0183a002a216340028a74fe0028a600762010400a9d199c00a7b02972225607e81f771e9470075b4191907e847981ff57677bf37b078d41829060bd02028212850818b10a5f81db1065fc1ffb380222075b1d98de81828060b8cccb060b4e86cba5a04bf43f5fcb21750ec106dc040a1c83f81829074a9cac007dac1f69067b403f691410e1062b07b0adc3b214a01007f81dac064d81938062a81827edafd4b041f650028e6074f818b307590cac03fb25014a807fc561029740a1ac18a70608802a14c4196ca75a043066ec1f63001d6073a0a098296f2f9076e1f9decc19e606e981f62ba5d43b0401f6074f9ce028247b007f981c660a1b01c68070b8283e060bdc801de6076d81d7400dba5504192d7b00cba738041f30072981c24072901c2a0a2a828685ea (cond (Nat.blt j 34) 0x4bd01d3997edb5a0402ea18010c29e30768c196a531a40b0429b4077e8096b532a065ae8ca81070b4ca90428196cb52a0429ed4b506c101c0c2a78064b1dec1929066c819390a5d4192f069a41c7300b8755041bfc0a49018f3075e9b801eea0a6e86ec30019bb7a80edb968046dd6bc7069982922063d42068f01bc00a486e769d681063fc1d62076815a01d2a0a5d01d36066cee769ce8107f064dee5f506c1329710a0400a8a019a906ff01a82ea14a010a5bc1a25074c419ae07b852d41b041ce0c9ed85a041d3b7f4063e09c80077b01e24079e83b42c42af70a1d0ac4800b8657043b2e16010a8fc1e302ad07ab02dd4ca010718c18790ecb9680429e6077c81a38079e019a8078c819a40a589a92a5750ec10ec9528048b801c1e7b00ba8500402e14cc10ecb8680403b2e101063c41bf1060843bc18f40ec0a4f419eb070ec28e3062f25fb2d6810019770b85328042a6306989ff01bee07a801c722a100ba419b500ba3b6fea2c100b9819ba00b94b8402e4edfb86a0402e226800b87b7edda8100affb7e9da8100af49a802bcedbfa4b0402baed8fa4b0402b8ed7fa4b0402b627a00ad46cc02b4076d802b30778c02b22a300ac41e2b00ac01ef400abffb6e864100ab49fc02ac0f000aaffb61064100aa7fb6e824100a9ca9002a6feda4090402a41ad00a8ffb68424100a848ec0 0x1065dc20a2f828ba06ea82c0ac400728d4f029e70e5731b40b04000b753506576dce81c9db75a041861001bf996ca85a0428b83eb004984e470ae9c29371a2965a42b042a2413e0a4b82c436d4ca010abdc2b42a650a8dc38828bd06aa46ac38c5f01bf54270aaf002dd4dc1062c42d02e828aa4284290758829b00a6d01cae075a90b90b4197dca5d43b0429f596ca52a0400a2e42a2b0a8a41ebf07a9c1fa70a3a41b6f0a8079fc4cc28a90a8fc5f053659710ec1072c12c41cae0be078e83b2a5a010ad80032e59812a5075b81c34064c9ad429fc064d0b004bc1da90a6bc4b04b82ba3076ac1d71076941d770a685dc41c755b60a5fc1f2f07584bf8bc4193d064dc1a7d07ca42939064e02967060c41ee307ce65ee14a81063e029e80759863230a8b7da53a04bfcbf83581efdb9da53a041d7a065b800a58c1ebf5f71ec0669829eb2fb062c96d41eeb5b30cb73280400ecb62804ba5f07ba07a418af0a7a0007685aec29f312d27d078f459029fb079cd5f05c03a828ad0678c19ed07cc420a1ec287927e132067a49fc9d41f61069d41a397829277b606bfc19380648029a1071fc007cc04b01eb276b0a2f01e3c07a8858c1ec1e7816f0acbc28ac070999067a09f4c0e807ae81eb40a4f8207af81a68066f01939004d56f029253a57b4064d8297f3fa071f41eff0a68c18fe)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x15945e9068d4283b0a59429f5068d000640a9d8484f4b218296c0f406ee82afb1c2b3600b74170428fb0a0b4193906b9c4984841c33068841cef067e0193a0a8841ff70bb0a68c3b619601074e83ed494252b0798959028b2001e37077dc29f386db43a04008a7c2a710fc07af430a6a428f75e60a1ac6b8dcc6c03c028270a0841ff717606ad41936074941ceb074a429ed067f419a61b51791b60ff62807ff49dc29a10094ac782a700fb07af0032ea1810a69c29690a2f429e30819330c282d07ea429655e41ac3711ae0ee07ffc1ff5067bc1ab3064d018a20a2cc1e270a2ec19ea0a1f429e14b61b01ab6261b500282607dc01dea0a7800192a43ac28bb0a7842af2070b43ec1bb706f8402e905410e8681abe1e00dba858043dc28290a2d41c2996c853a04ccc293a067a819e50a2b828ac064bc3b618e0107fac2bc05829661350aed85a01de21b10a7a110a8d05b8293e0e10ab8c20779029ba0aba41f6a06ae83d01c260abb43981d761a07680a8a01da233f064b41f2e002b27167542bb50a5946c100a8cc5b4293d0bd0adc02a670f207accf07da42aea0a78419fd343cc3061b32576d2c12c3910e000ac9459530aecc29631ae382a3116b0a4ec2ecd07d9c29b70a6b4196d07acc29c3b654a010a9903bc1eb00ab9c19fa283c0612707e8028ea4e3953a41b0657690e81 (cond (Nat.blt j 37) 0x41c37072ec3594ca011cad44a44e81b3e721074c8183b00db8450429610a7dc1ba1001a41942a6c072e036e90e01071dc1b2f0a4fc40a7dc1b7f1260018819c6b8293607788500fb74504dfc49c4e43b594201071d000607c5b01b2d0c6ac1dbf00db745044d8df0006278a16a06fec1b2b062f82b3e071ec5a01c254e3070841b270a9941cb15b276d0e815b317613413a4d01c28f8069d460b0a01a76078a02c3a0aa903b24ca0100b51000418f76b800b650204cc5dd41ef5c9eb86a0404380a5ec5a83d805cf06c904b8a1340acdc1c74161101bf406fe81b200a6f02a30441b30772074c018f30a9f81a70529741a047201cfb190d841b601516106fc81b22062d41bf806bf829ba0acd41c7213f078d0dc7db43a056a84acb12706cb5dbc1d2d063c02a7b281a6d206d019e41c31cc4201539741a041a6a973ba1b0725f6d2c10c973280400a0ec1da10ec0a6fc056800b841304296f13e0ea00f066bc18c18f60eb0a4981b68001e290edb438042c221630a6c84e418370610ed9508061f6d0e8100db8400429b52360a7fe10ac42c1075e1af01a3d0a9b2106c42c1068f401c1c6e006071dc0142b2e0040ace400c58c00859000a3f81982976452d0920296e0f60abf41be00c7842ba113b4f7070d818b9068d04902a6406ba9306ee81ee607ed0187d0ba2e70a5e83de5f690e81 0x1062e01cf00658c2aee0aab81cfa0a6981972241b700a8b04e41a2b00cb95605f8d6899cc3063a81b650eda85804fd4fbdadc1a2e0a8e09a19062ac28b00a9f81abd002a01e6b17e1a452ba41a065ee9068107a9c32d48201529710a0400a31c18ff0a5f8196a06b80282406a981cf02b9062c01ce8064ec2ae66c2aee07d982aa60acc028b007d8828341723680d306cb9ac42a240688ce7bc06a06f9325fb52c106adc1c029e506ad8007d8028ae06ae84bc1f2008cf81af806eb0296a130074882a700a9d81ab606ad429e4001eff0a2b429fd13006ad419c7d829e307cbffb29064106acc2e5cca01524001dc1f41aba07ff81aa0073a8acc68018aa0738819350ab802bfd06aa950aba01f600aa80c0a5e018661029fa6ab07f8019ed075b02a6ec9d875a04516b081f3b0a0b4c36112a07e841aad5bf7ad36b0a594006d804a483e70a8a8007407a07607706adc1ffb069f41ce72b017d06a9c2bfa2429750618c8064c82abdfec954904a841ab20a590406cd05bc5d421f00f60a9a84cc1fec005985bb2769d681067fc00700720730a5841aa30a28c1cf70fc0a9ac036904c106aa45d80074177c9db85a07257692c10a5b41f2d0a1e5dcc19fd0a99c1aa60fb2ff6ac167f2790fa1720f9001f2f061cb276a1681067d000ada8b20365db43a041a700afb41ca207f170001b02a6f)) (cond (Nat.blt j 39) 0x429829e90a7941efb0afc42bed06ecc2a6f1f9074dc97a4073d470a9cc03b6a1011b51ec00dba13041e3f06b8c2a3307afc2ab50a4d41d370097522042a781a5424433073b032dd4e01072f402e5d041067981eb20ac801aa2067881d74169002bf9073ac2ab107aec29ab078b43b69d6011e6002bf706ee41bb7073a48842aaf0a6a400aba02cb80783840a78029bc073b8b1ab43d650a0428003b6d90132d069806c9de41bb6003881e82b2d07e942ae5062c81abc77818206bf01f613a6076dcbbc00790acb01fa40ab901abb3a60c29aa06fb0ec3b3ea1a814b21c00bd0bf0ab881ab9062bddd41bae07df8183d0adf42e99420106b9818ad3a914006ec06b0e9b2faa1a813a30709c6b800bb075b82abe074a82bbe07390f8c1ba00a6c868468d0842a60072c81bf00a9a81ca807688e8ddc42b793a4073801af50ec650807b3f61a81002e01ac1abb065c0e06bd42c38074942afb0a0e4bb86edc064d0d0aeec1c6706df430aa068e03bae57692c10a6b84dc5f400aee41b7b1e10a8dc1ca506baca244dae5f692c107c0a7f08c41a610095313045069b4ca5d0281329410a041eb9b94da1b046c0006a8ee4f686c107af06b801a316807f1bc002b41c7c06b882bb006dc82a2e0aeb028b60a7b029a407406b85f999ec1ec00ac0a640192806ba4282d06abc1cf92e20e65328041c3c (cond (Nat.blt j 40) 0x41c26062bc00fc3e706da02ea19601003f82bab1ed241f6f0a58c1fbd0a7e41eef0abd419b21c1ef15f30aab46c81aba0ae082b610acf419b6078bc1b27069d019e5060e1ad818ae43a0e23be0719cf947c000f70fd07ef029f85f207bb82af4066c46c42b4196b181ef006ca818e6201eec0065206041a770b3cc18ec06bfc1d690c1a7372a4af0a7070f400f50fb0a7d81b28063902a6207bb02af2066bd7c01be006ed81ccf84346706a981ab706bd4182606bf82b3e96cb85a041a7f728063f02a800f91a73b80759819e006bf01b2206bcc2b380abb01ee8003d43e029f30c9c42ae106bc41f350a1bc1d6307bd4014c804106ef02aa61f30a8a82a780add01d600a1901a660a9f86003cc3d43c83d82ceb482ce10053203040194814114426c07b941ee706bac2abd06bb4286b0a19c293d074fc1bb90aa8c2aa10adc46b828610a9ec31e51e21ea1f0eda4209041eac13c069a5bb0186c0aca90ec1ab443c06f901a34003b41bb743e43c42a1a006cb02829067b50fc2b29063d01ea3002342af42680a8e028fe1e706ba0edc2926003c035e530b7a6082ab907b8c1aab0a8dc1ef706b9c2a290798c00ef0ea0afc81bb40a9c01d382ca7a5073d87e820b2e828620a4e01d3a076f81a3e142a7c0a8d86a50a10dc1cf0181ce21c19ec07ae02b2606aa019e806b885bc00ee0e9282cb9 0x41bfd0a8cd2ed8b429f3a863209041f707bc4a207cf8292a0a9c003f6e9c107a9c19bf7f10aec5288293906dc02abd4a3004d429623fb06fe8f065d42b2c0618019e9078981b2f47b4a006bc42bb00a4a1284293806dbc2abc4a2004d02a2f7c1fa50b4a42a7b07c94407fd48888a88c01881bf907b8d96e9028107cc81c2406ab81f22079902b7206aa656e90a81061b1ba818e223a068a40131682a7807c901f22302b7c07fd1c07e8970aef82bbc07fc029760a9d088028ee282ba426806ef01fec0aaf08067a41f20079882b700adb828f43bd0c28f206ff81b6f0ada01e7a076e02c642320a7e8f8c1c38ebfca8a04006dcc3ae596010829f90a7dc3002aee06dc01db206888fa0fa4fa8012c1c2b7707fbc2a27070dc1ba53beb5ca43a0598cf98f9c1ba2002bb71f906ed41fa90abf4f0a2ec2d213ee4bd3ed00b9622041dfe17906d9828aa004a110a9bc1efb382a6b4c1f790a5b41fe70a88c3ae90e010659c1ef800dba42042b7107fa49141ef50abe4b0a2dc2cfd3eb0c1b29075cc1a7d1b407b9d2e41e6d264227cb8ed4b04012212406cb82af7063d0fb01a7f0af881a01b3e0829ed06cb018f33ef3ee001c2e3f20644f53ed004881fbd0aeb428bf0aebc7c41fe10abe57dc2b650ad8419ba078cdaf41a786ba3e106bb4183c0b2062c90f8f8b27a9da810829ec0a7a81c6c))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x48c11ec1da112626507bb401710b1d01c360afa89cd2881b74127076f81dac076801ae827426a075815b5490016c17007b141fb70750b59d50b1cc1c350afa49c92842af10b0f01aab33b070fc1aeb075dde00a4101042aa807ba83081f6206dc81dbc076a81ae627206c841d3e0bb5221ef268134005b85a42b370a3841db90abec8a129d2d81d6f069ac2941d61005b42b60076f0193d078d02a64074e82c7a0abf08c01d644764b3121233005a05b110b1bc2d280aacc297530706a9ccdc1c3b22c06b9d1d43081b6f064f01dff07de498c9ac2af107ac4006d88297c07af82b340aa901b2607dc8016a0aac4f0b1b41c2f2750abac1d41db718426907dc596e84281659740a048ec1aac1e8001ea80b71361e7005982aad18b882d220ace4b0b1a41c2b2710710a5edef41b3d26507aac1ea90abac8f4306da41973076cd96504281076a82d42a7e1e5134002b37a865319041e380953108041a2d077cc4d00182c64070982bba2634720acd01d7e266074d82ae80b1c81cf0073bb23b692814ab06fed098297706cdd7f02da57b69281a865309041e330e95308041a28077c87b4013c0670a8dd8c5624507e8c8c82969065f01c21422102b332019f00acbd2882a6d06cd829717b30a58cbd81b330a9d42aeb0065104041b3e4a7965ba1b047a00139182e90420122e06307dfc29653fe (cond (Nat.blt j 43) 0x10ae8460b3d81da7079cc1a3e0768c1d7d07edcc08ac85071cc193a4660718c9c0a8cdd01fa3006a4691607de93b01f780afa01bb22fa06e0b407fe939d2a99982ae207c91cace832fb6928126e2a74e1b72da1b0401a12be2ae2af066ec1da1273063e10881c3f4234e2002ca8071a8afc1afb076c01b610db8658041d7123e079a41e6747b73c463064d01c7b3c2ce14e026ec9ed76a0401a223e0673c1f710aefcbc41da114ab01f734e50af841bab062b42b41df1076adfe41b7c182a790c9c49a8af8037210c1079d81e363752a9078c01c76064c401a0065341f6f0aefcc0ecb658042bbc2ee075f8032d94012a800dc866041d7223907db93801ba6062a02b22076a83067d81e62371075a82b2c075d138c9d898c1f76872ba0b04d99ce0192c2a4060e001770ac801cb02370b1f81c607332a3075a81e7006bc4dbee7b61a81066dc44b6070f50ebfae842412ad064a41ef4b96da4b04d891bc8f80ecbfa8b041be90ac950c81d6d060c800b1e01c3a071a01d6e264079e90f90d00642c77070e42ca507f0ad9c1e41d7d0b5ac907eec50a484206bbc2c340719c1c650af075e498c1bb143e43d079941bae0a9ac2f01ca9005cc2b66077882c76070e02af4075e8607d9824b9075a82b22075801e3a06dd81de006ba87cc1b250bf005c82b65077848b02aff2a00819620a9a48e01ca9 0x41fac063982cbe481de40677432d8820106adc1dad48b881da907abceb83066d51da58b686c1071d0ae0007d06507e9c2bf5327076dc36cb8838c1fff0a0a480aefc1f67062c02bf70a7e4f07784191a076ad02e03290b2ec6072b41daf872da1b042b662b6523006d86c418c1fa74f907e942bf506efcc9c18e10e107ff41ec2cb9071ec2c2f2b84e7077d4af0282707adc29019a6079f41da90680aab41da34ee0ad941dad1442be4f407ac59cc1e6b737380371d1410abb80372104107cacaf81f2f27c0aea5cc02b391aa349e8acd3b4e006cc588186f381e22006c86b81ddf062f41e79075fc2b61076a419a20aaa42cb126e2b5065881c7b076841ea73a646e071ac9e0aacdf01fab006b5e07e893d01fa00afc01bba062f01d82cb4071d82c2a2b30a1d0500ca8620402ea18815732b4082aa607ef02cae26b409dcbacf07a901e643a32b7078f81ab5064fc01ae0b2c41c730b09cac12fdbc4ad81ab4075f4193e07a8c18e806c9001ad681f7e4f007df02bec06ed818b80720b2c01c720b098abd2f82cbe0c2cac0b0d3ea194e410aa8c29652e66ef06c88ad018e606a8c193c006ad807df13b81f7a0afa81bb4062d81c02cae071c02c242ad4bc0b2f0a2e506c8420aa8818e56ee079f0193b2b306a8801aa1a62662e437e06f5c1f790af9cbe41da934ad01f7b4ed0afa41bb3)) (cond (Nat.blt j 45) 0x1281ce14b806cc4900c3930acd8dac29f80a7e81f02d02cf2072d03e8f102a2607fd02a2e6ab0ae082b2807cf82cb70adf81ac1dbc077e01eb47a74ae06ee81d4bdc197d0618801ee1eb1ea6ab00cba74041ab02f52fd0adf1b0779001e91e71ec4029f52a80b10b3bc1cb10b194bb93f4c0789cf8178c92c2b333680790b3f41b28563537072f4f06cb4258c420115490307bb019bbb74da1b041ff72e900d0ae112c41ff6b6da43a0401b62ba002aff2e51b5b63da1b052b401e10c80acac2a42cf53370a9fc1ffd061a42a7b06c814bc1cb507fac2afd2e32f607ccc6ced93686c14b64ab006fc60aca41bc29c18ed069e82a7d0fd06bf81b200780078450b5ec1b82982ce4072982b62078a8b901db00c1eb607bd81a79dc9741905ef1eb401bc2f30c29e827b0ac982902ce2072901b353b347b071e82065bc2a7a07fe0186406bec1fe60618c2af8006f82063e01e6d07faca98af42b6307c8c01bd06a0a20b3803a0282e07eb8282407eb148018e80aff02bfa06f98cb01dbc20180d2e70af90186e07db029fe0af8818b5082ab4503078b01de60afc01a55c5f079a8a942b620631c1a3607af0af06071e11e401bc0b2fc1ca10b0d4af93b42ced6ff07ab418bd2e406acc2b6b065b018f700398282c18b0af8829fc2770a0881f6a062cccd42801a01faa0afe0ca81dba78b942bfa (cond (Nat.blt j 46) 0x10a8bdc2f80739c1cbd4be33c079bc1e712b056856e0a8a42bb10122212201fd07fc81bf3064ec20ae881b772af064e81b630aae01ef4070d01ff40afa829780a5d01e6c0aec02bae56d2bb2f72fd26a01122007fc4196207afc18fc073942cad0a5dc2aab2ef0afa6db2a0e81072a81ff20a1070c819ef00f1fe07af418fa0b1ac28e1081fef06fc019384295f50aaa41ce300e1fd0c2d240b1a82db93740a8a829f42f42f3073881cb84e30adf97d01936064dc1b3f06fbc2ab80aad95a08b029f00aac0272b0ab882be8079b16d018b80b1e15a42a20070dc2ba456a007f1d8c1ae35384bb1ac007ecc0b1a02c6a0b4b14b040b4e81e66077c82be409ccc1bed0aad81fec06bc9532356173e079a9ca42be607cd802cbf45077a41afa2f350324c820107fb01fe0070b17d44e0286000907a8432cc82010b1982ba60ae901de407df8408bc0ac511bc0a5a8283e0af804d81fea070a801c7d82cf9072ec2b77064bc1b380aab4ee020aaec1ee707ba5c914d41abd4ed0061f53290b5dc2cf8072e82b76070a0197b079889d44fc58419a207cb801ef142cf7072e4ed82c615250b4942c635eb078bdcb01be60aabc1fe506fbc1ce5393ad4b41eb9077d5c882ab90965308041b31077e83b6d8e0107dac1ef563b842a042b2a077901ffc1280a0d001f00b50b48543cd082ae71a9067801ee1 0x10020c433400545d005301fb400623e431b6e9281005508f1cac0146371b6e0e810043a20043a3005201e2e005067067a80101981c27004065064c00182be20060abb4018dd80182b2b00633900622a06bc40148a81b6900422c079b400c8adc800088a81e6f008a5a0b1e080ac802d282e50ae8832ef2fc2e306307e902bb607fea5f6d0e81079cc1bfa06da82bf13f20aafc1ffb3fc07bec1c3b008898227182b22560078a05079d024fe0dcd50c42aec16206fe42bf2541b65079d81e2e56d581dfe07e801f2a0aed82b60077e81df413e5c286a0a0c805c2d370af07088dc42ae106fe0022022558dc82b20094f82afc07bc01eea077e01df20aed01dfc56b073079d0cb42c287a60a1a82ab6008915081e7133840193b4e00ad0aba42869072f53edcc82abb077ec1830002d26073a17e8a8c1b793c1df407be002220b1bc28e50b1c48142379))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3021]
      cases h 2 3 4 <;> cases h 11 12 13 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_case2Proof
