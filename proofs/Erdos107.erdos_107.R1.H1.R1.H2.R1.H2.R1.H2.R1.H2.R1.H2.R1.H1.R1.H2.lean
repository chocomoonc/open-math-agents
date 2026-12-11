import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  ¬ (h 2 7 8 = true ∧ h 6 8 10 = true) →
  h 2 7 8 = true →
  h 1 2 4 = true →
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
  h 1 2 3 = true ∧ h 11 12 13 = true →
  ¬ (h 2 7 8 = true ∧ h 6 8 10 = true) →
  h 2 7 8 = true →
  ¬ (h 1 2 4 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5
  by_cases c0 : g 1 2 4 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2096 original clauses, 341
learned clauses, 12329 unit-propagation hints, max 94 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [P D J K], [P B D F]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1T A B D F, .m3T A B D F, .m3F A B D I, .m1F A B D J, .m3F A B D M, .m2F A B E I, .m2F A B E J,
  .m2F A B E M, .m2F A B F J, .m1F A B J M, .m1F A B J Q, .m3F A D E F, .m2F A D E J, .m2F A D F J, .m1F A D J M,
  .m2F A D J M, .m3F A D J M, .m2F A D J Q, .m3F A D J Q, .m2F A E J M, .m3F A E J M, .m2F A F J M, .m3F A F J M,
  .m3F A J M O, .m3F A J M Q, .m3F A J O Q, .m3F A M O Q, .m2T B D E F, .m3T B D E G, .m1T B D E I, .m2F B D E I
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E I, .m1T B D E J, .m3T B D E J, .m1T B D E M, .m3T B D E M, .m1T B D F G, .m3T B D F G, .m3T B D F I,
  .m1T B D F J, .m3T B D F J, .m3T B D F M, .m3T B D G L, .m3F B D I O, .m1F B D J M, .m2F B D J M, .m3F B D J M,
  .m1F B D J Q, .m2F B D J Q, .m3F B D J Q, .m2F B D J R, .m3F B D J R, .m3F B D K M, .m3T B F G K, .m2F B F J M,
  .m3F B F J M, .m2F B F J Q, .m3F B F J Q, .m1F B J K M, .m3F B J M Q, .m3T B J Q R, .m3T B K M O, .m3F B M O Q
]
private def sp2 : List (OrigSpec) := [
  .m1F D E F G, .m2T D E F G, .m1F D E F I, .m3F D E F I, .m3T D E F K, .m1F D E F M, .m3F D E F M, .m3T D E F R,
  .m1F D E G I, .m2F D E I K, .m3F D E I K, .m2F D E I M, .m2F D E I Q, .m2F D E J K, .m3F D E J K, .m2F D E J M,
  .m3F D E J M, .m2F D E J O, .m2F D E J Q, .m1F D E K M, .m1F D E K O, .m1F D E K Q, .m1F D E K R, .m2F D E M O,
  .m2F D E Q S, .m1T D F G I, .m2F D F G I, .m3F D F G I, .m1T D F G J, .m2F D F G J, .m1F D F G K, .m3T D F G K
]
private def sp3 : List (OrigSpec) := [
  .m3T D F G L, .m3F D F G O, .m1F D F I K, .m2F D F I K, .m3T D F I M, .m3T D F I O, .m2F D F J K, .m3F D F J K,
  .m1T D F J M, .m2F D F J M, .m3F D F J M, .m1F D F J Q, .m2F D F J Q, .m3F D F J Q, .m2F D F J S, .m1T D F K L,
  .m1F D F K M, .m2F D F K M, .m3F D F K M, .m1F D F K O, .m2F D F K Q, .m3F D F K Q, .m2F D F K R, .m3F D F K R,
  .m2F D F M O, .m3F D F M O, .m2F D F M Q, .m2F D G I K, .m2T D G I K, .m3T D G I L, .m3T D G K L, .m2F D G K M
]
private def sp4 : List (OrigSpec) := [
  .m3F D G K M, .m2F D G K O, .m3F D G K O, .m1F D I J Q, .m3T D I K L, .m1F D I K M, .m2F D I K M, .m3F D I K M,
  .m2F D I K O, .m3F D I K O, .m2F D I M O, .m2T D J K L, .m3T D J K L, .m3T D J K M, .m3T D J K Q, .m1T D J K R,
  .m3T D J K S, .m2F D J M O, .m3F D J M O, .m1T D J M Q, .m2F D J M Q, .m3F D J M Q, .m3T D J M Q, .m3F D J M R,
  .m3F D J O Q, .m3F D J Q R, .m3F D J Q S, .m3T D K M O, .m3T D K O R, .m3F D M O Q, .m3F D M R S, .m1F E F G I
]
private def sp5 : List (OrigSpec) := [
  .m1T E F G I, .m2F E F G I, .m3F E F G I, .m2T E F G L, .m1F E F I J, .m1F E F I K, .m1T E F I K, .m3T E F I K,
  .m2T E F I L, .m3F E F I M, .m3F E F J K, .m3F E F J L, .m1F E F J M, .m1T E F J M, .m2F E F J M, .m3F E F J M,
  .m3F E F J Q, .m2T E F J R, .m2T E F K L, .m1F E F K M, .m3F E F K M, .m2F E F K R, .m2F E F M Q, .m1F E G I J,
  .m3T E G I L, .m2T E G L R, .m3T E G L R, .m2T E I J K, .m2T E I K L, .m1T E I K O, .m3F E I K S, .m1T E I R S
]
private def sp6 : List (OrigSpec) := [
  .m2T E J K L, .m3T E J K L, .m3F E J K M, .m1T E J K O, .m3F E J L M, .m2T E J M O, .m3F E J M Q, .m2T E J O R,
  .m2T E J Q R, .m3T E K M O, .m2T E K M R, .m2T E K R S, .m3T E K R S, .m3F E M O Q, .m2T E M O R, .m1F F G I J,
  .m1F F G I K, .m3F F G I K, .m1F F G I L, .m3F F G I L, .m2F F G I M, .m1F F G I O, .m3F F G I O, .m2F F G J M,
  .m1T F G K M, .m1T F G K O, .m3T F G K O, .m2F F G K Q, .m1F F G L O, .m2F F G L O, .m2T F G L O, .m3F F G L O
]
private def sp7 : List (OrigSpec) := [
  .m3T F G L O, .m2T F I J K, .m2T F I K L, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m1T F I K O, .m2F F I K O,
  .m3F F I K O, .m2F F I K Q, .m1T F I K R, .m2T F I L O, .m3T F I L O, .m2T F I L R, .m1T F I M O, .m2F F I M O,
  .m2T F I O R, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m2T F J K M, .m3F F J K M, .m1F F J K Q, .m1F F J L M,
  .m3F F J L M, .m2T F J L O, .m2F F J M Q, .m3F F J M Q, .m3T F J O R, .m2T F J Q R, .m3F F J R S, .m2T F J S T
]
private def sp8 : List (OrigSpec) := [
  .m3T F J S T, .m2F F K L M, .m2F F K L O, .m3F F K L O, .m1F F K M O, .m2T F K M O, .m3T F K M O, .m3F F K M Q,
  .m3T F K O Q, .m3F F K O R, .m3T F K O R, .m2T F K R S, .m3T F K R S, .m3T F L M O, .m3T F L O Q, .m3T F L O R,
  .m3F F M O Q, .m2T F M O R, .m3T F M O S, .m3T F O Q R, .m1F G I J K, .m2T G I J K, .m1F G I J M, .m3F G I J M,
  .m1F G I J O, .m2T G I K L, .m3T G I K L, .m1T G I K M, .m2F G I K M, .m3F G I K M, .m1T G I K O, .m2T G I K O
]
private def sp9 : List (OrigSpec) := [
  .m3T G I K O, .m1T G I K Q, .m1T G I K R, .m1T G I K S, .m1F G I L O, .m1T G I L O, .m2T G I L O, .m1T G I L R,
  .m2T G I L R, .m1T G I M O, .m2T G I M O, .m3T G I M O, .m1T G I M R, .m1T G I M S, .m3T G I M S, .m1F G I O Q,
  .m2T G I O R, .m2T G I O S, .m3T G I O S, .m2T G I Q R, .m3T G I Q R, .m2T G I R S, .m2T G J K L, .m3T G J K L,
  .m2F G J K M, .m1T G J L O, .m2F G J L O, .m2T G J L O, .m2F G K L O, .m1T G K M O, .m2T G K M O, .m3T G K M O
]
private def sp10 : List (OrigSpec) := [
  .m3T G K M Q, .m2T G K M R, .m3T G K M R, .m2T G K O R, .m3T G K O R, .m2T G L M O, .m3T G L M O, .m1F G L O R,
  .m3T G L O R, .m2T G L O S, .m3T G L O S, .m3F G M O Q, .m1T G M O R, .m1T G O Q R, .m3T G O Q R, .m2T I J K L,
  .m3T I J K L, .m2T I J K M, .m1T I J K O, .m1F I J L O, .m2T I J L O, .m2T I J M O, .m2T I J O R, .m2T I J O S,
  .m1T I K L M, .m2F I K L M, .m2F I K L O, .m1F I K M O, .m2T I K M O, .m3F I K M O, .m1F I K M Q, .m2F I K M Q
]
private def sp11 : List (OrigSpec) := [
  .m3F I K M Q, .m1F I K M R, .m2F I K M S, .m3F I K M S, .m2F I K M T, .m3F I K M T, .m1F I K O Q, .m3F I K O Q,
  .m1F I K O R, .m3T I K O R, .m3T I K O S, .m1F I K Q R, .m2T I K Q R, .m2F I K Q S, .m2F I K R S, .m2T I K R S,
  .m2T I L M O, .m1F I L O Q, .m2F I L O Q, .m1F I L O R, .m2F I L O T, .m1F I L Q R, .m2F I M O Q, .m3F I M O Q,
  .m3F I M O R, .m1F I M Q R, .m2F I M R S, .m3T I O Q R, .m3F I O Q T, .m1T I O R T, .m1T J K L M, .m1T J K L O
]
private def sp12 : List (OrigSpec) := [
  .m1F J K M O, .m2T J K M O, .m1F J K M Q, .m2F J K M Q, .m1F J K M R, .m2F J K M R, .m2F J K M S, .m2F J K M T,
  .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m1F J K O R, .m2F J K O T, .m1F J K Q R, .m1T J K Q R, .m2F J K Q R,
  .m2F J K Q S, .m3F J K Q S, .m2F J K Q T, .m2F J K R S, .m2T J L M O, .m1F J M O Q, .m2F J M O Q, .m2T J M O Q,
  .m3F J M O Q, .m1F J M O R, .m3F J M O T, .m1F J M Q R, .m2F J M Q R, .m2T J M Q R, .m3T J M Q R, .m1F J M Q S
]
private def sp13 : List (OrigSpec) := [
  .m1T J M Q S, .m2F J M Q S, .m2F J M Q T, .m3F J M Q T, .m3F J M R T, .m2F J M S T, .m2T J M S T, .m3F J M S T,
  .m1T J O Q R, .m2F J O R S, .m2F J Q R S, .m3F J Q R S, .m2F J Q S T, .m3F J Q S T, .m2T J R S T, .m3T J R S T,
  .m2F K L M S, .m2F K L O Q, .m2F K L O R, .m2F K L O T, .m2F K L Q R, .m2F K L Q T, .m2F K L R S, .m1F K M O Q,
  .m2F K M O Q, .m1T K M O R, .m2T K M O R, .m3T K M O R, .m2T K M Q R, .m3T K M Q R, .m1F K O Q R, .m2T K O Q R
]
private def sp14 : List (OrigSpec) := [
  .m3T K O Q R, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m3T K O R S, .m2T K O R T, .m3T K O R T, .m2F K O S T,
  .m2T K O S T, .m2T K Q R S, .m3F K Q S T, .m3T K Q S T, .m3T K R S T, .m1T L M O R, .m1T L O Q R, .m3T L O Q R,
  .m1T L O Q T, .m3T L O Q T, .m3T L O R S, .m1T L O R T, .m2T L O R T, .m3F L O R T, .m3T L O R T, .m3T L O S T,
  .m2F L Q R T, .m3T L R S T, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q T, .m3F M O Q T, .m2F M O R T
]
private def sp15 : List (OrigSpec) := [
  .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m1F M Q R T, .m2F M Q S T, .m2T M Q S T,
  .m3F M Q S T, .m1T O Q R S, .m2T O Q R S, .m3T O Q R S, .m1T O Q R T, .m2T O Q R T, .m3T O Q R T, .m2F O Q S T,
  .m2T O Q S T, .m3F O Q S T, .m1F O R S T, .m1T O R S T, .m2F O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T,
  .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E L
]
private def sp16 : List (OrigSpec) := [
  .k5 A B D F G, .k5 A B D F I, .k5 A B D F K, .k5 A B D F L, .k5 A B D J K, .k5 A B D K L, .k5 A B E G K, .k5 A B E G L,
  .k5 A B E G O, .k5 A B E I L, .k5 A B E K L, .k5 A B E L R, .k5 A B F G L, .k5 A B F I L, .k5 A B F K L, .k5 A B J K L,
  .k5 A D E F G, .k5 A D E F L, .k5 A D E G L, .k5 A D E G O, .k5 A D F G L, .k5 A D F I L, .k5 A D F K L, .k5 A D F L O,
  .k5 A D F L R, .k5 A D J K L, .k5 A E F G L, .k5 A E F K L, .k5 A E F L O, .k5 A E F R S, .k5 A E G K L, .k5 A E G L O
]
private def sp17 : List (OrigSpec) := [
  .k5 A E G O R, .k5 A E G R S, .k5 A F G K L, .k5 A F G K O, .k5 A F G L O, .k5 A F G R S, .k5 A F J K L, .k5 A G I K L,
  .k5 A I J K L, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E F R,
  .k5 B D E G I, .k5 B D E G L, .k5 B D E G O, .k5 B D E I L, .k5 B D E J M, .k5 B D E K L, .k5 B D E M O, .k5 B D E M Q,
  .k5 B D E M R, .k5 B D E O R, .k5 B D E Q R, .k5 B D F G K, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F G Q
]
private def sp18 : List (OrigSpec) := [
  .k5 B D F I K, .k5 B D F I L, .k5 B D F I M, .k5 B D F I O, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J Q, .k5 B D F J S,
  .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L O, .k5 B D F L R, .k5 B D F M O,
  .k5 B D F M Q, .k5 B D F O R, .k5 B D F Q R, .k5 B D F S T, .k5 B D G I K, .k5 B D G I L, .k5 B D G I R, .k5 B D G K L,
  .k5 B D G L O, .k5 B D G L R, .k5 B D G O S, .k5 B D I K L, .k5 B D I L R, .k5 B D J K L, .k5 B D J M O, .k5 B D J Q R
]
private def sp19 : List (OrigSpec) := [
  .k5 B D K Q R, .k5 B D L O R, .k5 B D M Q R, .k5 B E F G L, .k5 B E F K L, .k5 B E F K R, .k5 B E F L O, .k5 B E G K L,
  .k5 B E G L O, .k5 B E G L R, .k5 B E G O S, .k5 B E I K L, .k5 B E I L O, .k5 B F G K L, .k5 B F G K O, .k5 B F G L O,
  .k5 B F I K L, .k5 B F K R S, .k5 B G I K O, .k5 B I J K L, .k5 B J M Q R, .k5 B J Q R T, .k5 B K O R S, .k5 D G I K L,
  .k5 D G I K O, .k5 D G L O S, .k5 D I J K L, .k5 D I L O T, .k5 D I M O R, .k5 D J K M O, .k5 D J K M Q, .k5 D J K M T
]
private def sp20 : List (OrigSpec) := [
  .k5 D J K O R, .k5 D J K Q R, .k5 D J K R S, .k5 D J L O R, .k5 D J M O R, .k5 D J M O T, .k5 D J M Q R, .k5 D J M R S,
  .k5 D J O Q R, .k5 D J O R S, .k5 D J O R T, .k5 D J Q R S, .k5 D J Q R T, .k5 D J Q S T, .k5 D J R S T, .k5 D K M O R,
  .k5 D K M O S, .k5 D K M Q R, .k5 D K O Q R, .k5 D K O R S, .k5 D K O R T, .k5 D K R S T, .k5 D M Q R S, .k5 E F G K L,
  .k5 E F G K O, .k5 E F G L O, .k5 E F G L R, .k5 E F G M O, .k5 E F G O R, .k5 E F G O S, .k5 E F G Q R, .k5 E F G R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I K L, .k5 E F I K R, .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F I O S, .k5 E F I Q R,
  .k5 E F I R S, .k5 E F J K L, .k5 E F J M O, .k5 E F J O R, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R, .k5 E F K O S,
  .k5 E F K O T, .k5 E F K Q R, .k5 E F K Q S, .k5 E F K R S, .k5 E F L M O, .k5 E F L O R, .k5 E F L O S, .k5 E F L O T,
  .k5 E F L Q R, .k5 E F L R S, .k5 E F M O R, .k5 E F O Q R, .k5 E F O R S, .k5 E G I K L, .k5 E G I K O, .k5 E G I K R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G I L O, .k5 E G I M O, .k5 E G J K L, .k5 E G K M O, .k5 E G K O R, .k5 E G K R S, .k5 E G L M O, .k5 E G L O R,
  .k5 E G L O S, .k5 E G L O T, .k5 E G L Q R, .k5 E G L R S, .k5 E G M O R, .k5 E G O Q R, .k5 E G O R T, .k5 E I J K L,
  .k5 E I K M R, .k5 E I K Q R, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L R T, .k5 E I O Q R, .k5 E J O Q R,
  .k5 E K M O R, .k5 E K M Q R, .k5 E K M R S, .k5 E K O Q R, .k5 E K O Q T, .k5 E K O R S, .k5 E K O R T, .k5 E L O Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 E L O R S, .k5 E L O R T, .k5 E L O S T, .k5 E L R S T, .k5 E M O Q R, .k5 F G K M O, .k5 F G K O R, .k5 F G K O S,
  .k5 F G K Q R, .k5 F G K Q S, .k5 F G K R S, .k5 F G L M O, .k5 F G L O R, .k5 F G L O S, .k5 F G L O T, .k5 F G L Q R,
  .k5 F G L Q S, .k5 F G L R S, .k5 F G O Q R, .k5 F G O R S, .k5 F I J K L, .k5 F I J M S, .k5 F I K O R, .k5 F I K Q S,
  .k5 F I L O S, .k5 F I L O T, .k5 F I M O R, .k5 F I M Q R, .k5 F I O Q R, .k5 F I O R S, .k5 F J M O R, .k5 F J M O S
]
private def sp24 : List (OrigSpec) := [
  .k5 F J M O T, .k5 F J M Q R, .k5 F J O Q R, .k5 F J Q S T, .k5 F J R S T, .k5 F K M O R, .k5 F K M O S, .k5 F K M Q R,
  .k5 F K M R S, .k5 F K O Q R, .k5 F K O Q T, .k5 F K O R S, .k5 F K O R T, .k5 F K Q R S, .k5 F L M O R, .k5 F L O Q R,
  .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q S T, .k5 F L R S T, .k5 F O Q R S, .k5 F O Q R T, .k5 F O R S T,
  .k5 G I J K L, .k5 G I J Q R, .k5 G I J Q S, .k5 G I K M O, .k5 G I K M S, .k5 G I K O R, .k5 G I K O S, .k5 G I K O T
]
private def sp25 : List (OrigSpec) := [
  .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I K R T, .k5 G I K S T, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T,
  .k5 G I L Q R, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R,
  .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R S, .k5 G I R S T, .k5 G J O Q R,
  .k5 G K M O R, .k5 G K M O S, .k5 G K M O T, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S, .k5 G K M S T, .k5 G K O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 G K O R S, .k5 G K O R T, .k5 G K O S T, .k5 G K Q R S, .k5 G K Q R T, .k5 G K R S T, .k5 G L M O R, .k5 G L M R S,
  .k5 G L M S T, .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L R S T, .k5 G M O Q R, .k5 G M Q R S,
  .k5 G M R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R,
  .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R
]
private def sp27 : List (OrigSpec) := [
  .k5 I J K Q R, .k5 I J L M O, .k5 I J L O S, .k5 I J L O T, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M R S,
  .k5 I J O Q R, .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R,
  .k5 I K O Q R, .k5 I K O R S, .k5 I K O R T, .k5 I K Q R S, .k5 I K R S T, .k5 I L M O R, .k5 I L O Q R, .k5 I L O R S,
  .k5 I L O R T, .k5 I M O Q R, .k5 I O Q R S, .k5 I O Q R T, .k5 J L O Q R, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T
]
private def sp28 : List (OrigSpec) := [
  .k5 J M R S T, .k5 J O Q R S, .k5 J O Q R T, .k5 J Q R S T, .k5 K M O Q R, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S,
  .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T,
  .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T,
  .k5 M O Q R S, .k5 M O Q R T, .k5 O Q R S T, .k6 A B D G I J, .k6 A B D G J M, .k6 A B D I J M, .k6 A B D I J O, .k6 A B D I J Q
]
private def sp29 : List (OrigSpec) := [
  .k6 A B D I J R, .k6 A B D I J S, .k6 A B D I J T, .k6 A B D I K M, .k6 A B D I K O, .k6 A B D I M Q, .k6 A B D I M S, .k6 A B D I M T,
  .k6 A B D I O Q, .k6 A B D I Q R, .k6 A B D I Q T, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M R, .k6 A B D J M S, .k6 A B D J M T,
  .k6 A B D J O Q, .k6 A B D J O T, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J R T, .k6 A B D J S T,
  .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D Q R S
]
private def sp30 : List (OrigSpec) := [
  .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F I J, .k6 A B E F J M, .k6 A B E F J Q, .k6 A B E F J S, .k6 A B E F J T, .k6 A B E F M Q,
  .k6 A B E G I J, .k6 A B F G I J, .k6 A B J M O Q, .k6 A B J M Q R, .k6 A B J M Q T, .k6 A B J M R S, .k6 A B J Q R S, .k6 A B J Q S T,
  .k6 A B M Q R S, .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E F J M, .k6 A D E G I J, .k6 A D E K M Q, .k6 A D F G I J, .k6 A D F K M Q,
  .k6 A D F K O Q, .k6 A D F M O Q, .k6 A D J M O Q, .k6 A D J M Q R, .k6 A D J M Q S, .k6 A D J M Q T, .k6 A D J M R S, .k6 A D J M R T
]
private def sp31 : List (OrigSpec) := [
  .k6 A D J M S T, .k6 A D J O Q T, .k6 A D J O R T, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J Q S T, .k6 A D J R S T, .k6 A D M O Q T,
  .k6 A D M O R S, .k6 A D M O R T, .k6 A D M O S T, .k6 A D M R S T, .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F I J M, .k6 A E F I J Q,
  .k6 A E F I J T, .k6 A E F I K M, .k6 A E F I M Q, .k6 A E F I O Q, .k6 A E F J M Q, .k6 A E F J M S, .k6 A E F J M T, .k6 A E F J O Q,
  .k6 A E F J Q R, .k6 A E F M O Q, .k6 A E F M Q T, .k6 A E F Q R S, .k6 A E F Q R T, .k6 A E F Q S T, .k6 A E G I J S, .k6 A E I M O Q
]
private def sp32 : List (OrigSpec) := [
  .k6 A E J M O Q, .k6 A E J M Q T, .k6 A E J O Q T, .k6 A E J Q R S, .k6 A E M O Q T, .k6 A E M O R S, .k6 A E M Q S T, .k6 A F G I J M,
  .k6 A F G I J Q, .k6 A F G I J R, .k6 A F G I J T, .k6 A F J O Q T, .k6 A F J Q R S, .k6 A F J Q S T, .k6 A F J R S T, .k6 A F M Q R S,
  .k6 A F Q R S T, .k6 A G I J O Q, .k6 A I J Q R S, .k6 A J M O Q T, .k6 A J M O R S, .k6 A J M O R T, .k6 A J M Q R S, .k6 A J M Q S T,
  .k6 A J M R S T, .k6 A J O R S T, .k6 A J Q R S T, .k6 A M O R S T, .k6 A M Q R S T, .k6 B D I K M Q, .k6 B D I K M S, .k6 B D I K M T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D I K O Q, .k6 B D I K Q T, .k6 B D J M O Q, .k6 B D J Q R T, .k6 B D J Q S T, .k6 B D K M Q R, .k6 B D K M Q S, .k6 B D M Q S T,
  .k6 B E F I J Q, .k6 B E G I J S, .k6 B E I M O Q, .k6 B E J K M Q, .k6 B E J L O Q, .k6 B E J M O Q, .k6 B E J Q R S, .k6 B F G I J S,
  .k6 B F G K M Q, .k6 B F G K O Q, .k6 B F I K M Q, .k6 B F I K M S, .k6 B F J K O Q, .k6 B F J L O Q, .k6 B F J L O T, .k6 B F J Q R S,
  .k6 B J K O R S, .k6 B J K O R T, .k6 B J M O R T, .k6 B J Q R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F I J M
]
private def sp34 : List (OrigSpec) := [
  .k6 D E F I J Q, .k6 D E F I J R, .k6 D E F I J S, .k6 D E F I J T, .k6 D E F I K M, .k6 D E F I M T, .k6 D E F J M Q, .k6 D E F J M T,
  .k6 D E F J O Q, .k6 D E F J Q R, .k6 D E F J Q S, .k6 D E F J Q T, .k6 D E F J R S, .k6 D E F J S T, .k6 D E F K M Q, .k6 D E F K M S,
  .k6 D E F K M T, .k6 D E F K O Q, .k6 D E F K O T, .k6 D E F M O Q, .k6 D E F M Q S, .k6 D E F M R S, .k6 D E G I J M, .k6 D E G I J O,
  .k6 D E G I J Q, .k6 D E G I J S, .k6 D E G I J T, .k6 D E G I R T, .k6 D E G J M T, .k6 D E G J Q T, .k6 D E I M O Q, .k6 D E I M Q T
]
private def sp35 : List (OrigSpec) := [
  .k6 D E J Q S T, .k6 D E K O Q T, .k6 D E K O R T, .k6 D E M Q R S, .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q,
  .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K M, .k6 D F G I K O, .k6 D F G I L M, .k6 D F G I L O, .k6 D F G I M Q,
  .k6 D F G I O Q, .k6 D F G I O T, .k6 D F G J K M, .k6 D F G J M T, .k6 D F G J Q R, .k6 D F G K M Q, .k6 D F G K O Q, .k6 D F G K O T,
  .k6 D F G K S T, .k6 D F G L O Q, .k6 D F G L O T, .k6 D F G M O R, .k6 D F G M S T, .k6 D F I K M Q, .k6 D F I K M S, .k6 D F I K M T
]
private def sp36 : List (OrigSpec) := [
  .k6 D F I K O Q, .k6 D F I K R S, .k6 D F I L O Q, .k6 D F I L O T, .k6 D F K M O Q, .k6 D F K O Q T, .k6 D F K O R S, .k6 D F K O R T,
  .k6 D F K Q R S, .k6 D F K R S T, .k6 D F M O Q S, .k6 D F M O Q T, .k6 D F M O R S, .k6 D F M O R T, .k6 D F Q R S T, .k6 D G I K O Q,
  .k6 D G K M O Q, .k6 D I K M O Q, .k6 D I K M O S, .k6 D I K O Q T, .k6 D I K O R S, .k6 D I M O R S, .k6 D I Q R S T, .k6 D J M Q R T,
  .k6 D J M R S T, .k6 D J Q R S T, .k6 D M O Q S T, .k6 D M Q R S T, .k6 E F G I J M, .k6 E F G I J O, .k6 E F G I J Q, .k6 E F G I J R
]
private def sp37 : List (OrigSpec) := [
  .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I O Q, .k6 E F G J L M, .k6 E F G J L O,
  .k6 E F G L O Q, .k6 E F G L O T, .k6 E F K O R T, .k6 E J M O R S, .k6 E J M Q R T, .k6 E M O Q S T, .k6 E M Q R S T, .k6 F G I J M O,
  .k6 F G I J M Q, .k6 F G I J M R, .k6 F G I J M T, .k6 F G I J O Q, .k6 F G I J Q R, .k6 F G I J Q S, .k6 F G I J Q T, .k6 F G I J S T,
  .k6 F G I K M S, .k6 F G I K M T, .k6 F G I K O Q, .k6 F G I L O Q, .k6 F G I L O T, .k6 F G J L O Q, .k6 F G J Q R S, .k6 F G K O Q T
]
private def sp38 : List (OrigSpec) := [
  .k6 F G K O R T, .k6 F I K M O Q, .k6 F I K R S T, .k6 F I L O Q T, .k6 F J K Q S T, .k6 F J M O R S, .k6 F K O R S T, .k6 F L O R S T,
  .k6 F M O Q S T, .k6 F M Q R S T, .k6 G M Q R S T, .k6 I K M O Q T, .k6 I K M O R S, .k6 I K M O R T, .k6 I K M Q R S, .k6 I K M R S T,
  .k6 I K O R S T, .k6 I M Q R S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J M O Q S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L O Q S T,
  .k6 K L O R S T, .k6 K L Q R S T, .j44 A I B D E F, .j44 A I D E B F, .j44 A I D E F G, .j44 A I D F B E, .j44 A I D F E G, .j35 A J B E F I
]
private def sp39 : List (OrigSpec) := [
  .j35 A J B F G I, .j35 A M B B D J, .j35 A M E B D J, .j35 A M F B D J, .j35 A M J B D I, .j35 A M J B D K, .j35 A M J B E F, .j35 A M J D E K,
  .j35 A M J D F K, .j35 A M J E F I, .j35 A O M B D J, .j35 A O M E G K, .j35 A O M F G K, .j35 A Q B B D J, .j35 A Q B D J M, .j35 A Q F B D J,
  .j35 A Q J B D I, .j35 A Q J B D O, .j35 A Q J E F I, .j35 A Q M B D J, .j35 A Q M D J M, .j35 A Q M D J O, .j44 B I D E F G, .j44 B I D F E G,
  .j44 B J D E F I, .j44 B J D E G I, .j44 B L D F E G, .j44 B L D F E J, .j44 B L D F F J, .j44 B L D G E J, .j44 B M D E E J, .j44 B M D F D J
]
private def sp40 : List (OrigSpec) := [
  .j44 B M D F E J, .j44 B M D I E F, .j44 B M D I E K, .j44 B M D I F K, .j35 B M D E F I, .j35 B M D F J K, .j35 B M D F J L, .j35 B M J D I K,
  .j35 B M J E F I, .j44 B O D E F K, .j44 B O D K E G, .j44 B O D K E L, .j35 B O M F G K, .j35 B O M F J L, .j44 B Q D E E J, .j44 B Q D F D J,
  .j44 B Q D F F J, .j44 B Q D F I J, .j44 B Q J M F J, .j35 B Q D E F M, .j35 B Q D E K M, .j35 B Q J D K M, .j35 B Q J D K O, .j35 B Q J E F M,
  .j35 B Q J E G I, .j35 B Q J E G K, .j35 B Q M D I K, .j35 B Q M E I K, .j35 B Q M E I O, .j35 B Q M F I K, .j35 B R M E I K, .j35 B R Q D I K
]
private def sp41 : List (OrigSpec) := [
  .j35 B R Q E I K, .j35 B R Q F J O, .j44 B S D E I J, .j35 D J E F G I, .j35 D J F E G I, .j35 D J G E F I, .j44 D K I J E F, .j35 D K J E F I,
  .j35 D K J E F J, .j35 D K J E G I, .j35 D K J F G I, .j44 D L I K E F, .j44 D L I K E J, .j44 D L I K F J, .j44 D L I K G J, .j44 D L J K E F,
  .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K F J, .j44 D L J K F K, .j44 D L J K G I,
  .j44 D L J K G J, .j44 D L J K G K, .j44 D L J K I K, .j35 D L J E F I, .j35 D L J E F J, .j35 D L J E G I, .j35 D L J F G I, .j44 D M J K I K
]
private def sp42 : List (OrigSpec) := [
  .j35 D M I E F K, .j35 D M I F G K, .j35 D M J E F G, .j35 D M J E F I, .j35 D M J E F K, .j35 D M J E G I, .j35 D M J E G K, .j35 D M J E I K,
  .j35 D M J E J K, .j35 D M J F G I, .j35 D M J F G K, .j35 D M J F I K, .j35 D M J F J K, .j35 D M J G I J, .j35 D M J G I K, .j44 D O I K E L,
  .j44 D O I K F G, .j44 D O I K F I, .j44 D O I K F L, .j44 D O I K G L, .j44 D O I M E K, .j44 D O I M F G, .j44 D O I M F L, .j44 D O I M G K,
  .j44 D O I M G L, .j44 D O J K E F, .j44 D O J K E L, .j44 D O J K F G, .j44 D O J K F L, .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M E F
]
private def sp43 : List (OrigSpec) := [
  .j44 D O J M E K, .j44 D O J M F G, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M G K, .j44 D O J M G L, .j44 D O J M I J, .j44 D O J M I K,
  .j44 D O K M E L, .j44 D O K M F L, .j35 D O J E F I, .j35 D O J E F K, .j35 D O J E G I, .j35 D O J E G K, .j35 D O J E I K, .j35 D O J F G I,
  .j35 D O J F G K, .j35 D O J F G L, .j35 D O J F I K, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F M, .j35 D O M E G I, .j35 D O M E I J,
  .j35 D O M E J K, .j35 D O M F G I, .j35 D O M F G K, .j35 D O M F I K, .j35 D O M F J K, .j35 D O M G I J, .j35 D O M G I K, .j44 D Q I K L O
]
private def sp44 : List (OrigSpec) := [
  .j44 D Q I M E K, .j44 D Q I M F G, .j44 D Q I M F L, .j44 D Q I M G L, .j44 D Q J K F G, .j44 D Q J K F J, .j44 D Q J K F L, .j44 D Q J K G L,
  .j44 D Q J K G O, .j44 D Q J M F G, .j44 D Q J M F L, .j44 D Q J M F O, .j44 D Q J M G K, .j44 D Q J M G L, .j35 D Q I F G M, .j35 D Q I F L M,
  .j35 D Q I G L M, .j35 D Q J E F I, .j35 D Q J E F J, .j35 D Q J E F K, .j35 D Q J E F M, .j35 D Q J E F O, .j35 D Q J E G K, .j35 D Q J E G M,
  .j35 D Q J E I K, .j35 D Q J E I M, .j35 D Q J E I O, .j35 D Q J E J K, .j35 D Q J E J O, .j35 D Q J E K M, .j35 D Q J E K O, .j35 D Q J E M O
]
private def sp45 : List (OrigSpec) := [
  .j35 D Q J F G I, .j35 D Q J F G K, .j35 D Q J F G M, .j35 D Q J F G O, .j35 D Q J F I K, .j35 D Q J F I M, .j35 D Q J F I O, .j35 D Q J F J K,
  .j35 D Q J F J O, .j35 D Q J F K M, .j35 D Q J F K O, .j35 D Q J F L M, .j35 D Q J F L O, .j35 D Q J F M O, .j35 D Q J G I J, .j35 D Q J G I K,
  .j35 D Q J G I O, .j35 D Q J G K M, .j35 D Q J G K O, .j35 D Q J G L M, .j35 D Q J G L O, .j35 D Q J I K M, .j35 D Q J I K O, .j35 D Q J I M O,
  .j35 D Q M E F J, .j35 D Q M E F K, .j35 D Q M E F O, .j35 D Q M E J O, .j35 D Q M E M O, .j35 D Q M F G I, .j35 D Q M F I O, .j35 D Q M F J K
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q M F K O, .j35 D Q M G I J, .j35 D Q M I J M, .j44 D R I K F L, .j44 D R I M F O, .j44 D R I M G L, .j44 D R I O F K, .j44 D R I O G K,
  .j44 D R I Q F G, .j44 D R I Q F K, .j44 D R I Q F L, .j44 D R I Q G K, .j44 D R I Q G L, .j44 D R J K F I, .j44 D R J K F K, .j44 D R J K G I,
  .j44 D R J M E K, .j44 D R J M F G, .j44 D R J M F K, .j44 D R J M F L, .j44 D R J M G L, .j44 D R J O E F, .j44 D R J O E I, .j44 D R J O E K,
  .j44 D R J O F I, .j44 D R J O F K, .j44 D R J O G K, .j44 D R J O I J, .j44 D R J Q E G, .j44 D R J Q E J, .j44 D R J Q F G, .j44 D R J Q F I
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J Q F J, .j44 D R J Q F K, .j44 D R J Q F L, .j44 D R J Q G K, .j44 D R J Q G L, .j44 D R K O E L, .j44 D R M O E M, .j44 D R M O F M,
  .j44 D R M Q F K, .j44 D R M Q J O, .j44 D R O Q F K, .j35 D R J E F I, .j35 D R J E F K, .j35 D R J E G I, .j35 D R J E G K, .j35 D R J E K M,
  .j35 D R J E K O, .j35 D R J E M O, .j35 D R J F G I, .j35 D R J F G O, .j35 D R J F K M, .j35 D R J F K O, .j35 D R J F K Q, .j35 D R J F L M,
  .j35 D R J G K Q, .j35 D R J G L M, .j35 D R J I K M, .j35 D R J I K O, .j35 D R J I K Q, .j35 D R M E F J, .j35 D R M E F K, .j35 D R M F I K
]
private def sp48 : List (OrigSpec) := [
  .j35 D R M F I Q, .j35 D R M F K Q, .j35 D R M I K O, .j35 D R M I K Q, .j35 D R Q E F J, .j35 D R Q E F K, .j35 D R Q E F M, .j35 D R Q E I M,
  .j35 D R Q E J K, .j35 D R Q E J O, .j35 D R Q F I K, .j35 D R Q F J K, .j35 D R Q F K M, .j35 D R Q F K O, .j35 D R Q F M O, .j35 D R Q I K O,
  .j44 D S J K K R, .j35 D S J E J R, .j35 D S J E K M, .j35 D S J E K R, .j35 D S J F G M, .j35 D S J F I Q, .j35 D S J F J R, .j35 D S J F K M,
  .j35 D S J F K O, .j35 D S J F K Q, .j35 D S J F K R, .j35 D S J F L M, .j35 D S J F M O, .j35 D S J F O R, .j35 D S J G I J, .j35 D S J G K Q
]
private def sp49 : List (OrigSpec) := [
  .j35 D S J G K R, .j35 D S J G L M, .j35 D S J G L Q, .j35 D S J I K M, .j35 D S J I K O, .j35 D S J I K Q, .j35 D S J I K R, .j35 D S J I M O,
  .j35 D S J I M Q, .j35 D S J I M R, .j35 D S J I O Q, .j35 D S J I O R, .j35 D S J K O R, .j35 D S M E F J, .j35 D S M F G I, .j35 D S M F I K,
  .j35 D S M F I Q, .j35 D S M F J R, .j35 D S M F K R, .j35 D S M F O R, .j35 D S M G I J, .j35 D S M I K Q, .j35 D S M I K R, .j35 D S Q E F J,
  .j35 D S Q F M O, .j35 D S Q F M R, .j35 D S Q I K O, .j35 D S R F K Q, .j44 D T J K F J, .j44 D T J S F J, .j44 D T J S I J, .j44 E L I K F G
]
private def sp50 : List (OrigSpec) := [
  .j44 E L I K G I, .j44 E L J K F G, .j44 E L J K G I, .j35 E L J F G I, .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j35 E M J F I J,
  .j35 E M J F I K, .j35 E M J G I K, .j35 E M J G I L, .j35 E M J G J L, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F M G K, .j44 E O F M G L,
  .j44 E O G K F L, .j44 E O I K F L, .j44 E O I K G L, .j44 E O I M F K, .j44 E O I M F L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J M F G,
  .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G L, .j44 E O J M K L, .j44 E O K M F L, .j35 E O J F G K, .j35 E O J F G L, .j35 E O M F G I
]
private def sp51 : List (OrigSpec) := [
  .j35 E O M F G L, .j35 E O M G I J, .j44 E Q F I G O, .j44 E Q F K G O, .j44 E Q G K F O, .j44 E Q I K F L, .j44 E Q I K F O, .j44 E Q I K G O,
  .j44 E Q I L F O, .j44 E Q J K F O, .j44 E Q J M F O, .j44 E Q J M K L, .j44 E Q K M F L, .j44 E Q K M F O, .j35 E Q F G I J, .j35 E Q J F G I,
  .j35 E Q J F G O, .j35 E Q J F L O, .j35 E Q J G L O, .j35 E Q J I L O, .j35 E Q J K L O, .j35 E Q M F G O, .j35 E Q M G I J, .j44 E R F K G L,
  .j44 E R F K G O, .j44 E R F M G L, .j44 E R F O G K, .j44 E R G K F O, .j44 E R I K F L, .j44 E R I K F O, .j44 E R I M F L, .j44 E R I O F L
]
private def sp52 : List (OrigSpec) := [
  .j44 E R I Q G L, .j44 E R J M F K, .j44 E R J O F G, .j44 E R J O G L, .j44 E R J O I L, .j44 E R J Q F K, .j44 E R J Q G L, .j44 E R J Q I L,
  .j44 E R K M F O, .j44 E R K M G O, .j44 E R K O F L, .j44 E R K O G L, .j44 E R K Q F O, .j44 E R M O F L, .j44 E R M O G I, .j44 E R M O G L,
  .j35 E R J G L O, .j35 E R Q F L O, .j44 E S J M M Q, .j44 E S K O F R, .j35 E S Q G I J, .j44 E T J M K L, .j44 F L J K G I, .j44 F L J K G K,
  .j35 F M J G I J, .j35 F M J G I K, .j35 F M J G I L, .j35 F M J G J L, .j35 F M J G K L, .j35 F M K G I J, .j44 F O G K G I, .j44 F O I K G L
]
private def sp53 : List (OrigSpec) := [
  .j44 F O I L K L, .j44 F O I M G K, .j44 F O I M G L, .j44 F O J K G L, .j44 F O J K I L, .j44 F O J L G L, .j44 F O J M G I, .j44 F O J M G K,
  .j44 F O J M G L, .j44 F O J M I L, .j44 F O J M K L, .j44 F O K M G L, .j44 F O K M I L, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K,
  .j35 F O M G I L, .j35 F O M G K L, .j44 F Q I K G O, .j44 F Q I K L O, .j44 F Q I M G O, .j44 F Q I M L O, .j44 F Q J K G O, .j44 F Q J K I L,
  .j44 F Q J K L O, .j44 F Q J M G K, .j44 F Q J M G O, .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J M L O, .j44 F Q K M G O
]
private def sp54 : List (OrigSpec) := [
  .j44 F Q K M L O, .j35 F Q I G L O, .j35 F Q J G I O, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G L O, .j35 F Q J I K M, .j35 F Q J I L O,
  .j35 F Q J K L O, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q M G I J, .j35 F Q M I K O, .j35 F Q M I L O, .j44 F R I K G L, .j44 F R I K G O,
  .j44 F R I M G I, .j44 F R I M G K, .j44 F R I M G L, .j44 F R I M G O, .j44 F R I M L O, .j44 F R I O G L, .j44 F R I Q G L, .j44 F R J K G L,
  .j44 F R J K I L, .j44 F R J M G I, .j44 F R J M G K, .j44 F R J M G O, .j44 F R J M I O, .j44 F R J M L O, .j44 F R J O G L, .j44 F R J O I L
]
private def sp55 : List (OrigSpec) := [
  .j44 F R J O K L, .j44 F R J Q G L, .j44 F R J Q G O, .j44 F R J Q I K, .j44 F R J Q I L, .j44 F R J Q I O, .j44 F R J Q L O, .j44 F R K M G L,
  .j44 F R K M G O, .j44 F R K M L O, .j44 F R K O G I, .j44 F R K O G L, .j44 F R K Q G O, .j44 F R K Q I O, .j44 F R K Q L O, .j44 F R M O G K,
  .j44 F R M O G L, .j44 F R M O I K, .j44 F R M O I L, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q G O, .j44 F R M Q I K, .j44 F R M Q I L,
  .j44 F R M Q K O, .j44 F R O Q G K, .j44 F R O Q I K, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J I K M, .j35 F R J I K O, .j35 F R J I L O
]
private def sp56 : List (OrigSpec) := [
  .j35 F R K G I J, .j35 F R K G I L, .j35 F R M G L O, .j35 F R Q G I J, .j35 F R Q G K O, .j35 F R Q I K M, .j35 F R Q I K O, .j35 F R Q I L O,
  .j44 F S J K I O, .j44 F S J K I R, .j44 F S J O I L, .j44 F S J Q I R, .j44 F S J R I K, .j44 F S K Q I O, .j44 F S K Q I R, .j44 F S K Q L O,
  .j44 F S K Q L R, .j44 F S K R I O, .j44 F S K R L O, .j44 F S M O I L, .j44 F S M O I R, .j44 F S M R I K, .j44 F S Q R I L, .j35 F S J G I J,
  .j35 F S J G L M, .j35 F S J G L O, .j35 F S J G L R, .j35 F S J G Q R, .j35 F S J I K M, .j35 F S J I L O, .j35 F S J I L R, .j35 F S J J M O
]
private def sp57 : List (OrigSpec) := [
  .j35 F S J K L R, .j35 F S J L O R, .j35 F S M G I J, .j35 F S Q G I J, .j44 F T I Q O R, .j44 F T J K O R, .j44 F T J S L O, .j44 F T R S L O,
  .j35 F T J G L O, .j44 G O I M K L, .j44 G O J M K L, .j44 G Q I K L O, .j44 G Q I M L O, .j44 G Q J M L O, .j44 G Q K M L O, .j35 G Q I K L O,
  .j35 G Q J K L O, .j44 G R I M L O, .j44 G R I Q K L, .j44 G R I Q K O, .j44 G R I Q L O, .j44 G R I Q M O, .j44 G R J M L O, .j44 G R J Q L O,
  .j44 G R K M J O, .j44 G R K M L O, .j44 G R K Q L O, .j44 G R L O I J, .j44 G R M Q L O, .j44 G S I K K R, .j44 G S I M O R, .j44 G S J M Q R
]
private def sp58 : List (OrigSpec) := [
  .j44 G S J Q L O, .j44 G S J Q L R, .j44 G S K M L R, .j44 G S K M O R, .j44 G S K M Q R, .j44 G S K Q L O, .j44 G S K Q L R, .j44 G S K R L O,
  .j44 G S L O I J, .j44 G S L O K L, .j44 G S M Q L R, .j44 G S M Q O R, .j44 G T I L L O, .j44 G T I M L O, .j44 G T J M R S, .j44 G T K M L O,
  .j44 G T K Q L O, .j44 G T L O I J, .j44 G T L O Q R, .j44 G T L R I J, .j44 G T M Q L O, .j44 G T M Q O R, .j44 G T M Q O S, .j44 G T M Q R S,
  .j44 G T M S L O, .j44 G T M S Q R, .j44 I Q J K L O, .j44 I Q J M K M, .j44 I Q J M K O, .j44 I Q J M L O, .j35 I Q J K M O, .j44 I R J M K O
]
private def sp59 : List (OrigSpec) := [
  .j44 I R J M K Q, .j44 I R J M L O, .j44 I R J O K M, .j44 I R J Q K M, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O,
  .j35 I R J K M O, .j35 I R J K M Q, .j35 I R Q K M O, .j44 I S J M K M, .j44 I S J M K R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J Q K M,
  .j44 I S J Q K O, .j44 I S J Q K R, .j44 I S J Q L O, .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R K M,
  .j44 I S J R K Q, .j44 I S J R L O, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S Q R L O, .j35 I S J K M Q
]
private def sp60 : List (OrigSpec) := [
  .j35 I S J K M R, .j35 I S J K O Q, .j35 I S J K O R, .j35 I S J K Q R, .j35 I S J L O R, .j35 I S J L Q R, .j35 I S J M O Q, .j35 I S J M O R,
  .j35 I S J M Q R, .j44 I T J K K M, .j44 I T J K O R, .j44 I T J M K M, .j44 I T J M L O, .j44 I T J M O Q, .j44 I T J M O R, .j44 I T J M O S,
  .j44 I T J M R S, .j44 I T J Q K M, .j44 I T J Q L O, .j44 I T J Q M O, .j44 I T J Q O R, .j44 I T J Q O S, .j44 I T J Q R S, .j44 I T J R M Q,
  .j44 I T J S K M, .j44 I T J S K O, .j44 I T J S K Q, .j44 I T J S L O, .j44 I T J S M Q, .j44 I T J S M R, .j44 I T J S Q R, .j44 I T J S Q S
]
private def sp61 : List (OrigSpec) := [
  .j44 I T O Q R S, .j44 I T Q R O S, .j44 I T Q S L O, .j44 I T Q S O R, .j35 I T J K M Q, .j35 I T J K M R, .j35 I T J K M S, .j35 I T J K O Q,
  .j35 I T J K O R, .j35 I T J K O S, .j35 I T J K Q R, .j35 I T J K Q S, .j35 I T J K R S, .j35 I T J L O Q, .j35 I T J L O R, .j35 I T J L O S,
  .j35 I T J L Q S, .j35 I T J L R S, .j35 I T J M O Q, .j35 I T J M O R, .j35 I T J M O S, .j35 I T J M Q R, .j35 I T J M Q S, .j35 I T J M R S,
  .j35 I T J O Q S, .j35 I T J O R S, .j35 I T J Q R S, .j44 J R M Q K M, .j44 J R M Q K O, .j35 J R M K M Q, .j35 J R Q K M O, .j44 J S M Q K R
]
private def sp62 : List (OrigSpec) := [
  .j44 J S M Q O R, .j44 J S M R L O, .j44 J S O Q Q R, .j44 J S Q R K O, .j44 J S Q R K Q, .j44 J S Q R M O, .j44 J S Q R M Q, .j35 J S M K O Q,
  .j35 J S M K O R, .j35 J S M K Q R, .j35 J S Q K O R, .j35 J S Q M O R, .j44 J T M Q L O, .j44 J T M Q O R, .j44 J T M Q O S, .j44 J T M Q R S,
  .j44 J T M R O S, .j44 J T M S L O, .j44 J T M S O R, .j44 J T M S Q R, .j44 J T Q R K O, .j44 J T Q R O S, .j44 J T Q S K O, .j44 J T Q S L O,
  .j44 J T Q S M O, .j44 J T Q S M R, .j44 J T Q S O R, .j44 J T R S K O, .j44 J T R S Q R, .j35 J T M K M Q, .j35 J T M K O Q, .j35 J T M K O R
]
private def sp63 : List (OrigSpec) := [
  .j35 J T M K O S, .j35 J T M K Q R, .j35 J T M K Q S, .j35 J T M K R S, .j35 J T M L O Q, .j35 J T M M O Q, .j35 J T M O Q S, .j35 J T M O R S,
  .j35 J T M Q R S, .j35 J T Q K O S, .j35 J T Q K R S, .j35 J T Q M O R, .j35 J T Q M O S, .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T R M Q S,
  .j35 J T S K O Q, .j35 J T S K Q R, .j35 J T S M O Q, .j35 J T S M O R, .j35 J T S M O S, .j35 J T S M Q R, .j44 K R M Q L O, .j44 K R O Q L M,
  .j44 K R O Q L O, .j44 K S M O L R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S Q R L O
]
private def sp64 : List (OrigSpec) := [
  .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O L R, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q O R, .j44 K T M Q O S,
  .j44 K T M Q R S, .j44 K T M R L O, .j44 K T M S L O, .j44 K T M S L R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q R S, .j44 K T O R L S,
  .j44 K T O R R S, .j44 K T O S L R, .j44 K T Q R L O, .j44 K T Q R L S, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R,
  .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O R, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S
]
private def sp65 : List (OrigSpec) := [
  .j35 K T Q L O R, .j35 K T Q L R S, .j35 K T R L Q R, .j44 L S M Q O R, .j44 L T M Q O R, .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M S Q R,
  .j44 L T O Q R S, .j44 L T O R R S, .j44 M T Q R O S, .j44 M T Q S O R, .j35 M T Q O R S, .j35 M T S O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P E G L,P J M T,P D E M,P G L O,N J M O],[k A A B,k A A I,k A A L,k I I G,k D I K,k G E O,k A G M,k D A K,k E O M]), ([P E J M,N D M O,P J M T,P O Q S,P D E M,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A G M,k E D E,k D D F,k D I K,k F O R,k E S O,k E O M,k J J K,k D A O,k E E Q,k G K F]),
  ([P O Q S,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k B G M,k F S D,k E L K,k A E F,k E B M,k E G F,k F M G,k F O K,k F R E,k F R T,k G F A,k D F B,k I O L,k A T Q,k E J E,k D G E,k J T B,k A J B,k K E O,k K E Q,k D O F,k D E Q,k I I E,k D E J,k F G D,k I M F,k I O B,k D Q K,k E E Q,k F I G,k J Q E]), ([P E G I,P I R T,P R S T,P O Q T,N J M O,P G L O,P J M T,N E J M,P D E G,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k I I F,k F I I,k B G O,k E D E,k G E F,k B D T,k B E B,k B G M,k E R T,k F I G,k G D T,k B D F,k J O K,k J Q F,k G F A,k E B M,k B E O,k A T Q,k I I E,k D G E,k D B Q,k A J B,k F F L,k D O F,k D M D,k D M J,k F G D,k I O D,k I O E,k E F M,k D F J,k J O D,k G I I,k E D K,k F R R]),
  ([N E G I,P J M T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G O,k D I K,k A A K,k B G M,k A E F,k D Q K,k F J I,k I M F,k D A O,k A J G,k E O M,k A J F]), ([P J M T,N D J O,P O R S,P R S T,P O Q T,P G L O,N E J M,P O R T,P D E G],[k A A A,k A A B,k A A G,k A A J,k K E T,k E D E,k A A F,k G J J,k F I G,k E L K,k E E Q,k J Q F,k J O R,k B K J,k B K K,k K E S,k A L R,k F S A,k G G A,k E E J]),
  ([P F J M,N E J M],[k A A B,k A A L,k A A M,k A O L,k D I K,k A O M,k A E F,k D O F,k A J B,k A J D]), ([N E J M,P D E G,P O Q T,P O R S,P R S T,P G L O,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k K F B,k B G O,k E D E,k D D F,k A A K,k B G M,k I M E,k I M F,k D Q K,k F I D,k E J E,k E S Q,k G J J,k K F A,k E E Q,k J L K]),
  ([N F J M,N J M O,P O Q T,P O R S,P R S T,P D J M,P D E G,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E A L,k B G O,k D T T,k E D E,k E I A,k I O B,k A A F,k D D F,k D I K,k G E O,k A A K,k F F J,k K E K,k A R M,k I M E,k F S E,k E E Q,k E I Q,k E S O,k D R D,k I Q K,k J L K,k I M I,k J J L,k B E B,k I O E,k E O M,k B F B,k D O A,k J I K,k A A R,k D A J,k D A M,k D S M,k D B J,k F F L,k F F T,k G I G,k D M D,k F R R,k G B J,k E A B,k E F M,k J I J]), ([P J M T,P D J M,P F J M],[k A A B,k A A I,k A A L,k A A M,k D I K,k E O M,k D A J,k D A R,k F G D,k A J B,k D O F]),
  ([P E G I,N J M T,P O Q T,N D M O,P D E G],[k A A A,k A A B,k A A J,k G K B,k E D E,k E E Q,k F I B,k J L K]), ([N E G L,P O Q T,P O R S,P R S T,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k E I A,k E I D,k A A F,k D E Q,k D D F,k D I K,k A A K,k B G M,k F S E,k E L K,k A D Q,k A D R,k A E F,k D R D,k B S L,k A B K,k A B L,k K F D,k B S K,k A D A,k A G O,k F A O,k G A O,k F A Q,k A B T,k A G M,k F L I,k A B M,k K F E,k I O L,k E T D,k K F F,k E J E,k J T D,k K F G,k F B I,k D Q K,k F J I,k F Q F,k D F J,k K D K,k I S L,k D R I]),
  ([N J M T,P O Q T,P E G L,N O Q S,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T D,k B G O,k D T T,k E D E,k E I A,k E I D,k A A F,k A L J,k D D F,k D I K,k G E O,k B G M,k F S E,k E L K,k A D R,k A E F,k D A K,k D E O,k D K S,k J T A,k A B K,k G E R,k A B L,k J S T,k A Q O,k E G F,k D F A,k I I G,k A G K,k A D A,k I F R,k I I B,k F A T,k J S L,k I I Q,k E J O,k K A L,k E J E,k E E F,k E O O,k F A R,k F B I,k I K S,k I S M,k D T Q,k D F Q,k I F Q,k G J R,k D E F,k D M O,k F F M,k G J G,k J L K,k E A J]), ([P E J M,N D J M],[k A A B,k A A I,k A A L,k A G M,k D I K,k G A L,k A D Q]),
  ([N J M O,N D J M,P O Q T,N L O R,P E G L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k B G O,k D T T,k E G T,k E I A,k G E O,k A A K,k I I G,k B G M,k I I I,k D E O,k B I F,k D T J,k E G F,k D F A,k I G G,k K D F,k A G K,k E E A,k I F Q,k F Q S,k J O K,k D E F,k D F Q,k F F S,k F K M,k D M O]), ([P D E F,N M O R,P O Q T,N D J M,N O Q S,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D K T,k K F K,k B G O,k D T T,k E I D,k A A F,k A A K,k K F B,k B G M,k E B L,k E K A,k E L K,k B A D,k I M G,k F B S,k F R I,k A T Q,k D L M,k E B A,k D G E,k G F T,k A J O,k F T E,k D D I,k D O L,k F L I,k F L A,k K A L,k E E F,k I T R,k D D A,k G G I,k D M O,k E T O,k F T F,k J O R,k E A G])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P O Q T,P O R S,P R S T,P O R T,P Q S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F I,k E D E,k E I A,k A A F,k D I K,k A A K,k G E O,k F S E,k E L K,k D A K,k B S L,k F R I,k B S Q,k D K K,k K E R,k K F J,k E O M,k K F K,k K F L,k B K O,k F S A,k F R R,k K F M,k D E F,k F M Q,k I F T,k J O R,k E E J]), ([P E G L,P D E M,P O R S,P R S T,P A B D,P G L R,N E J O,N M O R],[k A A B,k A A G,k A A J,k A A L,k I K S,k I L M,k A A F,k D I K,k J T L,k E L K,k E O T,k G M M]),
  ([P G K R,P I M O,P B E K,P E K M,P A B D,P I O Q,P O R S,P R S T,P D G K,N I O R,N D J O],[k A A B,k A A G,k A A J,k A A L,k G R D,k G S G,k A A F,k D I K,k E O E,k J T L,k E L K,k G A R,k E O T,k G Q D]), ([P J M O,N D J M,N O Q T,P R S T,P O R S,P E G I,P A B D,P O S T,P E F G,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k F S A,k B G O,k D T T,k E D E,k E I D,k I F T,k A A F,k D E T,k D I K,k A A K,k B S I,k B G M,k A R M,k F M K,k F M L,k F M Q,k E E J,k B L T,k E G B,k E L K,k G E R,k B D K,k E E M,k E J E,k J Q F,k B I I,k J O T,k F O D,k I G B,k J I L,k A Q O,k D K D,k B K B,k E O O,k F R O,k B F B,k D F J,k D L M,k D S E,k E F E,k K A F,k D F A,k E M I,k G G G,k D T Q,k A G S,k D I D,k D T B,k A K R,k A K Q,k A G T,k A G Q,k K F Q,k D E Q,k G G B,k D J D,k E R E,k D B G,k K F R,k D R A,k K A T,k K B L,k J L S,k G O R,k E O T]),
  ([N D J M,N E J M,P E F G,P O R S,P Q S T,P R S T,P E F L,N O Q T,P E G I,P A B D,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F S,k B G O,k E D E,k E I A,k I F T,k A A K,k D K T,k I I D,k I I E,k B G M,k F M Q,k F S E,k B D B,k B D K,k K E J,k D F L,k E B M,k J E G,k D K D,k J M T,k G E S,k E M I,k D T J,k D I D,k J E J,k J E L,k G I T,k J Q B,k G G G,k K A J,k D T B]), ([N E J M,P E F L,P A B D,P E F G,P O R S,P Q S T,P R S T,N O Q T,P E G I,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A M M,k K F T,k D T T,k E I A,k D E T,k D I K,k I G D,k F S E,k G E R,k E O I,k E O J,k I F S,k I I E,k E E A,k E B M,k J I K]),
  ([N D E F,N O Q T,P R S T,P O R S,P Q R S,P O S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B G O,k D T T,k E D E,k A A F,k D A J,k D E F,k D E G,k D E J,k D D F,k D I K,k A A K,k B G M,k A R M,k E I Q,k E L K,k F M J,k F M K,k A M Q,k A A T,k A D Q,k A D R,k F M R,k F O B,k E J E,k K G A,k A B D,k D K D,k B F B,k E O O,k F E K,k K F K,k A D A,k E M I,k E I T,k A E M,k E O J,k E O M,k D I D,k F B A,k F D I,k K E J,k J L I,k J L M,k J L O,k J T D,k I I M,k E Q I,k K D L,k G S G,k B E R,k G Q I,k E D K,k B F A,k I K R,k J I J,k D E A,k E F M,k K B L,k F T J,k D T G]), ([N K O Q,N F K R,P D E F,N D M O,N O Q T,P R S T],[k E B G,k K B L,k G J T,k D O S]),
  ([N I J M,N F I R,N K O R,P D E F,N J M Q,P K O Q,N J M T,P R S T],[k A A L,k J I J,k J L O,k A A K,k E A B,k D O E,k F F T]), ([N K R S,N K O R,P D E F,N J M Q,P K O Q,N J M T,P R S T,N J O R,N D J O,N F J O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k G S A,k B A J,k D O I,k D T T,k E I D,k E I E,k G E M,k A O Q,k G E E,k I S O,k B Q B,k A R D,k I M B,k A O R,k D G E,k D F F,k E E F,k D F A,k G S F,k A G Q,k I S M,k G S D,k B B J,k D O S,k I K T,k D F Q,k A R J,k B B I,k D E S,k G S E,k A R I,k D D K,k G S B,k K G E,k A Q M,k E T L,k A O B,k D O E,k A Q L,k B J M]),
  ([P I J M,N D M Q,P R S T,N O Q T,N J O R,N D J O,N F J O,P E F K,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D L F,k D O I,k G J I,k G E B,k D T T,k E D E,k E I D,k G E E,k E B F,k G Q R,k G S I,k F F M,k F O R,k I M K,k I M B,k B I B,k F G O,k D O A,k K D K,k K D L,k E E F,k K G F,k I S M,k J S S,k D F Q,k G Q L,k G R K,k J M O,k D O E]), ([N K O R,N J O R,N O Q T,P R S T,P D E F,N J M Q,N J M T,P I L O,P A B D,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E I M,k A A F,k B Q M,k D I K,k E L K,k D K Q,k A E F,k E Q E,k B K S,k G F A,k G K J,k A T Q,k D O F,k I M B,k D G E,k G J S,k E A R,k E O O,k G S F,k K G D,k K G F,k J S S,k K B E,k E Q I,k G Q O,k D O L,k K G G,k J I K,k K G E,k K E E,k G R K,k E E F,k D F Q,k I S E]),
  ([P A B D,P D J M,P R S T,N O Q T,P D E F,P O R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k E I A,k A L K,k D I K,k F S E,k A E F,k A E M,k E O J,k E O M,k G F A,k J T D,k A T Q,k D G E,k A J B,k I M B,k E E A,k K G I,k K D L,k B L D,k B L E]), ([P D J M,P O R S,P R S T,N O Q T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K G J,k B G O,k E D E,k E I A,k A A F,k A L J,k D D F,k G E M,k A A K,k D A O,k D A S,k B G M,k F F L,k F S E,k E L K,k A B Q,k F J A,k F J I,k G F L,k D Q A,k E S G,k B D F,k G I J,k E I T,k D M D,k F R R,k E T E,k K E J,k E D K,k G K G,k E S K,k E F M,k J I J]),
  ([N J M Q,P I K O,N I J M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k J I J,k K F K,k E I B,k A A F,k D S I,k I J I,k E L K,k D F A,k B M E,k G I O]), ([N K O Q,P J O Q,P R S T,P D E F,P O R S,N M Q R,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D S J,k K B L,k K G K,k B G O,k E D E,k E G T,k E I D,k A A F,k E L G,k D I K,k A A K,k K F K,k B G M,k F F L,k K B K,k E I Q,k E L K,k A E F,k B I F,k K F B,k A Q T,k B Q E,k G F A,k I M F,k I M G,k A Q O,k D L Q,k E B D,k E F I,k A T Q,k E D R,k B D F,k D F A,k G F T,k D G E,k D M D,k G I O,k D D I,k D I T,k D O S,k A J O,k G G G,k F S A,k G T G,k D A O,k D F J,k E O O,k G S F,k F D F,k J T L,k A D E,k E O T,k G O K,k G S Q,k D Q G,k I T O,k I T Q,k F D G,k J G S,k D M O,k F T Q,k J Q F,k F T F,k G R B,k E A G,k A E J,k G Q D,k G A Q])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P J Q T,N M O R,N D J M,N K O R,P D E F,P K O Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k E D E,k A A F,k D I K,k A A K,k K F B,k F Q B,k E B L,k E L K,k E O T,k B A D,k J I L,k A T Q,k E B A,k D G E,k G F T,k G O G,k D O L]), ([P E F K,N I O R,P D E F,N M O R,P I K O,N D J M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k G F T,k F G Q,k D T T,k A A F,k A A K,k E B A,k A T D,k E L K,k D O A,k J I L,k F F O]),
  ([P J M O,P A B D,N D J M,P R S T,P K O Q,P O R S,P O S T,N K O R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k F S A,k B Q L,k E I M,k B G O,k D K G,k D T T,k E D E,k E I D,k A A F,k D I K,k A A K,k K F B,k K G O,k D K Q,k B G M,k E B L,k E K A,k E L K,k A E E,k I M F,k J T J,k J T L,k B L G,k B A D,k I M G,k F E T,k E D K,k E D O,k E O O,k F O S,k A T Q,k G S I,k J I R,k D G E,k B I B,k G S F,k K G Q,k D D I,k D O K,k D O L,k D O S,k F K T,k E S E,k J T G,k K A F,k K A T,k E E F,k B M G,k I S E,k B M R,k D D A,k K B E,k F K O,k B I M,k D M O,k E T M,k E T R,k J L S,k E A G]), ([N J M O,N M Q R,P D E F,N D J M,P O R S,P R S T,N K O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k D K T,k K F K,k B G O,k D K G,k E I A,k G E M,k A A K,k K E J,k K F B,k B G M,k F S E,k I M F,k I O G,k D Q A,k E D K,k D G E,k G I S,k G J D,k G I R,k D A S,k D I I,k D O L,k E M R,k G F T,k J M T,k E B D]),
  ([N K O R,P O R S,P R S T,P O S T,P D E F,N O Q T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K G K,k B G O,k E D E,k E G T,k A A F,k A A K,k K F K,k B G M,k F F L,k E L K,k B I F,k K F B,k I M E,k I M F,k I M G,k D Q K,k E D K,k B D F,k K G L,k D M D,k B M B,k F S B,k K G M,k K G S,k F S A,k K G R,k D A K,k D A O,k F I E,k G G G,k J I L,k E F E]), ([P O R S,P O R T,P R S T,P Q S T,P O S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F O,k B G O,k D T T,k E G T,k E I A,k A A K,k K G B,k B G M,k F S E,k B I F,k K G K,k K G T,k K F K,k B Q S,k F R B,k F R O,k F R R,k K D L,k K F B,k B Q Q,k D G G,k B I K,k G I F,k B J A,k I M G,k A J B,k F L F,k B K Q,k D Q I,k B I T,k E E A,k D K T,k I M T,k K E J,k D F Q,k F K M,k A T G,k D M O,k F F S,k F G A,k J M T,k J Q F,k K A J,k A T O,k J Q B,k D G Q,k E A I,k G L I,k F S B]),
  ([P D F G,N M Q T,P O R T,N E F G,P F G M,N D J Q,N D F O],[k G M R,k A I Q,k J I A,k D M J]), ([N F K M,N D J Q,P F L M,P O R T,N O R S,N F J M,N J M O,N E F G,P F G M,P F O R,P A B D,P I M T,N I J T,P R S T,N M Q R],[k A A A,k A A B,k A A I,k A A L,k A A M,k D O G,k E A L,k E A O,k A S E,k E B D,k B G O,k D E F,k A A K,k J O S,k B S M,k I O D,k B G M,k G L R,k A S S,k G Q A,k J M T,k J O A,k E F O,k I R B,k D M T,k E A I,k D I I,k E B E,k J O E,k G L Q,k E O A,k J Q D,k J D T,k G Q T,k E O G,k K I B,k D F J,k I M M,k E G G,k I R T,k K D T,k D G K,k G L M]),
  ([N K M Q,N M Q R,P F G K,N D J M,N O R S,N J M O],[k A A A,k A A B,k A A M,k E F I,k K F K,k E I A,k G G G,k K F B,k K A B,k D F J,k E G G,k I O E]), ([N D F G,N M Q R,P O R T,N O R S,N F J M,N J M O,P F G M,P F O R,P R S T,P D E F,P K M Q,P J K T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G O,k D K G,k E D E,k E I A,k A A F,k D I K,k G E M,k A A K,k D A O,k D F J,k B G M,k F F L,k I O G,k D O T,k I O E,k D G E,k E G G,k K D G,k K D O,k B J A,k B L R,k B I T,k E O T,k G O F,k G Q A,k K I D,k D I I,k E M R]),
  ([N M Q R,N J M O,N D J M,P F G M,N O R S,P O R T,P I O R,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A L,k A A M,k D I L,k D L A,k K F K,k G F R,k G I M,k J L G,k E D E,k E I A,k G E M,k A A K,k B S M,k K F B,k D Q J,k A S D,k J E G,k D M D,k K I E,k K I F,k F J D,k F J G,k F K A,k G E S,k G I Q,k J L T,k J M T,k J O A,k D M F,k D M J,k J F F,k J I A,k D Q A,k G M R,k G I S,k E O T,k D A S]), ([N J M O,P D E F,P Q R S,P R S T,N D J M,P F G M,N O R S,P O R T,P I O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k G F R,k K I G,k B G O,k D T T,k E D E,k E I B,k B K I,k G E M,k A A K,k K F B,k B S T,k F S B,k B G M,k F S F,k I M E,k B S R,k I Q K,k D Q E,k K G L,k D F S,k G L G,k G G I,k D G K,k D M O,k I Q L,k F F S,k G F S,k E G F,k J Q D,k J Q G,k I M M,k I R O,k D F J,k B E S,k G L F,k D M L]),
  ([N D J Q,P D F G,N E F G,N I K O,P O R T,P K M Q,P F G M],[k A A A,k A A B,k A A G,k A A L,k G M R,k E D E,k A A K,k F J G,k G Q A,k J M T,k G G O,k J I A,k D M J]), ([P D F G,N B J M,P J Q T,N E F G,P O R T,P F G M,N O R S,N M Q R,P K O R,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k B G O,k E D E,k A I I,k A L J,k D I K,k G E G,k G E S,k A A K,k B G M,k F J G,k G F L,k D D G,k D M F,k G G I,k J O E,k B D F,k D M O,k B D O,k D M D,k B E B,k G G G,k J O L,k E F I,k D S O,k K I J,k E O T,k D A M,k F S G,k G G M,k F D K]),
  ([P K M Q,N D J Q,P O R T,N K Q R,N O R S,P D E F,P F G L,N F J Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k D A B,k B G O,k D K G,k A A F,k G E M,k G E S,k A A K,k B G M,k E L L,k D O T,k D A O,k D F I,k B I O,k G Q A,k I R B,k B S O,k I Q S,k B I M,k D I I,k D F O,k B S M,k E M R,k G O A,k J M T,k J O A,k J O S,k E F K,k I M R,k J Q D,k E G G,k I R T,k K D T,k D G K,k G O I]), ([P D E F,P K O R,N D J M,N O R S,P O S T,P O R T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B G O,k D T T,k E D E,k E I A,k A A F,k D I K,k A A K,k D E T,k K F B,k B G M,k A R M,k F F L,k E I Q,k E L L,k G E R,k I M E,k I M F,k B A E,k I M I,k F R K,k A Q O,k B G Q,k D Q K,k A T Q,k B F B,k D F A,k A Q R,k B A A,k D G E,k D M D,k F I R,k D O F,k F L D,k F Q O,k A Q S,k B D L,k B F L,k D S D,k E E R,k D M I,k K I I,k B K O,k B M A,k F D A,k F F G,k J T I,k B L F,k F S B,k F G I,k F R S,k K I K,k D A O,k D F J,k E O T,k K I L,k D S F,k E B D,k E F I,k K A B,k F T D,k F T E,k G F T,k E G G,k I G J,k D B R,k F I G,k G G B,k J O E,k D D L,k I M M,k F S L,k G G I])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P J M O,P M Q T,P E F L,N I M O,P D F G,N D J M,N O R S,N K M Q,N G I M,P Q R S,P R S T,P O R T,P J O Q],[k A A A,k A A B,k A A G,k A A I,k B M A,k E I A,k F S B,k J E F,k E E M,k E F I,k K A B,k G G G,k E B O,k D J K,k I G T,k G A B,k F I M]), ([N K M Q,P G L Q,N D J M,N B D G,P Q R S,P R S T,N G I Q,N I Q R,N O R S,P E F L,N I M O,P D F G,N G I M,P O R T,P K O R],[k A A A,k A A B,k A A J,k K F K,k B E I,k K B B,k E D E,k E I A,k B D E,k E F D,k K I O,k I I E,k E B O,k J E T,k K A B,k D I E,k F S B,k G L K]),
  ([P K O R,N D J M,N O R S,P R S T,P O R T,P Q R S,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k K I M,k B G O,k E D E,k E I B,k A A F,k D I K,k A A K,k D E T,k K F B,k D A J,k D E F,k D E G,k D E I,k D E J,k B G M,k F S F,k E L L,k G E R,k I M E,k I M F,k F M L,k F M Q,k I F T,k I G E,k F O G,k B S O,k F R K,k A Q O,k B G Q,k D K D,k J O S,k J Q G,k A T B,k B S M,k D F A,k A Q R,k E M I,k E A K,k J O A,k I F Q,k J L T,k D F J,k D T I,k D T M,k E O T,k G M O,k K I Q,k G M K,k J M T,k D S G,k I I J,k J Q D,k E B O,k J E Q,k K D T,k D I E,k G O S]), ([P D F G,P J Q T,P F K O,N A D E,N M Q R,P M O R,P O R T,P G K M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k G G G,k B G O,k E D E,k A I I,k G G F,k A L J,k D I K,k B G M,k F J G,k G E T,k E E M,k G F L,k J O S,k A S R,k B D F,k D D R,k D M D,k F S J,k E T K,k F F L,k D D I,k D A J,k I G S,k E O T,k G M F]),
  ([P F I K,P G K O,N F M O,P E G I,N B J Q,P B E F,P I K O,N D J O,P I K R,N M Q R],[k A A A,k A A B,k A A G,k A A M,k G J R,k J A B,k E I A,k A R O,k G A D,k G D D,k I O Q,k I G L,k D J D]), ([N D J M,P O R T,P Q R S,P R S T,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k K I R,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D E T,k K F B,k B Q T,k D K B,k D L S,k D S K,k E B I,k E F O,k E J Q,k B G M,k E I Q,k E L K,k E L L,k G E R,k I M E,k I M F,k B Q R,k B A E,k F R K,k A Q O,k K G L,k D E D,k D Q K,k E D R,k A T Q,k A F L,k A M I,k A R F,k B B B,k B F M,k D F A,k B M B,k F S B,k D G E,k G I O,k F B Q,k A J O,k F D A,k F F G,k J T I,k E J F,k F L K,k F T D,k A F I,k E S R,k K I S,k D B M,k A I M,k D A O,k I G A,k E O T,k D B O,k G F T,k D D I,k D I T,k D O S,k G S Q,k E R L,k K I T,k D M O,k E T O,k F T F,k J O S,k I M Q]),
  ([N M Q R,N J M T,N O R S,P R S T,P O R T,P J O R,P F G L,N D M Q,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T S,k D I R,k D M B,k G T F,k B Q K,k E I A,k A A F,k D I K,k G E S,k A D T,k K J A,k B Q J,k K A B,k E L K,k A E F,k D A O,k D K Q,k E G G,k G Q J,k G F A,k E O J,k G Q M,k I I O,k A T Q,k I M S,k D E F,k D G E,k B L I,k J Q J,k G T E,k J S S,k E B I,k D O S,k G J I]), ([N K O R,N F K R,N O R S,P D E F,N D J O],[k B Q T,k E B I,k B Q R,k G J I,k D O S]),
  ([N D F G,P O R T,N O R S,P Q R S,P R S T,P D J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D E,k E I A,k A A F,k A L K,k D I K,k A E B,k D A O,k D F J,k E L L,k A D R,k A E F,k A E M,k G A M,k E O J,k E O M,k G E R,k G F A,k F L K,k J T E,k A Q O,k A T Q,k I O L,k D F A,k D G E,k E J E,k E J F,k A G K,k A J B,k E O O,k J R K,k I F Q,k D O F,k E Q I,k J S K,k D E F,k K J B,k G Q E,k F D J,k I S Q,k F T S,k D I F,k G S Q,k K J D,k J S M,k G I F,k G I K,k D Q J,k E G G,k J E A,k K D G,k B L D]), ([N B M Q,N A B D,P A E F,P I K Q,P D I K,P B F I],[k A A B,k A A L,k G D G,k G D K,k G F G,k F S G,k D M O]),
  ([P O R T,P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K I A,k B G O,k D T T,k E D E,k E G T,k A A F,k D D F,k D I K,k A A K,k K J A,k B G M,k A R M,k E L L,k B I F,k A B Q,k A E M,k K J E,k B S O,k E T F,k A E L,k A I I,k E S B,k F J A,k F J B,k F J I,k F J K,k G E S,k B S M,k B S Q,k G K F,k G E T,k E J F,k B D F,k E S M,k E S O,k E E R,k E S R,k J L L,k E O M,k F J S,k K F F,k A A Q,k D A J,k D A M,k D A S,k J F M,k D B K,k F F L,k G E M,k D D G,k D M D,k D M F,k D M L,k G J O,k J F B,k G K T,k E F O,k D Q A,k D S O,k F R S,k J I M,k G I J,k E D O,k G G M,k F F F,k K J F,k D B M,k F F K,k E A Q,k E R J,k K B B,k F D K,k F E R,k F S G,k D M O]), ([P K M Q,N A B D,P K O R,N I J Q,P F L O,P A E F,P Q R S,P R S T,P D F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B G O,k D T T,k A A F,k A L J,k A A K,k D A S,k B G M,k E L K,k A L I,k F K K,k J I L,k D B A,k D M O,k G J F,k F S G,k F S M,k G D A,k F D K,k E R L,k G G R,k J I T]),
  ([N M Q R,N K M Q,P Q R S,P K O R,P O S T,P D F G,P F G K],[k A A A,k A A B,k A A G,k A A L,k E F I,k E D E,k D D F,k G E G,k G G G,k F J A,k F J D,k E J B,k A M A,k E S K,k E S S,k K B D,k J I T,k E D L]), ([N A B D,P F L O,P A E F,P Q R S,P R S T,P K O R,P O S T,P D F G,P F G K,P F L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E D E,k A I I,k B Q O,k G E G,k A A R,k D A S,k F J A,k F J D,k G E T,k G L B,k K J I,k D B K,k F R S,k K J J,k E D O,k F F K,k F S B,k K J F,k J I J,k G G R]),
  ([P M Q R,N E F G,P D F G,P R S T,P Q R S,P A B D,P O S T,P K O Q],[k A A A,k A A B,k A A G,k A A L,k F M I,k F S B,k B G O,k E D E,k A L J,k D I K,k G E G,k G Q K,k B G M,k F J A,k F J G,k G F L,k J I J,k J Q G,k B D F,k E D L,k E D M,k B E T,k D M D,k B R D,k B E S,k F K E,k D M L,k B D S,k G L F,k E O M,k J L M,k J S O,k B E Q,k G I I,k D M K]), ([P G O S,P A B D,P D F G,P F G M,P O S T,N M Q T,N G I S],[k A A A,k A A B,k A A G,k A A L,k J I B,k B E Q,k E D E,k D I K,k G M R,k F J D,k E O T,k J M A])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P D E F,P K O R,P D F G,P Q R S,P O S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A F O,k B G O,k E D E,k E I B,k A A F,k B Q O,k A L J,k D I K,k G E G,k G E M,k G E S,k A A K,k B G M,k F F L,k F J A,k F J D,k F J G,k F S F,k E L K,k G F L,k D Q K,k D D G,k D M F,k D Q E,k J I L,k B D F,k D M D,k F K B,k B D L,k B F L,k B E B,k D M I,k J O M,k D Q B,k K J K,k K J L,k E J B,k K J J,k E O J,k B I O,k F K A,k J M T,k G G A,k B I M,k E F F,k E F G,k J O T,k B S Q,k F K J,k B E K,k K J M,k D M K,k G I A,k G I Q,k E O A,k J T J,k D I I,k E O T,k G Q A]), ([N D J Q,P K M Q,N B D G,N I Q R,N O R S,P E F L,P D F G,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E D E,k G M O,k A A F,k G E S,k A A K,k F J D,k F J G,k G D S,k E L K,k D T I,k J M T,k G E R,k J I L,k A Q O,k D F A,k G M K,k I I J,k E B O,k J E T,k D I E,k D T K,k G O S,k K E A]),
  ([P K M Q,P E F L,N O R S,P O S T,P M O R,P A B D,P Q R S,N I Q R,P D F G],[k A A A,k A A B,k A A G,k A A L,k E D E,k E I A,k A I I,k D I K,k A A K,k F J A,k F J D,k A I G,k G E T,k B I O,k J I I,k E M I,k B I M,k E O J,k K J Q,k F J M,k K F K,k E O R,k E O T,k J J B,k J L Q,k E E K,k K D I,k J T J,k E A E,k I I E,k J J A,k E B O]), ([P D J Q,N K M Q,P O S T,N I J M,N G I K,P Q R S,P R S T,P K O R,N I J Q,P A B D],[k A A B,k A A L,k F M F,k D I K,k J I T,k E O T,k F T S,k E D L,k F D J,k K B D,k E J B,k B M R,k B M S]),
  ([P J M Q,N K M Q,N O R S,P Q R S,P R S T,P O S T,P K O R,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A L,k F S B,k K J O,k B G O,k E D E,k E I A,k A L J,k D I K,k G E G,k A A K,k K J J,k D A J,k D E J,k B G M,k F J A,k F J D,k F J G,k K A B,k G F L,k E O J,k K J S,k J Q G,k E B O,k B D F,k G M O,k D J K,k J E S,k G A B,k D T D,k G G D,k J O F,k I G Q]), ([P F L O,P D E I,P K O S,P O S T,P A B D,P E F L,N I K O],[k A A B,k A A L,k I G Q,k D I K,k A A K,k A G G,k G G D,k A G K,k E O M,k I I A,k J S O]),
  ([P D E I,P A B D,N J M Q,P G L Q,P O S T,N B D G,N G I Q,N I Q R,N I J M,N O R S,P K O S,P E F L,N I K O],[k A A A,k A A B,k A A J,k A A L,k K K A,k E I A,k D I K,k G E Q,k A A K,k E B M,k E B O,k J I K,k J E T,k D R S,k D I E,k K D I,k G L K,k J L I,k E O M]), ([P K O R,P D F G,N O R S,P Q R S,P R S T,P O S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K J O,k E D E,k E I B,k A I I,k B Q O,k G E G,k G E S,k D A J,k D E J,k F J A,k F J B,k F J D,k F J G,k G D S,k F S F,k A I G,k E J E,k J Q G,k G E R,k D T M,k E M I,k K J R,k A Q O,k K J S,k K J T,k D F A,k G M J,k G M O,k B M A,k J I J,k A G K,k A R A,k E D L,k D F B,k K K B,k A G E,k G A B,k D E Q,k D J M,k I I B,k K E O,k J S O]),
  ([N D J M,N J M T,N I M O,P E K O,P D F G],[k A A A,k A A B,k A A G,k A A I,k K F K,k E I F,k G G F,k I M A,k E E L,k D F A,k B M G,k G I O]), ([N J M T,N K R S,P R S T,P Q R S,P G K O,P D F G,P O S T,P E K O,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k J T E,k B G O,k E D E,k A I I,k B S J,k A L J,k D D F,k D I K,k B G M,k F J A,k F J D,k A I G,k G F L,k J J B,k B D F,k K K E,k A B Q,k E S G,k E J A,k E T G,k G K G,k D M D,k D T G,k F F L,k D A J,k E M I,k E O J,k D I D,k E J B,k G S S,k F D J,k F T S]),
  ([P D J M,P G K O,P J M T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F F,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A R M,k E I Q,k E L K,k E O M,k I M I,k E S G,k D A J,k B F B,k I O D,k F F L,k D M D]), ([P D J Q,N G I M,P J M O,P O S T,N I J Q,P M O R,P A B D,P Q R S],[k A A B,k A A L,k D D F,k D I K,k E S S,k E O T,k J J B,k J T J,k E E K]),
  ([P D F G,P O S T,P R S T,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k B T R,k B G O,k E D E,k A I I,k A A F,k A L J,k G E G,k A A K,k B G M,k F J A,k F J D,k F J G,k G D S,k A I G,k G E T,k E L K,k E L L,k G F L,k J Q G,k G E R,k A S R,k J I L,k K K D,k B D F,k A Q O,k D S K,k E B I,k E D K,k E F O,k K B O,k D F A,k B B B,k B F M,k K K F,k K K G,k G G F,k G G G,k G I O,k K G L,k D J K,k D M D,k D T G,k F S B,k E R F,k G A B,k E T K,k F F L,k E E M,k D B L,k D D I,k D A J,k E M I,k K K I,k D I D,k G M F,k G R I,k G S S,k I G S,k F D G,k G Q D,k F T O,k G A S]), ([P I M O,N D J Q,N D J M,P R S T,P O S T,P Q R S,P A B D,P M O R,P D E F,N I J Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K F K,k B K E,k J J B,k B G O,k D K G,k A A F,k B S J,k A A K,k K F B,k F D G,k B G M,k E I Q,k G Q D,k B I Q,k J I L,k B A E,k A L D,k A T Q,k D I I,k D G E,k E M R,k F T O,k J O J,k J O T,k J Q G,k E B B,k G R F,k G F O,k D O S]),
  ([P F K M,P I K R,P E G I,N B J Q,N D J Q,P I K Q,N D J M,N M Q R,P F G L,N I M O,N O R S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k D L B,k B G O,k E G T,k E I A,k E K F,k G E S,k A A K,k K F B,k A F J,k B G M,k B A Q,k D F I,k A T T,k B A D,k I M J,k A Q R,k A T Q,k I F Q,k D G E,k D E F,k A J R,k G O F,k G F T,k G O K,k E F I,k K A B,k D I T,k E G G,k I M R,k G B E,k D M O,k G G I,k J A B,k G A D,k G D D,k D J D,k I G M,k G G B,k D E Q]), ([N F K M,N D J Q,P O S T,N K Q R,N O R S,N I M O,P F G L,N K M O,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D O J,k I O I,k E B D,k E I G,k B G O,k D K G,k A A F,k D I K,k G E S,k A A K,k E G G,k B G M,k A D Q,k D A O,k G Q A,k F E I,k D I I,k I F Q,k E M R,k D E F,k J M T,k G E I,k G L S,k D O T,k I T L,k D G K,k D Q B,k G O I,k K E A])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D J Q,N M Q R,P Q R S,P R S T,N D J M,N O R T,P O S T,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D A A,k K K J,k E I O,k B G O,k E D E,k E G T,k E I A,k A A F,k D D F,k A A K,k D E T,k K F B,k A E B,k D A O,k D F I,k D F J,k B G M,k E I Q,k E L K,k E L L,k B I F,k G M I,k I M F,k A A T,k I M J,k B A E,k I M G,k I F Q,k D G T,k D Q K,k A T Q,k D E F,k G O L,k D G E,k J I L,k K K K,k K K M,k A J R,k G F T,k G O F,k G O K,k D I T,k E F I,k K A B,k K I E,k E G G,k K E F,k E R G,k I M R,k E E F,k G B E,k D M O,k G G I,k D F Q,k G A D,k J A D,k D J D,k G L T,k G G B,k I G M,k D E Q]), ([P J M O,N D J M,P Q R S,P O S T,N O R T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B T R,k K K J,k B G O,k D T T,k E D E,k E G T,k E I E,k A A F,k D D F,k D I K,k A A K,k K F B,k D A O,k D F J,k D F K,k B G M,k F O M,k E I Q,k E L K,k E L L,k B I F,k A A T,k B G Q,k B A E,k B M E,k I M G,k E R G,k A Q R,k B K O,k A T Q,k B K R,k F S B,k I F Q,k D G E,k F R S,k D E F,k K K O,k A B S,k E O R,k E O T,k E T J,k J Q L,k J T F,k J T J,k D L O,k E B B,k A J O,k G F T,k I B L,k D D I,k D I T,k D O M,k I B K,k K B M,k E E I,k J B S,k D F Q,k G G I,k D M O,k E T M,k G B E,k K K I,k A R T]),
  ([P E F I,N J Q R,P L O R,P O S T,N J Q T,P D E F],[k A A A,k A A B,k A A L,k A F S,k D T T,k E I A,k A A K,k G E Q,k F F O,k J J A,k J L Q,k D R S,k K D I]), ([P D J Q,P F K M,P I O R,P L O R,P O S T,P D E F,P F G K,N J M O,N O R S,N D J M,P R S T,P Q R S,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k A L S,k D I L,k K F K,k F M F,k B G O,k E G T,k E I A,k A A K,k F M I,k E O T,k F T M,k K F B,k B G M,k B I F,k K A B,k K K R,k F B O,k I M G,k D M O,k F K K,k J B A,k D F Q,k D F S,k I O F,k I S J,k E E B,k J T K,k K A K]),
  ([N J M Q,N D J M,P F L Q,P L O Q,N F J M],[k A A M,k G L G,k I Q L,k D G K]), ([N D J M,P O S T,P R S T,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k B T R,k K K J,k K K Q,k D K G,k E D E,k E I B,k D I K,k A A K,k K F B,k D A O,k D F I,k D F J,k D F L,k G J B,k F S F,k I M E,k I O B,k I O E,k I I D,k B I A,k B G Q,k E E R,k E G F,k E G G,k D E F,k G E M,k D Q E,k K K T,k B K R,k F S B,k F R S,k K K O,k E O R,k E O T,k K K S,k K K R,k A S S,k D M T]),
  ([P D J Q,P F I K,P O S T,N O R T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T R,k K K J,k K L A,k E D E,k E I A,k E I E,k A A F,k A L L,k D D F,k D I K,k D A O,k D F J,k E L L,k A B S,k A E E,k A E F,k A E M,k G A M,k E O J,k F T K,k F T S,k E T J,k G F A,k B K S,k E R R,k F D J,k I B L,k A T Q,k E J B,k K A B,k I O L,k D G E,k F M J,k E G G,k E K D,k E J E,k E J F,k A J B,k D E F,k I O O,k E O O,k G D Q,k I M S,k J Q J,k E J Q,k K B M,k K J D,k G J R,k E E I,k G T E,k D F Q,k E Q I,k J B G,k J R L]), ([N M Q R,P K O R,N O R S,N J M Q,P F G L,N K M Q],[k A A A,k A A B,k A A L,k A A M,k J Q J,k E I A,k D I K,k K A B,k A E F,k E G G,k I M S,k A J B,k A J D]),
  ([N L O R,N E F I,N J Q R,N D J Q,N F K O,N J M T,P R S T,P O S T,P J O R,P F G L,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D I M,k E B J,k E G I,k E K E,k K E F,k B G O,k D E G,k D G G,k A E F,k I O K,k B G M,k A J B,k G S O,k E E F,k D M O,k D O F,k I M S,k J A L,k G L R,k B L I,k J S O,k I S T,k J S S,k B J G,k D F Q,k B J M,k G S M,k D O E]), ([P K M T,N J M T],[k A A A,k A A L,k B L D,k A A K,k J L F]),
  ([P M Q R,P O S T,P R S T,N O R T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T R,k F D J,k F M I,k F R F,k K K J,k K L A,k E D E,k E I A,k A A F,k B T J,k D I K,k A A K,k D A O,k D F J,k I R I,k E L K,k A D R,k A E F,k E O M,k F T S,k A D I,k A M K,k G E R,k G F A,k J T E,k K L F,k F T G,k A Q O,k A T Q,k K D I,k D L F,k D F A,k D G E,k A G K,k A J B,k G S Q,k I F Q,k I M B,k D E F,k E E B,k K G D,k K J D,k J J A,k G O G,k J I T,k E G G,k K L E,k I M M,k F F T]), ([P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K J G,k B G O,k D T T,k E D E,k A A F,k D I K,k B T R,k K K J,k K L A,k K L G,k B G M,k E L K,k A E F,k D A O,k D F J,k A E M,k A L K,k G F A,k E O J,k E O K,k E Q E,k A T Q,k E J B,k J Q I,k B M K,k D G E,k F M J,k B Q J,k A J B,k D E F,k D K Q,k D O F,k F F M,k B K S,k G J S,k D M O,k K L D,k E A R,k K L B,k E O O,k G S Q,k K J D]),
  ([N E F I,P I K S,P R S T,P F K R,P G K O,N F M O,P E G I,N D Q R,P I K R,N J Q R,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E I A,k D E G,k D I K,k B G M,k I B A,k A E F,k D M O,k G F A,k A R O,k F Q R,k I B G,k I S S,k J A B,k A T Q,k I O Q,k D K R,k D A Q,k G A D,k A J K,k D D I,k D G E,k I B I,k D J D,k A J J,k D O F,k I G L,k E O T,k I A T,k F A G,k I B B,k J B J,k J D A,k J R M,k J T K,k E O J,k G R R]), ([P D E F,P G K O,P E F I,N J Q R,P M O R,N M Q R,P F K R,N D Q R],[k A A A,k A A B,k A A G,k A A L,k B S G,k I B A,k B G O,k D R M,k D T T,k E D E,k A M Q,k A L J,k A O A,k B G M,k A M T,k F F M,k F F O,k F F L,k G F I,k I F O,k E J B,k J J B,k A S R,k B D F,k F G B,k D D I,k D I T,k D M D,k F S M,k I M Q,k I O D,k G B E,k E R G]),
  ([N K O R,N D Q R,P R S T,N J Q R,N M Q R,P F K R,N K M O,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B B G,k B T T,k B G O,k D T T,k E D E,k D I K,k B R B,k D A A,k D L T,k E F Q,k E J R,k E L A,k K B O,k B G M,k A R M,k A D R,k A E F,k B R E,k A M I,k D K R,k G E R,k A I K,k G F A,k I B E,k A Q O,k G F E,k A T Q,k D F A,k B F B,k D G E,k A J O,k A K D,k G S Q,k I B L,k A K B,k I O L,k I O M,k A I B,k E J F,k D Q K,k E D R,k E D T,k I B F,k K L J,k K L K,k A F T,k A G D,k D A J,k D E F,k A Q A,k E O T,k F M J,k F M L,k I F Q,k I I K,k E J B,k J J B,k D F J,k D J K,k E O J,k I G S,k G A B,k G G F,k G R O,k I B D,k J T K,k E E O]), ([N D E F,P K O R,P F L O,P R S T,N J Q R,N M Q R,P F K R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k D T T,k E D E,k A A F,k D A J,k D E F,k D E I,k D E J,k D I K,k A A K,k A R M,k E I Q,k F M J,k F M L,k I L A,k A D Q,k A D R,k F O B,k B G Q,k E J B,k J I S,k J I T,k G B L,k B F B,k E O J,k I G Q,k A G R,k G G E,k K F K,k G G D,k E O T,k I F Q,k I K Q,k G A B,k D F J,k J T K,k D J K,k E F K,k G G G])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P A B D,P E G I,N D Q R,P G L O,N I M O,P D E G,P F G K,N K M R,P R S T,P F K R,P J M Q,P D J Q],[k A A A,k A A B,k A A J,k A A L,k A A M,k B G O,k E D E,k E K F,k A L J,k D I K,k A A K,k B G M,k F I E,k G D T,k G F K,k E O J,k E O R,k E O S,k E O T,k F T S,k J I L,k G F A,k B D F,k E J I,k E J K,k A T Q,k F D J,k K L I,k D G E,k K L L,k G R R,k J I T,k J T K,k E F K,k G G B,k G G G,k D J D,k D F J,k G A D,k I M M,k G G I]), ([P J M Q,P K O R,P R S T,N M Q R,P E L O,P Q R S,P F L O,P G L O,P F K R,N J Q R,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K L M,k B G O,k D T T,k E D E,k D D F,k D I K,k A A K,k B G M,k A R M,k F F L,k F O O,k A E F,k B G Q,k A I K,k G F A,k J Q L,k G F E,k A T Q,k B F B,k D G E,k D M D,k A J B,k F L F,k G S Q,k D O F,k A B S,k F G B,k A B R,k E T J,k I M F,k I B A,k I B K,k D Q K,k E D R,k D D I,k D O J,k I G J,k I B J,k D E Q,k F I E,k J I T,k J J B,k K L O,k D A M,k D A Q,k G G M,k I B G,k D M O,k F S G,k F S M,k G D M,k A B I,k E R R]),
  ([P F K R,N J Q R,N M Q R,P R S T,P E L O,P Q R S,P F L O,P G L O,N O S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k B T T,k D K G,k E D E,k A A F,k D D F,k D I K,k A A K,k D A A,k E L M,k A E F,k G F A,k A T Q,k D G E,k G R L,k G S Q,k B L L,k A B S,k A K S,k E T J,k F M B,k J J G,k K L L,k K L Q,k B K S,k E J B,k K L D,k F J A,k D F J]), ([N J M Q,N F K R,N O R S,N M Q R,P G L O,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D J T,k E J B,k B S G,k E D E,k D I K,k D G J,k F J A,k F M J,k A E K,k A J B,k D A O,k D F J,k D E F,k D O F,k E Q E,k I M S,k G J S,k J Q J,k E A R,k K J D,k E O O]),
  ([N K O R,P A B D,P R S T,P Q R S,N D J M,N J Q R,N F K R,N D J O,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k D A A,k D L G,k E B J,k E F Q,k K B O,k B G O,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D G J,k K F B,k K J D,k D J Q,k D O S,k B G M,k A R M,k E I Q,k E L L,k G I R,k I M F,k D E F,k G B F,k I M I,k B M F,k D K D,k F M L,k I F T,k A G Q,k B F B,k E M I,k J J B,k I I K,k D I D,k I G S,k A F B,k D T G,k G A B,k G S S,k A B S,k E O T,k E T J,k J T K,k I B D,k E E O]), ([N D E F,N D J M,N M Q R,P F L O,P K O R,N J Q R,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k E I G,k B G O,k D T T,k E D E,k D E F,k D E G,k D E J,k A A K,k D E T,k A Q R,k B K L,k B G M,k A R M,k F M L,k I I J,k I G E,k G E R,k I F Q,k F O B,k J I T,k D J O,k A Q O,k D F J,k B F B,k I G Q,k D F A,k G G D,k G A B,k D B J,k D J K,k F S I,k G G G,k E S A,k E F I]),
  ([N J Q T,P D F G,N D J M,N E F G,P R S T,P M R S,N I J Q],[k A A G,k J T K,k J M B,k G G F,k G R Q,k B K G,k D M M,k B E L,k B F A]), ([P D F G,N I J Q,N E F G,P F G M,N J Q R,P A B D,N D J M,P R S T,N M Q R],[k A A A,k A A B,k A A G,k A A L,k E D F,k B G O,k A L J,k D I K,k A A K,k F J G,k B G M,k G F L,k J I S,k B D F,k D M D,k G G G,k E F I,k E F K,k J M T,k K M B,k E O T,k G M R,k G S L,k J I D,k D M M]),
  ([N I J Q,P D E F,N J Q R,P I L R,P R S T,N F K R,N D J M,P J O R,P G L O,N K M O,P A B D,N M Q R,P K O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k E D F,k K F K,k B B F,k J I T,k B G O,k E I A,k A A K,k D G J,k F F L,k K F B,k B I J,k B G M,k B A S,k A J B,k I M F,k D O F,k B D O,k D Q K,k B E G,k D M I,k K M D,k D F J,k I M M,k I O I,k G G I,k G F T,k D F Q,k G A D,k D I T,k I G J,k I S T,k D B D,k E Q T]), ([P A B D,N J Q R,P G L O,P I L R,P R S T,N F K R,N M Q R,P F L O,P Q R S,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D A A,k B G O,k E D E,k A A F,k D I K,k A A K,k B G M,k J A O,k E L K,k E L L,k J J E,k K L S,k B M B,k E O J,k E O O,k K F K,k D L F,k K L T,k K F B,k B B F,k K M A,k I M F,k K M E,k D Q K,k F J D,k F I E,k D F J,k D E Q,k I O I,k I G J,k G F T]),
  ([P K O R,N A B D,N F K R,P Q R S,P R S T,P J M Q,P E L O,N M Q R,N J Q R,P F L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E D E,k A A O,k D A J,k D A L,k D A M,k A L J,k D D F,k A A K,k D A O,k D A Q,k B G M,k F F L,k G E Q,k F J D,k F J I,k G E S,k G F L,k D B F,k J I T,k D D G,k B D F,k G G M,k K J I,k D M D,k E F I,k G G G,k E S K,k F T L,k K B E,k E R R,k D O S,k E D R,k G D M,k G D O,k F S G,k A O B]), ([N J Q R,N M Q R,P R S T,P E L O,P Q R S,P F L O,P G L O,P I L R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k K L R,k B G O,k E D E,k A A F,k D D F,k A A K,k D A A,k D G J,k J A Q,k K M F,k B G M,k J A O,k E L K,k E L M,k A J B,k D A J,k D A O,k B D F,k J J E,k K L S,k D O F,k F F L,k K M G,k F G B,k D M D,k E F O,k B F M,k I O D,k G G G,k E S G]),
  ([N A B D,P G K M,N D J M],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B G O,k E D E,k D A J,k A L J,k D A O,k B G M,k F F L,k G F L,k G G G,k B D F,k D M D]), ([P D F G,P F K M,N D J Q,P F K O,N A J Q,P D G K,N A D E,N K R S,N M Q R,P Q R S,P R S T,N D J M,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A I L,k G G G,k K M J,k E D E,k G G F,k A A F,k G F F,k G F B,k D T G,k F J G,k E E M,k E L K,k D D R,k D J K,k D M D,k J Q G,k F S J,k E R F,k E T K,k G R I,k G M F,k D B L,k D D I,k F T O,k I G S,k G A S,k G Q D]),
  ([N K O R,N A J Q,P R S T,P Q R S,N D J O,N D J Q,N B J Q,P E G I,P I K Q,N D J M,N M Q R,N G I K,N K M O,N A J O,N O R T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K F K,k D L B,k D A A,k D L T,k D S L,k E B J,k E F Q,k K B O,k B D A,k E I G,k B G O,k D T T,k E D E,k E K T,k D E T,k K F B,k A D F,k A M I,k A R F,k B B B,k B F M,k E D R,k B F D,k B K L,k B G M,k G E R,k K M J,k B F B,k B A E,k D K D,k A Q O,k A T Q,k E M I,k D F A,k D G E,k D I D,k F T D,k A J O,k F T E,k K M K,k G O K,k A I M,k D B T,k I G A,k K K L,k D B O,k A T M,k G Q D,k G F T,k K J D,k A T A,k A L A,k D D I,k D M O,k D I I,k E T O,k F T O,k J Q G,k G R F]), ([P F G L,N D J Q,P I K Q,P E G I,P Q R S,P R S T,N D J M,N L R S,P G L O,N F K O,N M Q R,N A J M,N K M O],[k A A A,k A A B,k A A I,k A A L,k A A M,k D A G,k K F K,k A S M,k I O I,k E I G,k B G O,k E D E,k E G T,k E I A,k A A K,k D G G,k D A E,k K F B,k A S F,k A S K,k A Q R,k B G M,k B A S,k F T E,k G O F,k K L I,k I M J,k I F Q,k I F R,k E F I,k K A B,k B T T,k D E F,k E E F,k D S Q,k A B J,k G F T,k K M I,k D D I,k I G J,k F D G,k D B R,k D R I,k F I G,k G G B,k J Q G,k D D L,k I S B,k F S L,k F T R,k G G I,k D M O])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G K M,P A B D,N A J Q,N I Q R,P R S T,N D J M,P K O R,N D J Q,P F L O,P I K Q,N O S T,N A J M,N F K O,N M Q R,P D F G,P D G K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K F K,k B T T,k G G G,k A K O,k G O Q,k B G O,k E D E,k G M O,k B Q O,k G F F,k A A K,k D E T,k D A A,k A S F,k A K M,k B Q K,k D S F,k B G M,k J E S,k D J K,k D M D,k G E R,k A S L,k D T S,k F T A,k B Q J,k G A B,k F F L,k A Q O,k B G D,k D I O,k G G D,k D E J,k D F A,k I G O,k I G Q,k A I A,k F T D,k G G B,k G Q B,k D B R,k D I I,k I K O,k F T O,k A G J]), ([P A B D,N D J Q,P R S T,P D F G,N I Q R,N A J Q,P F L O,N K M O,N M Q R,N D J M,P K O R,P I K Q,N O S T,N A J M,N F K O,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A L,k K F K,k B T T,k B G O,k E D E,k E I D,k G M O,k A A K,k D E T,k E L A,k B G M,k E M I,k F J G,k J E R,k G E R,k J F A,k D I D,k A Q O,k K M O,k D F A,k E F I,k G M K,k G Q A,k J M T,k I I J,k D I I,k D E J,k F T O,k F F L,k G R E,k D M I,k D M M,k G L L,k J I D]),
  ([N M Q R,P E L O,P R S T,P F L O,N O S T,P Q R S,N L R S,P G L O,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k B G O,k D E E,k E D E,k A A F,k A L J,k D D F,k D I K,k A A K,k B G M,k E L K,k A L I,k A D R,k A E F,k A B K,k G F A,k A T Q,k D G E,k A J B,k I M B,k E E F,k K M I,k B M K,k B O I,k E S S,k F A S,k F B R,k F D G,k F F I,k J Q R,k J T E,k B M L,k F O Q,k B O G,k J I L,k A D G,k A M E,k K E T,k A D F,k A M A,k A R B,k B G Q,k E T B,k I G F,k B K R,k D K D,k F R S,k E D O,k K M L,k I A A,k K M M,k D F J,k F J G,k J Q G,k K M Q,k D A M,k D B A,k K M J,k G J E,k E F I,k G D A]), ([N D J M,N G I R,P Q R S,P R S T,N J M Q,P E G I,P G L O,P F L O,P D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K F K,k A J F,k E D E,k A A F,k E L K,k B M E,k I I E,k I I G,k I O E,k D E J,k D E Q,k D F J,k F F L,k F I G,k G L F,k J Q G,k D M L,k B E S]),
  ([P A B D,N E F G,P D F G,N G J M,P R S T,P Q R S,P D J M,N A M Q],[k A A B,k A A L,k D I K,k E O M,k F T S,k J G L,k J T E,k D M M,k G S L]), ([N E F G,P D F G,N I K O,N B M Q,P E L O,N G J M,P R S T,P Q R S,P D J M,N A M Q,N D M Q,N G I K,N G Q R],[k A A B,k A A G,k A A I,k A A L,k A A M,k K M T,k D M L,k A I I,k G E S,k A A R,k D A M,k G K T,k G E T,k D D G,k G G M,k F R S,k D B K,k E D O,k K J F]),
  ([N D E F,N G I K,P R S T,P Q R S,P J O R,P D J M,N A M Q,P F L O,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A L,k D J R,k D K E,k E D E,k E I D,k D A J,k D E F,k D E J,k D I K,k A A K,k G F D,k G A F,k F M J,k I G Q,k E O M,k F T S,k J L I,k J T E,k K D K,k K D M,k G S K,k E E F,k E D O,k A R E,k G M E,k D F G,k D E S,k A G R,k I L D]), ([N G K M,P J O R,P Q R S,P R S T,N A M Q,P G L O,N B M Q,P E L O,N D M Q,P F L O,P M S T,N J M Q,P D F M,N I M O,N K M R,N G M O,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B F R,k J F E,k B F K,k B F E,k E D E,k E G L,k D D F,k D I K,k A A K,k B F Q,k B F I,k E F M,k A F M,k A E E,k B D J,k G B K,k B D D,k B D K,k B E J,k D Q Q,k A T Q,k J I J,k K M S,k D G E,k E S O,k K O B,k A J B,k J F M,k F F L,k D O F,k K O A,k G Q E,k D A O,k D F J,k E O M,k I M M,k I M S,k J T E,k B L I,k I S S,k J S S,k E D R]),
  ([P F G L,N D J Q,P G L O,N O R S,N J Q R,N I J Q,N J M T,P R S T,N D J O,N L R S,P J O R,N J M O],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A S M,k D I M,k D L I,k D L J,k K L F,k G J Q,k B O E,k I O E,k B T F,k A A K,k A S K,k A D R,k A E F,k D A E,k K D M,k D A O,k K F B,k G M J,k G F A,k G S O,k K L I,k D K Q,k K F K,k I I L,k A T Q,k B A K,k J A J,k G O D,k A E M,k D E F,k D G E,k D G R,k D S O,k I M B,k I M S,k G S Q,k A J J,k K M R,k E E F,k B L I,k K J D,k K E L,k I S T,k J S S,k J I T,k E Q L,k D F Q,k I M M,k G S M,k F F T,k I E M,k D O E,k B J M]), ([P A B D,N J M R,N O R T,P R S T,N E M O,P Q R S,P J O R,P D J M,N A M Q,P F L O,P G L O,N I J Q,N D J O,N L R S,N J M O,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D A A,k D T T,k E D E,k D S T,k D D F,k D I K,k A A K,k A R M,k A D I,k E S O,k F T T,k A D R,k A E F,k A E M,k E O M,k F T S,k A I K,k E Q L,k J T E,k G F E,k G S K,k K O E,k B F B,k A R E,k A R R,k D F J,k D T Q,k D F G,k D F Q,k F J A,k F J I,k G J M,k G S L,k I E L,k A G R,k A I G,k J L O,k E E R,k I L B,k E M I,k B F A,k D E Q,k D I D,k D M M,k G S J,k G S S,k F F L,k D D Q,k K O B,k B J E,k J I J,k J J J,k E F M,k D R A,k F T I]),
  ([N A B D,P F L O,N B M Q,N J M Q,P Q R S,P R S T,N D M O,P J O Q,P E L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B M D,k B G O,k E D E,k D A J,k D A M,k A L J,k A A K,k A A R,k D A O,k D A Q,k A F M,k B G M,k F F L,k G I G,k F J A,k F J I,k G E S,k G F L,k G E T,k B L F,k D B J,k D D G,k B D F,k D B K,k F R S,k D M D,k E D O,k G B J,k K J F,k E F M,k G G M,k J I J]), ([P D J M,N E M O,P R S T,N O R T,P Q R S,P J O R,P A B D,N A M Q,P F L O,P G L O,N I J Q,N D J O,N L R S,N J M O,P M S T,P M R S],[k K O F,k F M E]),
  ([N L O R,P Q R S,P R S T,N O S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T T,k D T T,k E D E,k A A F,k D D F,k D I K,k A A K,k D A A,k D S Q,k E B Q,k E G I,k K E F,k A R M,k E L K,k A E F,k K M R,k A I K,k B S T,k F D J,k F F K,k F M I,k F O L,k F R F,k F R G,k F R L,k F R Q,k F S B,k K E L,k G F E,k B S R,k A M K,k A R K,k D F D,k B B O,k D G O,k I R I,k B G I,k D K L,k B K D,k B M E,k B F B,k F R M,k I O L,k E J E,k E J F,k G A A,k K O G,k K O D,k K O I,k A G M,k A J F,k I I E,k I O E,k D E J,k D F J,k F F L,k G G G,k D M D]), ([N F G L,N D J M,P R S T,P L O R,N K Q R,P F G M,P Q R S,N E F G,P A B D,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k D M F,k E D E,k D I K,k D F J,k J F J,k F J D,k G M R,k K M D,k E O R]),
  ([N D J Q,P K M Q,N K M O,P F K Q,P D E F],[k A A B,k A A L,k A A M,k G L S,k D I K,k D O J,k A E F,k G O F,k G F A,k D G E,k A T Q]), ([N D J M,P F L O,P R S T,P Q R S,P A B D,N O S T,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k F R D,k B G O,k D T T,k E D E,k E I A,k E I D,k A A F,k B R M,k D D F,k D I K,k A A K,k D E T,k K F B,k A R M,k B O R,k B B K,k E I Q,k E L L,k G E R,k I M E,k I Q L,k I S K,k B A D,k I M I,k A Q O,k B G Q,k F S B,k A T Q,k B F B,k D F A,k B A A,k B K R,k B K T,k K A B,k D G E,k D O F,k F R S,k I T L,k A K A,k A J T,k F L L,k A I A,k J A S,k F I T,k J J E,k I L Q,k D E J,k F F L,k K O L,k D M D,k A B S,k E O T,k J A T,k E T J,k J T G,k J T K,k B F L,k I A T,k D M I,k K O K,k J A J,k E G J,k J B R,k K A K,k I B A,k I B J,k D O J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F L O,P A B D,P R S T,P L O R,P Q R S,N O S T],[k A A A,k A A B,k A A L,k A A M,k K O M,k E I A,k D I K,k A E F,k E O J,k E O M,k J T E,k I T B,k A J K,k G L A,k A J J,k B K S,k F T S,k K A B,k F D J]), ([P D J M,N E F L,P D F L,P Q R S,P R S T,P A B D,P L O R],[k A A A,k A A B,k A A L,k E I A,k E I B,k E I D,k D I K,k F S F,k E O J,k E O M,k D Q E,k J T E,k K L F,k G L B,k K D K,k B K S,k D Q F,k K A B,k G S R,k F D J,k F T S]),
  ([P K M R,N F J R,P D E F,N J Q R],[k A A A,k A A B,k A A L,k B G O,k D T T,k A A K,k B G M,k J A K,k J I S,k D M O,k F F O]), ([P D J Q,N D J M,P D F L,P R S T,P L O S,P D E F,P Q R S,P A B D],[k A A A,k A A B,k A A G,k A A L,k A M B,k K F K,k F M F,k E D E,k E I A,k E I D,k D D F,k D I K,k G E M,k A A K,k K F B,k F O O,k A B S,k E O T,k B G Q,k E T J,k B A A,k D O F,k I A T,k K O R,k K A K,k J T K,k G R S,k D Q F,k K D K,k K D Q,k B L E,k B L R]),
  ([P D E F,P A B D,P R S T,P Q R S,P D F L,P L O S,P L O R],[k A A A,k A A B,k A A G,k A A L,k B G O,k D K G,k E I A,k E I B,k A A F,k G E M,k A A K,k B G M,k F S F,k D O T,k K O Q,k D Q E,k K O S,k G L G,k G O I,k F S B,k K A B,k G Q A,k D I I,k E M R,k J M T,k J Q G,k K E B,k D Q F,k G R G,k G S R,k F T O,k F D G]), ([P J Q R,N D J M,N F G L,P R S T,N I J T,P L O R,P Q R S,P A B D,N B D G],[k A A A,k A A B,k A A G,k A A L,k A A M,k F D G,k F M F,k J Q G,k B G O,k E I A,k E I B,k A A F,k A A K,k D F J,k B G M,k F S F,k D T I,k G M O,k D T M,k J E T,k D I E,k G L K,k G O S,k F S B,k K A B,k G Q A,k J M T,k D I I,k K E B,k F T O,k D T Q,k G R J]),
  ([N D J Q,N M Q T,N F G L,P R S T,N J Q R,P D G L],[k A A G,k G S T,k A A F,k D T Q,k D T I,k K E B,k G O S]), ([N D J M,N F G L,P R S T,N I J Q,P A B D,N I J T,P L O R,P Q R S,N B D G,N G I O,P L O S],[k A A A,k A A B,k A A L,k K Q A,k E I A,k E I B,k E I D,k D I K,k A A K,k J J A,k F S F,k J I S,k B E B,k D T M,k K A K,k D I E,k G L K,k F S B,k K A B,k J M T,k K Q B,k E O T,k J L Q,k J T K,k K D K,k G R T,k D T Q]),
  ([P A B D,P Q R S,P R S T,P L O R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K O O,k B G O,k E D E,k E G T,k E I B,k E I D,k B R M,k D I K,k A A K,k D G K,k E B R,k B G M,k F S F,k A D R,k B I F,k K O T,k G E R,k D E F,k A Q O,k F M J,k F M L,k F M Q,k F M R,k F M S,k D F A,k D K D,k E E E,k A G K,k E M I,k B J R,k I F Q,k F O A,k K Q D,k E O J,k E O M,k E J B,k J I K,k J L I,k J T E,k F D J,k B E B,k K D K,k F T S,k D I E,k D T Q,k G S T]), ([P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K L I,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k B T M,k B G M,k A R M,k A E F,k B T Q,k A I K,k K O J,k G F E,k K A E,k K Q E,k B F B,k A A O,k D A J,k D A K,k D A O,k F F L,k G E O,k F J D,k F J G,k F J I,k G E S,k D M D,k D B D,k J Q G,k D Q K,k D M F,k F K B,k J E T,k B D L,k G D E,k B E B,k F F I,k J J A]),
  ([P D J M,N J Q S,N I J Q,N A B D,P L O R,N L O S,N G K O,N Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D G,k B G O,k D A J,k D A L,k D A M,k B R M,k E M E,k D A T,k D D F,k A A K,k A A R,k D A O,k D A Q,k B G M,k F F L,k G E Q,k F D R,k F J A,k G E S,k G E T,k D R S,k E J A,k D D G,k D B K,k J I K,k E S I,k E L D,k K E G,k F E R,k D S R,k E F R,k D M O,k J J O,k F S G,k G G M,k F D K]), ([P D J Q,P L O R,N A B D,N Q R S,P Q S T,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k D T T,k E D E,k D A J,k B R M,k E L G,k E M E,k A L J,k D A T,k A A K,k A A R,k D A O,k D A Q,k D A S,k B G M,k A R M,k F O T,k F F L,k G E M,k A L I,k F D S,k F D T,k G E S,k G F L,k F J T,k J I L,k D B A,k D B J,k D D G,k D M F,k B D F,k J F O,k D M D,k D Q B,k F E Q,k G J F,k K Q G,k G G G,k G G I,k E F F,k J E L,k D M O,k F E A,k F S G,k K E G,k F D K,k E F R,k G G R,k J J O]),
  ([N D J Q,P G L O,N K Q S,N E F L,P D F G,P F G K,P L O Q,P D F L],[k G M Q,k G O J,k J G A,k D Q B]), ([N D J M,N J Q S,N I J Q,P F L O,N G K O,N Q R T,N A B D,N M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E D G,k E J K,k E J J,k K M J,k B G O,k D A J,k D A M,k E L T,k E M F,k A A K,k D A O,k D A Q,k D A S,k D A D,k D A F,k E F J,k B G M,k F F L,k J I L,k F J E,k G E S,k G G I,k G O J,k K E M,k E F F,k J J F,k D D G,k D M O,k K Q I,k K E G,k F S G,k D S O,k E F R,k F D K,k J J O,k G G M]),
  ([N A B D,P J Q R,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G O,k E D E,k D A J,k D A M,k B T I,k E K G,k E L G,k E L S,k E M E,k E M G,k A L J,k D D F,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k B G M,k F O T,k F F L,k G E M,k B T G,k A L I,k F J A,k F J G,k F J I,k F J O,k G E S,k G F L,k G E T,k A J B,k J I L,k D B A,k E E R,k D B J,k D D G,k D M F,k B D F,k D B K,k D O F,k B E B,k J E I,k D M D,k F A E,k B J S,k J I K,k J O I,k F E Q,k J O Q,k B A I,k K Q J,k D Q F,k A L T,k E S T,k E T A,k K Q I,k B B M,k D S O,k G J F,k A F A,k F E D,k K Q K,k E S G,k E S I,k E A M,k E L D,k K E G,k F E R,k E F R,k D M O,k J J O,k F S G,k G G M,k F D K]), ([P G L O,N J M Q,P L O Q,P J Q R,P I O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J E K,k D T T,k E D E,k D I K,k A R M,k A E F,k E O R,k A I K,k G F A,k E M J,k A T Q,k D G E,k A J B,k D O F,k I M B,k D I A,k G O O,k B E B,k J I K,k F J A,k F M J,k D F J,k D E F,k I R A,k F G F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P L O S,P F L O,P R S T,P A D M,N K Q S,P J L O,N J M R,N Q R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k J B M,k J Q Q,k E I A,k E L S,k D I K,k E T I,k K A M,k A E E,k I A Q,k F F A,k D G E,k A T Q]), ([N D F L,P B D M,N J M R,N J M T,N J M Q,P R S T,P A D M,P J Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T E,k B G O,k D T T,k E D E,k D I K,k D A S,k D G K,k E G Q,k E K G,k E K Q,k E L S,k B G M,k A D Q,k A E E,k A E F,k E O R,k K Q M,k G A I,k G A J,k G O E,k A S L,k A Q O,k A T Q,k B A F,k A S O,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I M B,k I Q B,k D E F,k J S R,k F G F,k K Q O,k B G G,k D R E,k E E B,k E G J,k J G E,k B G F,k G A G,k I R D,k J I K,k D J G,k D F Q,k F F M,k G O B,k D M O,k I I R,k D O B,k G M T,k B I D,k E J S,k J R O,k J S Q,k E Q K,k J M Q,k I A O]),
  ([N L O S,N G L O,N F L O],[k A A B,k A A I,k A A L,k D T K,k D Q B,k D I K,k G E M,k A D R,k D E F,k I F Q,k A G K,k A G L]), ([P I L O,N D M R,P K Q R,P A B D,P L O S,N K Q S,P L O Q,N J M Q],[k A A A,k A A B,k J K G,k J I K,k B G O,k D K G,k I A S,k B G M,k E M K,k D I I]),
  ([P F G L,N J M R,P K Q R,P A B D,P L O S,P L O Q,N J M Q,P I O S,P B D M,N F L O,N J M T,P Q S T,P J Q R,P G O Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k A B A,k K L F,k B M K,k D T T,k E I A,k A D S,k G E S,k A A K,k D K M,k B A R,k A B E,k D F L,k J Q K,k D G G,k K A G,k A J B,k B T E,k F B B,k I Q B,k B T B,k I K A,k B L K,k J S R,k E Q L,k D E F,k B L A,k G E M,k K A K,k D D J,k A M L,k I A Q,k K Q S,k J B K,k D F S,k G E T,k D M R,k E T L,k E T Q,k J I O,k E A D]), ([P D J M,P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K Q F,k E D E,k E I A,k A L J,k D D F,k D I K,k A A K,k E D A,k E G Q,k E K G,k E L S,k K Q L,k A L I,k A B Q,k A D R,k A E M,k E O J,k E O K,k E O M,k E O R,k G E R,k K Q M,k K L F,k K Q Q,k A Q O,k A J M,k G O J,k D F A,k A J B,k K Q R,k A G K,k I M B,k K A M,k K D I,k B E A,k E E T,k K Q T,k A I O,k D M F,k F J A,k F J I,k F F L,k J I O,k D E L,k E D Q,k I J F,k J S R]),
  ([N J M Q,N D J M,P G O Q,N F J M,P F O Q,P L O Q,P J Q R,P I O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k I Q G,k K Q M,k E D E,k I J G,k D F L,k D E L,k G E S,k F F L,k D M F]), ([N E F G,N F G L,P L O S,P L O Q,N G I K,N D J Q,P Q S T],[k A A A,k A A B,k A A G,k A A M,k D M F,k B D A,k E D E,k D F J,k J E I,k B F D,k F J G,k B F B,k J O I,k D M D,k J G A,k G M Q]),
  ([P G L O,N I J T,P L O S,P R S T,P D G K,P Q S T,N I J R,N G I K,N G I O],[k A A A,k A A B,k A A J,k A A L,k K Q F,k B E B,k E I A,k D D F,k E L S,k J K F,k K A M,k J E I,k E T B,k J O I,k I A E,k J G A]), ([N F G L,P L O S,P J M Q,P Q S T,P A B D,N D J M,N D J Q,P R S T,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k B D A,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k D F J,k E D A,k E K G,k E L S,k B F D,k B G M,k K A M,k D T I,k F J E,k F J G,k F J O,k K R D,k B F B,k D K D,k F F L,k E M I,k D E L,k D I D,k K R E,k D I E,k D J M,k G O S,k G A B,k E L O,k G E Q,k G G D,k J J F,k I J E,k I J B,k K A G,k J O O,k F D D,k J Q B,k J T M,k D T O,k E Q B,k G K S,k I A J,k F S T,k D I I]),
  ([N F K Q,N I J R,N Q R S,P F G O,N D J Q,N D J M,P D E F,N K Q S,P L O S],[k A A B,k A A G,k A A J,k A A L,k A A M,k D O R,k J B M,k A A F,k E G Q,k G E M,k A A K,k G F T,k D G K,k D O T,k I Q M,k G O I,k J J F,k E L O]), ([P F K Q,P L O S,P Q S T,P J M Q,P A B D,N D J Q,N K M O,P D E F,P K Q R],[k A A A,k A A B,k A A L,k A A M,k K O L,k E I A,k D I K,k K A G,k A E F,k J T M,k G F A,k E Q B,k A T Q,k I A B,k D G E]),
  ([N E F K,P F G O,P G O Q,N D J M,P E G I,P Q S T,N G L O,N F K Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k D O R,k I I S,k E D E,k A A K,k D E R,k F I G,k G E O,k J O I,k D J E,k I O R,k G A D,k G G I]), ([P L O S,P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k K R A,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k E D A,k E G Q,k E K G,k E L S,k E M E,k K Q L,k K F K,k B G M,k F O T,k K A M,k E O R,k K F B,k J I L,k I M F,k K R B,k D K K,k D Q K,k K R F,k A Q R,k B A A,k G E S,k I F Q,k D O F,k D F L,k D E F,k F G F,k K R I,k I R A,k K R J,k G F T,k A S S,k I Q M,k A S T,k B I O,k A O D,k F F Q,k F F S,k K R G,k J O I]),
  ([P F L O,P K Q S,P Q S T,P L O Q,N F I K,N E J Q],[k A A A,k A A B,k A A I,k I O S,k I J Q,k B G O,k D T T,k J O I,k D E J,k B G M,k F F S,k D M O]), ([P K Q S,N G I K,P L O Q,P Q S T,N L O S,N D J M,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k B L Q,k F Q T,k E D E,k A A K,k D E T,k B L O,k D E B,k I M B,k F I O,k F B K,k E E B,k I R D,k D F Q,k G G I,k K R L,k D Q B,k K Q R,k G E M,k J E I,k D E F,k J O I,k F M Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P K M Q,N Q R T,P O S T,N K M O,N I J R,N D J Q,P D G K],[k A A L,k G O Q,k A A K,k E F F,k J J F,k K E G]), ([P K Q R,P O S T,P I M Q,N I J R,P D G K,P A B D,N K Q S,N G K O,N D J M,P D F G,N M Q S,N K M O,N D J Q,N I J T,P I K Q],[k A A B,k A A L,k J O G,k D I K,k K R O,k E F J,k G G G,k D T D,k D T F,k K B D,k I A E,k J M D,k E Q B]),
  ([N F L O,N I J T,P I M Q,N D J Q,N K M O,P D F G,N Q R S,N I J R,P A B D,N K Q S,N D J M,N M Q S,N L O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k E B R,k E D E,k E I A,k A I I,k G M O,k E B M,k E L G,k G E G,k A I G,k J E M,k E D Q,k E M I,k D I D,k G O R,k K R Q,k E F S,k G M Q,k D T A,k D T D,k G O Q,k K B T,k E L D,k J Q A]), ([P E J Q,N D J Q],[k A A B,k A A I,k A A L,k A G R,k D I K,k G B L,k A D Q]),
  ([N F L O,N I J R,N D J Q,N K M O,N Q R S,N I J T,P A B D,N K Q S,N D J M,N L O S,P Q S T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D Q B,k K Q R,k E B M,k G E M,k A S K,k D E F,k D F L,k I F T,k J E J,k J Q B,k K R R]), ([N I J R,N K M Q,N L O S,N D J M,N I J T,P Q S T,P J Q R,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k E L D,k K Q L,k E I I,k B G O,k D T T,k E D E,k E G T,k E D A,k E G Q,k E K G,k E L G,k E L S,k D D F,k D I K,k A A K,k K F B,k B K L,k B G M,k E I R,k A R M,k B Q D,k A A T,k E O R,k B I F,k B A A,k I M F,k K R B,k B A E,k F Q K,k K R S,k I M G,k D O F,k B K R,k E R I,k A T Q,k B F B,k E E B,k K R M,k D G E,k K R T,k G O G,k I J Q,k I Q O,k D E J,k F F L,k F G F,k G F T,k D M D,k I R D,k D I T,k D O M,k D O R,k D F Q,k G G I,k D M O,k G B E,k G L Q,k I Q A,k J Q A,k J Q B,k E F J,k G G G,k D F J,k I Q Q,k E G J,k K B D,k K B T,k J M D,k I A B,k E Q B]),
  ([P I J R,N D J M,P L O Q,P I L O,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K F K,k B G O,k D T T,k E D E,k A A K,k K F B,k B G M,k F M M,k I M E,k D E F,k B G Q,k F F Q,k B A A,k D M O,k D O F,k G G I,k F G F,k D F Q,k I R D]), ([N G L O,N L O S,N Q R S,N D J M,P Q S T,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B G G,k D K F,k D R E,k D T K,k E G J,k K Q R,k K F K,k K Q L,k B G O,k D T T,k E D E,k E G T,k E I E,k E G F,k E G Q,k E M E,k D I K,k A A K,k B G F,k G E O,k A S J,k K F B,k B G M,k F O T,k J G F,k E O R,k B I F,k A D K,k I M E,k I M F,k J I L,k A K L,k K R S,k I M G,k D I G,k B G Q,k I J O,k E E B,k G L E,k B A A,k D E F,k K S B,k K R M,k D O F,k E D Q,k F G F,k I R D,k D F Q,k G G I,k D M O,k F F S,k K S A,k K O L,k K R O,k E B K,k J O G]),
  ([P J Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q F,k K R A,k K R K,k B G O,k D T T,k E D E,k E G T,k D I K,k A A K,k E K G,k E L G,k E L S,k E M E,k K Q L,k K F K,k K S D,k B G M,k E I R,k A R M,k F O T,k A E E,k B I F,k E O R,k K F B,k K Q M,k F Q K,k J I L,k F F A,k K R S,k I M F,k I M G,k B F B,k D K K,k A T Q,k I J R,k D K D,k D Q K,k E E B,k B K R,k D G E,k D E Q,k E M I,k K S B,k K R M,k E R T,k F I G,k D I D,k K R T,k K S A,k G O R,k I J Q,k G O F,k J J F,k B F L,k D B Q,k I O I,k E G M,k F F L,k D F J,k D M I,k G M R]), ([N F Q R,N O R T,P F I K,P I K O,N Q R S,P F I L],[k A A A,k A A B,k A A G,k A A J,k J B B,k J D B,k E I A,k E I E,k E L S,k B I G,k K B M,k F Q I,k E E I]),
  ([N D J M,N J Q R,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K F K,k D L I,k E J I,k B G O,k D T T,k E D E,k E G T,k E I A,k E I E,k A A F,k B T I,k E K Q,k A A K,k K F B,k A L L,k A M B,k B G M,k F M L,k F Q B,k E I Q,k B T G,k B I F,k I M E,k I M F,k J Q T,k J R B,k D E F,k B A E,k E L L,k I M G,k B G Q,k D Q K,k B R F,k B S S,k F F O,k A T Q,k B A A,k J Q L,k I J L,k D K R,k D L D,k D M O,k D O F,k B L M,k B M J,k A S T,k G G I,k F G E,k K A M,k E L D,k A S S,k D F Q,k E E B,k F G L,k I M T,k I O F,k D D I,k J Q S,k J R A,k J T I,k E D L,k E L B,k K S F,k F A J,k J S A,k K B S,k J B G,k E E I]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q F,k K S E,k E D E,k D I K,k D L I,k E J I,k K S G,k G B M,k F J D,k I R I,k A E M,k D A O,k A K G,k E O J,k E Q F,k E K K]),
  ([N J Q R,P D J M,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k E J I,k D J S,k E D E,k D I K,k G B Q,k F J D,k I R I,k A E M,k D A O,k A K G,k E O J,k E Q F,k E K K]), ([P D J Q,P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k D T T,k E D E,k D D F,k D I K,k A A K,k D A E,k A R M,k A E F,k D A G,k E K I,k E L T,k A I K,k K S J,k G F E,k A M F,k E O R,k F O T,k B F B,k E T B,k A A R,k D A J,k D A O,k E J K,k F F L,k F J A,k F J E,k F J O,k G E S,k D M D,k J K D,k D B J,k D M F,k B E B,k J I K,k B M M,k E S I,k E S O,k E L D,k E F L,k F E O]),
  ([P D F G,P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S K,k E D E,k E I A,k A I I,k D D F,k D I K,k G E G,k G E S,k D A E,k A M A,k G M O,k K R S,k F J A,k G E T,k A B Q,k D A G,k D L J,k E D B,k E G R,k E L T,k A B O,k B E M,k I J T,k J I K,k D F A,k B E B,k E A E,k A G K,k D D T,k D J M,k D M F,k K A M,k F S O,k G A B,k F F L,k A B G,k G E Q,k D A J,k D E L,k D J J,k E O K,k E O M,k I J F,k E J D,k J I O,k B L K,k E R Q,k I J B,k J S S,k G D L,k E D R]), ([N D F I,P E G I,P G O Q,P D E F,N D M R,N G L O,P I O S,N K R S,N F K Q],[k A A B,k A A I,k A A L,k A A M,k D F S,k G A D,k J B Q,k D J E,k I A L,k G E O,k I I S,k D E R])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P E F I,P F G O,P G O Q,N J M R,P K Q R,P D E F],[k A A A,k A A B,k A A L,k D T T,k G E D,k F F M,k I O R,k J I O]), ([N I L O,P D E F,P G O Q,N D M R,N G L O,P I O S,N K R S,N F K Q,N E F I],[k A A B,k A A G,k A A L,k A A M,k D M R,k D G I,k G E T,k A J B,k K S M,k I M B,k D Q O]),
  ([P D J M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k K S K,k K S L,k B G O,k E I A,k D I K,k D A E,k A M A,k K R S,k D A O,k D F L,k B G M,k A E F,k A E M,k B T L,k D A G,k D L J,k E G R,k E K I,k E L T,k E O K,k E O M,k G F A,k B T O,k I J O,k K Q M,k A T Q,k D E F,k E G J,k D G E,k K A M,k A J B,k K S O,k D O F,k I M B,k I Q B,k D M O,k F G F,k B E A,k B L K,k E E T,k B L A,k J S S,k K A K,k E Q J,k I A Q,k K S Q,k I R D,k J K K,k D F Q,k I A M]), ([P I L O,N D J Q,P L O S,P D E F,P F G O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k B G O,k D T T,k E D E,k E I A,k A A F,k D D F,k D I K,k G E M,k A A K,k D A E,k D L K,k B G M,k E L K,k A E F,k D O T,k D A G,k D L J,k E G R,k E L T,k K E M,k F Q A,k A B L,k G F A,k J K L,k K A M,k G M S,k K S B,k B R R,k J I L,k A T Q,k D A O,k J K F,k D G E,k E Q A,k F B L,k J A M,k D F Q,k G G I,k D M O,k I O R,k F F S,k G F S,k B J I,k I A J,k I O T,k J O J,k D I I,k B K F,k E O F,k J Q D,k K A K,k G T T,k D O J,k I Q M,k G T J,k J J F,k J B R,k E L O,k D G K,k G L M]),
  ([P D F I,P I Q R,P L O S,P R S T,P F G O,N D J Q,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k K S S,k D T T,k E I A,k A A F,k D I K,k G E M,k G E T,k A A K,k D A E,k D O T,k A T J,k D M R,k E A F,k I M O,k G G I,k D A G,k E G R,k A T I,k F F Q,k F F S,k G F S,k K D A,k D G E,k G M S,k I O R,k D G K,k I O T,k D A O,k J K E,k G O I,k B K F,k E Q A,k E L O,k J Q D,k J J F,k K A K,k I Q M,k G T T]), ([P F K Q,P A B D,P R S T,P K Q S,P K Q R],[k A A B,k A A L,k A A M,k D I K,k A E F,k G F A,k A T Q,k D G E,k I A B,k I F I,k A E T,k E Q Q]),
  ([N G L O,P D E F,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K S I,k K S R,k B G O,k E D E,k E G T,k E I A,k E I B,k A A F,k E G F,k D I K,k A A K,k D A E,k K F K,k B G M,k F F L,k E L K,k B O Q,k A E F,k B I F,k B T L,k D A G,k E G R,k K F B,k D M F,k G F A,k B T O,k K S G,k I M F,k I M G,k G E S,k A T Q,k E G J,k F O T,k D Q K,k D A O,k D F L,k D F M,k D G E,k K A M,k J I L,k E O R,k G O G,k K S S,k B B A,k E E D,k D G M,k K D A,k K T A,k A S I,k B D Q,k E F A,k K S T,k A I T,k G A D,k A S S,k D J E,k G F T,k G E O,k I I S,k D E R]), ([P D E F,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K S I,k K S R,k K T B,k B G O,k E D E,k E G T,k A A F,k D D F,k A A K,k D A E,k K F K,k B G M,k F F L,k E L K,k B I F,k D A G,k E K I,k E L I,k E L T,k K F B,k K S G,k I M E,k I M G,k F O T,k B G Q,k B D F,k J I L,k B A A,k D M D,k D O F,k F G F,k I Q R,k I Q T,k I R A,k B E B,k B F L,k D F J,k K S B,k D M I,k F J G,k G G G,k J E L,k J J F,k J M T,k E G M,k B T D,k G M R,k E F L,k A M F,k J K D,k E T B]),
  ([P G L O,N D J R,P E G K,P L O S,N K R S,P L O Q,N E J Q],[k A A I,k J G D,k I J R,k G T L,k D E Q]), ([P I L O,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S R,k K T D,k B G O,k E D E,k E I A,k A A F,k D I K,k A A K,k D A E,k K F K,k D A J,k D E F,k D E J,k D E L,k B G M,k E I Q,k B T L,k D A G,k E D B,k E K I,k E L T,k K E M,k F M J,k F M M,k F M Q,k F M R,k F M T,k A Q T,k B T O,k K S G,k I J G,k F O A,k B G Q,k D K D,k B D F,k A Q O,k E O R,k B M I,k E E R,k A Q R,k E M I,k D F A,k K R S,k B J S,k I F Q,k D I D,k I J M,k I J Q,k I J S,k J O Q,k D T I,k E F A,k E B R,k D E S,k D T Q,k J K F,k K A M,k G G D,k E Q A,k I J B,k I A E,k B J I,k I A J,k I I T,k J O J,k D I I,k K T E,k E O F,k D I E,k G L O,k E L O,k J J F,k I J K,k G T M,k K A K,k F D E,k J Q D,k F S T,k G R A]),
  ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K S I,k K S R,k K T D,k K T F,k B G O,k E D E,k E G T,k E I A,k A A F,k D I K,k A A K,k D A E,k K F K,k D A J,k D E F,k D E L,k B G M,k E I Q,k B I F,k D A G,k E D B,k E K I,k F M J,k F M M,k F M Q,k F M R,k A Q T,k F M S,k K S G,k I J G,k F O A,k B G Q,k D K D,k A Q O,k E E B,k E E D,k E O R,k B M I,k B E B,k A Q R,k E M I,k D F A,k K A M,k K D A,k K R S,k I F Q,k D I E,k I J M,k D J M,k D T I,k E F A,k G A B,k G O S,k G E Q,k G G D,k E L O,k I J E,k I J B,k J J F,k B K A,k J K E,k I J K,k J O Q,k E Q A,k D T Q,k G T M,k I A J,k K A K,k D I I,k F D E,k J Q D,k F S T,k G R A]), ([N D J S,N E G L,N M S T,P Q R T,P D G L,P L Q S,P G L M],[k I D R,k I D Q,k D R G,k K E D]),
  ([P K Q R,P D G L,N D J M,N I J S,P A B D,P G L M,N I J T,P L O R,P M R T,P G O Q,N E I K,P E F L,P E F O,N K M R],[k A A A,k A A B,k A A I,k A A J,k A A L,k K T G,k B Q J,k D R O,k E I A,k E I B,k D I K,k E M G,k B T A,k J K S,k I J A,k I J B,k I J D,k B B S,k E D B,k D E R,k E D D,k G E O,k K A O,k J O B,k B T B,k E B S,k K T I,k E Q D,k J M E,k J T Q,k K D J,k G L D,k D R G]), ([N Q S T,N M Q S,P D G L,P A B D,P G L M,N I J Q],[k A A B,k A A L,k E L Q,k E J K,k D I K,k G O S,k E O S]),
  ([N J S T,P E F O,N E I K,P K R S,N I J Q,P L O R,P D G L,P A B D,P G L M,N I J S,P Q R T,P J M Q,P I K Q],[k A A A,k A A B,k A A L,k K T G,k K A A,k J M G,k E I A,k A A K,k K A B,k J K M,k K T K,k B O J,k B R G,k B O K,k K A R,k J J Q,k E D D,k I K K]), ([P F O R,P A B D,P G L Q,P D G L,P J M Q,N I J S,P L O R,P K R S,N I J Q,N D J S,N K M R,P E F O,N E I K],[k A A A,k A A B,k A A I,k A A J,k K T G,k I L E,k I K K,k A Q I,k B G O,k E I A,k B B S,k E M G,k I E B,k J J Q,k A Q Q,k B G M,k I J B,k A M G,k A Q O,k D I I,k J K S,k D F A,k I L J,k G M K,k K A B,k F D B,k J L E,k F S T,k G K O])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N D E F,N D J R,P L O S,N D J M,P L O T,P L O R,N G L O,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k K F K,k E D E,k E I A,k E I D,k A A F,k D A J,k D E F,k D E J,k D E L,k D I K,k A A K,k D E T,k G G K,k K D E,k E M I,k F M L,k F M O,k F M Q,k G E R,k B G Q,k D I E,k A Q O,k A Q R,k D F A,k I F Q,k A S O,k D J M,k D T I,k D T R,k G A B,k I A F,k G G D,k E L R,k J K O,k K B F,k K T J,k B O T,k D R Q,k K B R,k D T M,k G L K,k K T L,k E Q D,k I D R,k K T M,k E D D,k K A O,k K A R,k I B R,k J O I,k E B S,k K T K,k I J J,k J K M]), ([P O R S,P M Q T,N D J S,N L M S,N E F L,P F G L,N K M Q,N I J T,N F J S,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k J D Q,k B G O,k E D E,k E I A,k G E S,k A A K,k E M G,k D G K,k B G M,k J D D,k B A R,k K A B,k K A O,k D A O,k D F L,k D G G,k J L E,k B I S,k I D S,k J O B,k I D D,k B I R,k D I I,k I Q M,k E O B,k E G R,k G K R,k K E D,k D Q E]),
  ([N K M Q,N K M R,P E G I,N D J M,P D E F,N G L O,N D J S,N L M S,N I J T,N F J S,P L O R,N I J S,P L O T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k E D E,k E I A,k G E M,k A A K,k D G D,k E M G,k K F B,k B G M,k F F L,k K A B,k K B A,k K D E,k G F A,k D M F,k J L E,k A T Q,k G E S,k K T Q,k D G E,k D F L,k E G S,k I D G,k B G L,k I T E,k I O T,k I Q G,k G F T,k G F S,k F D B,k I K E,k D M O,k F T E,k D E R,k G G I,k G E O,k F S L,k D D M]), ([P G O R,P K M Q,P F G O,P E G I,P K R S,N F K R,P A B D,P D E F,N D J M,N K M R],[k A A A,k A A B,k A A I,k A A L,k A A M,k I T E,k E D E,k D I K,k A A K,k D G J,k F G L,k A J B,k G O F,k D J A,k I K E,k D O F,k E O R,k E O S,k D E R,k I S R,k F I E,k G E O,k E Q T,k J J Q,k D B D,k I R M,k G A D,k F K K]),
  ([P G L M,N I J T,P L O R,P E G I,P D E F,N D J M,N I J S,N G L O,N D J S,N F J S,P L O T,N D J R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k E D E,k E I A,k A A K,k D G D,k D L L,k F F L,k K D E,k G F A,k B A L,k D M F,k A T Q,k G E S,k J A I,k J D E,k D G E,k D A O,k D F L,k E L R,k I D G,k J K O,k K T R,k J K M,k K T S,k E G S,k K A R,k K D S,k I D F,k I R F]), ([P O R S,N G L M,N D J S,P F L M,N I J T,N F J S,P L O R],[k A A A,k A A B,k A A L,k A A M,k J D Q,k E I A,k A A K,k D G K,k K A O,k I D I,k J O B,k E G E]),
  ([N I J T,N I J S,N I L O,N D J R,N D J M,N D J S,N F J S,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k K F K,k B G O,k E D E,k E G T,k E I A,k A A F,k A A K,k D G D,k K F B,k B G M,k B I G,k B I F,k G F A,k I M F,k B I K,k I M G,k A T Q,k D K D,k D Q K,k E D K,k E E A,k E E B,k E E D,k D G E,k K D E,k K T O,k I A A,k I D G,k F F L,k G E M,k K T T,k B B A,k D M F,k D O T,k D R B,k G E S,k L A A,k G E O,k D F L,k E G S,k D E R,k I K E,k G F T,k A S S,k I T E,k A T L,k J K O,k A T I,k E G D,k D G K,k I A D]), ([P J S T,N D J R,N I L O,N D J M,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k K F K,k B G O,k D K G,k D T T,k E D E,k E G T,k E I A,k A A F,k D I K,k A A K,k K F B,k B G M,k F Q D,k B J O,k E I Q,k B I F,k I M E,k I M F,k B A E,k I M G,k B G Q,k D K D,k D Q K,k A T Q,k E E A,k E E B,k E E D,k B A A,k D G E,k K D E,k K T O,k D O F,k F F L,k F G K,k D M F,k G E S,k D A O,k E Q D,k I D G,k L A B,k E M R,k F F S,k F I G,k D I I,k D M T,k D E R,k I D S,k A S S,k K A O,k G F T,k E G S,k I K E]),
  ([N D J S,N D J R,N I L O,N D J M,N G L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K F K,k L A D,k B G O,k D K G,k E D E,k D I K,k A A K,k K F B,k B G M,k I F L,k A E F,k I M F,k I F K,k D K D,k B A M,k I D L,k D G S,k L A B,k A J L]), ([N F J S,P G O R,P D E F,P L O T,P F G O,N D J M,N J S T,N D J R],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k K F K,k J E B,k G T S,k B G O,k E D E,k E I A,k A A F,k D D F,k G E M,k A A K,k K F B,k D G K,k D A O,k B G M,k J D D,k D J B,k D O T,k I S I,k A A T,k I A D,k E L R,k E R K,k J K O,k K B F,k B M T,k J M K,k B O A,k I R S,k K B G,k G B E,k J D J,k D M O]),
  ([N K M R,N I J S,P L O R,N J S T,P L O T,P G O R,P E G I,N D J M,P F J S,P D E F,P F G O,P A B D],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k I T E,k E I J,k B G O,k E I A,k B G L,k D I K,k A A K,k E M G,k D E T,k K F B,k G F T,k B K L,k B G M,k K B F,k G E R,k A T S,k I Q G,k I S I,k B A E,k J M K,k A Q O,k D O F,k B M T,k A T Q,k I R S,k D F A,k I F D,k B O A,k D G E,k D I T,k G F S,k K B G,k E R A,k D M O,k D B G,k F K L,k G A D,k D B E,k I I S,k I L F,k F L E,k K B R,k K A A,k K A B,k G B T,k G M K,k E Q O,k E O S,k J S F]), ([N I J S,P G O R,P L O T,P L O R,N J S T,N D J R,P E G I,N D J M,P D E F,P F G O,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k J M I,k L A F,k B G O,k E I A,k A A F,k G E M,k A A K,k L A G,k B G M,k B I G,k D O T,k I A G,k J K O,k D I I,k E L R,k A E D,k I A D,k G G Q,k D G K,k A T I]),
  ([P G O R,P A B D,N K M O,P D E F,P L O R,N J S T,P L O T,N D J M,N I M O,P E G I,N D J R,P F G O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k L A F,k L A I,k E I G,k B G O,k D J S,k D K G,k D T T,k E D E,k E I A,k B G L,k D I K,k A A K,k E M G,k D E T,k K F B,k B K L,k B G M,k G D R,k E M Q,k F F R,k F I F,k I L T,k G E R,k B A A,k I Q G,k I S I,k B A E,k D I I,k D M T,k D E R,k A I E,k A Q O,k D O F,k A T Q,k I A G,k A S S,k D F A,k D G E,k I L F,k K B F,k G F T,k D I T,k I I S,k E R A,k F L E,k D B G,k K B R,k K A A,k K A B,k G B T,k G M K,k E Q O,k E O S,k J S F]), ([P I J S,N J S T,P L O T,P I O Q,N D J M,P D E F,P L O R,N F J Q,N I M O,N G O R,P E G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k D T T,k E D E,k E I A,k B R M,k A A K,k E G S,k E M G,k K F B,k B G M,k F F R,k F A L,k I R E,k K A O,k D M O,k D M T,k D D O,k D G E,k F K L,k I R B,k A S S,k D F S,k K A B,k F G M,k I Q K,k K A A,k E G R,k K B R,k I I S,k F L E]),
  ([N Q R T,N E F K,P E G O,P L O T],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k E I A,k E G R,k D I K,k E M G,k K B R,k I I S,k A E F,k F L E,k G F A,k D G E,k A T Q]), ([P F K M,N K M T,N D J M,P L O Q,N J S T,P E G O,P L O T,P L O R,N D J Q,P D E F],[k A A A,k A A B,k A A L,k A A M,k K F K,k G F T,k E I K,k E I A,k E I B,k G E M,k K F B,k L A L,k B K L,k K D J,k B A E,k D Q E,k A T Q,k K K T,k D G E,k K A A,k G O F,k K A B])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D J R,N D J M,N I L O,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k L A D,k L A E,k B G O,k E D E,k E G T,k E I A,k E I B,k A A F,k E G F,k D I K,k A A K,k K F B,k A L O,k B G M,k B F J,k B I G,k B G A,k B J O,k B I F,k I M E,k I M F,k B I K,k I M G,k B G Q,k B D L,k D K D,k D Q K,k E E A,k E E B,k E E D,k B A A,k E E Q,k K T O,k D O F,k F F L,k G E M,k D M F,k D O T,k G E S,k D A O,k D F L,k L A J,k B G J,k E G S,k E G O,k K A O,k K A R,k B I S,k B L O,k B J K,k E O S,k F G G,k L A K,k J K O,k J M E,k J M M,k K D G,k D R L,k L A M,k I T F,k D G K,k G O I,k E L Q,k J K M,k E B D,k I Q M,k E G R,k K A A,k K D J,k G L G,k D Q E]), ([N A B D,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E D E,k D A J,k D A O,k F F L,k G E S,k D M F]),
  ([P E F I,N J S T,N G L O,P L O T,N D J M,P D E F],[k A A A,k A A B,k A A L,k K T G,k L A Q,k D T T,k D I K,k F F Q,k F F R,k E J L,k J M I,k E Q A,k L A O]), ([P D J R,P K R S,P A B D],[k A A B,k A A L,k A L M,k D I K,k I B O,k E Q A,k B L S]),
  ([N J S T,N D J M,P D E F,P L O T,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k L A Q,k L A R,k B G O,k E D E,k E I A,k E I F,k A A F,k E G F,k A A K,k K F B,k B G M,k K D E,k B O S,k E I Q,k I M E,k D M O,k L A S,k B A E,k B G Q,k A S T,k G G I,k L A O,k A T Q,k B A A,k A S S,k D F Q,k J M I,k D O F,k G F T,k I M T,k I R D,k J D S,k D D I,k A O O,k F G G,k F A K,k J S B]), ([P F I L,N K M O,N G L O,P D E F,N F J M,P I L O,N F J S,N F J R],[k A A A,k A A B,k A A J,k K T G,k I O F,k I O J,k J D K,k J A M,k E I D,k E G F,k A T S,k E G J,k B G E,k I R D,k D O F,k E G K,k F G I,k K A F,k J T J]),
  ([P F K M,N D J M,P L O T,P D E F,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k K F K,k G F T,k L A Q,k L A T,k B G O,k D T T,k E D E,k E G T,k E I A,k E I B,k E I E,k A A F,k E G F,k D I K,k G E M,k A A K,k E M G,k K F B,k B O L,k B G M,k F Q D,k B A Q,k E L K,k B O Q,k A E F,k E Q D,k A T S,k I M F,k B O M,k E Q B,k B A D,k D O F,k D Q K,k I D B,k L A D,k A T Q,k F G K,k D D I,k D G E,k F K T,k G T T,k I D D,k L B A,k B O O,k D F Q,k G G I,k D M O,k E T M,k E T O,k G F S,k J L R,k E O T,k G O F,k G O G,k K T R,k D O L,k D Q A,k E G G,k I O S,k I Q A,k K A J,k J K S,k J Q B,k D O Q,k K D A,k I D F]), ([N L O R,N I J T,P M O R,N F K Q,N I J S,N F K M,N D J Q,N G L O,P L O T,N E F L],[k A A J,k A A L,k A A M,k K T G,k B G E,k E G I,k D Q A,k E G F,k A A K,k E G K,k G O J,k I Q O,k D G L,k B I O,k J K M,k J B O,k K E I,k J O I]),
  ([N D J M,P L O T,N G L O,P Q R T,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L A T,k L B B,k B G O,k D T T,k E D E,k A A F,k D I K,k G E M,k A A K,k D A I,k B O L,k D G F,k B G M,k F F L,k F Q D,k E L K,k A S S,k E Q B,k A J B,k D M F,k A S T,k L A D,k D O F,k G E S,k D M O,k F G K,k D F L,k D F M,k F F O,k F F S,k J D I,k J I L,k J L R,k D O J,k E B A,k E O T,k G L S,k L B D,k J K T,k E G S,k B G K,k I T J,k I O R,k J K S]), ([P I L O,N J M T,P L O T,P I O Q,P A B D,P L O Q,P D G I,P D E F,P B D M,P Q R T,N J M S,N J M Q,N I J O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k J L J,k B G S,k B G T,k J I G,k D K G,k D T T,k E D E,k E I A,k D I K,k B G M,k J R J,k J R Q,k J S Q,k E M K,k F F M,k F J A,k K D E,k A E F,k E Q I,k E Q L,k D I I,k D M O,k D F J,k G Q M,k G Q Q,k I E T,k I F B,k D O F,k J L R,k J M I,k B J J,k G Q E,k E O T,k E Q D,k D O D,k I R A,k I R D,k D F Q,k G M T,k G O B,k I D A,k J J D,k D O A,k J M R,k E G G,k J S R,k J K J]),
  ([P F I L,P L O T,P D E F,N G L O,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B E,k E D E,k E I A,k E I B,k A R R,k E G F,k D I K,k G E T,k D A I,k K D E,k G E S,k A E F,k A E M,k E O J,k E O L,k E O M,k D F S,k A E B,k A I J,k G F A,k K L F,k D I E,k G F E,k A T Q,k K D J,k B F F,k D G E,k E F D,k A J B,k F O S,k D O F,k I M B,k A K K,k B E A,k E E E,k E E Q,k I Q D,k I Q J,k L B F,k B K S,k J R F,k E R S,k D Q O,k E E A,k E E B,k K B A,k G A D,k K D G,k K D I,k E Q I,k D J E,k E E S,k E E T,k G Q E,k G E O,k I T K,k J B E,k I T A,k D B S,k G Q F,k B L B,k J R S,k K A O,k E Q L,k E G S,k I E R,k I K E]), ([P L O T,P Q R T,N G L O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B E,k L B G,k D R M,k D T T,k E D E,k E I A,k A A F,k E G F,k D I K,k G E M,k A A K,k D F Q,k F F L,k K D E,k E L K,k A E M,k E O J,k E O L,k E O M,k A O E,k A F R,k A I G,k D M F,k E Q E,k G F D,k G E S,k G K D,k B E A,k D F L,k E E Q,k L B F,k D M R,k D R R,k F F M,k F F T,k J J I,k J J J,k K A O,k I R M,k E G S]),
  ([N F I K,P G O Q,P F G O,P L O R,P D E F,P A B D,P F L O,P I L O,P L O Q,P M O R],[k A A A,k A A B,k A A J,k A A L,k K T G,k I O R,k B G O,k D T T,k E I A,k B S J,k D I K,k A A K,k E M G,k B G M,k D M O,k F F M,k F F O,k F F R,k J I K,k J I L,k J J A,k J K S,k E O J,k E O R,k I T L,k G F S,k K O L,k I O T,k K A B,k J L E]), ([P M Q R,P F I K,P I L O,P L O R,P A B D,P L O Q,P E G I,P D E M],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k J I G,k E D E,k D D F,k D I K,k A A K,k E M G,k A A T,k A E E,k F I S,k A B F,k I K B,k J J A,k E O R,k F B J,k I R D,k D F Q,k G G I,k G M T,k E O L,k J J D,k J R F]),
  ([P F I K,P L O R,P I L O,P D E F,P A B D,P L O Q,P E G I],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k E I A,k D I K,k A A K,k E M G,k A E F,k A S T,k G F A,k A S S,k A T Q,k D G E,k A J B,k A J R,k D O F,k A G A,k L B K,k K A B,k E S D,k F G L,k F K K,k I R B,k D D I,k D D A,k A O O,k J B D,k F A I]), ([P L O R,N G Q R,P D E F,P F G O,P A B D,P L O Q,P E G I,N L O T],[k A A A,k A A B,k A A G,k A A I,k A A L,k K T G,k B S A,k B G O,k D T T,k A A F,k D I K,k G E M,k B G M,k E I S,k E L M,k A D Q,k D Q D,k F E J,k A Q O,k D F A,k A G K,k I F R,k E E D,k L B L,k D M O,k L B J,k F F R,k B G K,k J K T,k E G S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P D J Q,N D J M,P F L O,N F I R,N G L O,P L R S,N I J Q,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A Q,k E I D,k A A F,k D I K,k A A K,k E L K,k E O S,k E O T,k J I L,k J J R,k J J S,k K A F,k E G J,k A T K,k J T J,k D G L,k G I S]), ([P K M Q,P I K Q,N I J T,P O R T,P F L R,P L R S,N K M O,N D J Q,P D E F,N I J S],[k A A L,k K O L,k A A K,k B B D,k J B O,k J K M,k E B A,k J O I,k K E I]),
  ([N F I K,P Q R T,N G L O,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B I,k A S Q,k B G O,k D T T,k E D E,k E I B,k E I D,k A A F,k E G F,k D I K,k G E M,k A A K,k D A I,k D R F,k D T L,k J G R,k A T R,k I M B,k B G M,k J G Q,k E L K,k B O Q,k D Q D,k A T Q,k A Q E,k E E D,k D M O,k A S J,k I O S,k D G E,k F F M,k F F O,k F F Q,k F F R,k L B M,k J O G,k J I K,k J I L,k E J L,k B G E,k E G I,k E O J,k E Q A,k E G K,k G F S,k G T I,k I Q A,k L B O,k J L E,k G O G,k G O J,k D G L,k L B Q,k E B D,k K A I,k G F T,k J Q B,k D O L,k D O Q,k K B B,k K D D,k J M J,k I D F,k E Q D]), ([N D J Q,P E G O,P A B D,P O R T,N I J R,P L R S,P L O Q,P I O Q,P F I K,P I L O,P D E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k J I G,k E I E,k D I K,k G E D,k A A K,k E M G,k B Q B,k A E F,k G O D,k D O F,k G L R,k I R D,k D F Q,k D M S,k F K Q,k G G I,k G M T,k G O B,k A E M,k E O L,k E O M,k J K I,k D O A,k J R F,k J S R,k B I B,k B J J,k J M S,k J R R,k D O D,k E Q L,k I E O]),
  ([N F M Q,N E F I,P L R S,N J Q S,P L O Q,P I L O],[k A A A,k A A B,k A A G,k I R K,k E D E,k D M S,k I R I,k J J S]), ([P D F I,P D M Q,P A B D,P L R S,P F I K],[k A A A,k A A B,k A A L,k E I D,k D I K,k A A K,k F K K,k G G I,k K A I,k A E M,k E Q G]),
  ([P M Q S,P E M Q,P D E F,P F M Q,N J Q S],[k A A B,k A A L,k A A M,k F G T,k B M Q,k D I K,k I L R,k A E F,k A O J,k D O F,k A J B,k A J D]), ([P Q R T,P D E F,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L A Q,k L B I,k L B R,k B G O,k E D E,k E I D,k A A F,k E G F,k D I K,k G E M,k A A K,k D R F,k D T L,k J G R,k G E D,k E I S,k E L K,k A D Q,k A E E,k A E F,k D Q D,k G E O,k B F G,k F Q Q,k F E J,k F F A,k A S J,k D E O,k D E R,k E F D,k A Q O,k A T Q,k L B M,k D F A,k D G E,k B G E,k E G I,k J F I,k A G K,k A J B,k E G K,k E J L,k I F R,k D O F,k I Q E,k B E A,k B E D,k E E A,k F G E,k F G J,k E E Q,k E F B,k L B S,k A E R,k A J I,k E O S,k L B T,k A K G,k L D A,k D F Q,k D G A,k I R D,k J B F,k A O O,k B L O,k A Q B,k L D B,k K A I,k B K S,k F G B,k L B A,k I F D,k E Q O,k J S G,k K D B,k I S M,k E E G]),
  ([N F I K,P F G O,P D E F,P A B D,P L O R,P L O Q,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k B G O,k D T T,k E I A,k A A F,k B T L,k E G R,k G E M,k D F O,k E M G,k B G M,k B T K,k I O R,k A F R,k D M O,k E L M,k G E Q,k F F R,k J K S,k K B R,k D Q D,k D R T,k L B J]), ([N E G I,P J K Q,N Q R T,N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k K E T,k B G O,k E I A,k D E O,k A A K,k E M G,k B G M,k G E O,k D Q K,k D R F,k F Q E,k K B R,k K B G,k J R F,k B O D]),
  ([P D E F,N G L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L A Q,k L D D,k E D E,k E I A,k E G F,k D I K,k A A K,k E M G,k B T L,k E G R,k F F L,k A E F,k B T K,k D M F,k G F A,k E G I,k G E S,k A T Q,k D F L,k D G E,k L D E,k A J B,k A S T,k I M B,k I Q B,k A S S,k L D F,k L B L,k E E D,k K B R,k L B B,k J R F,k E O L]), ([N G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L A Q,k L D G,k B G O,k E D E,k E I A,k E I B,k D I K,k A A K,k E M G,k D E F,k D E L,k B G M,k A D R,k F M J,k F M M,k F M R,k G E R,k E J L,k D K D,k A Q O,k E Q A,k E M I,k D F A,k D I E,k A G K,k I F Q,k D J M,k D T J,k D T K,k D T L,k G A B,k K D E,k K T O,k G E Q,k A M D,k E O J,k E O L,k F S Q,k J I Q,k E J B,k J J I,k J J J,k D J J,k E R O,k K A O,k K A Q,k E D D,k D T M,k I K K,k G L D,k G D I,k J R F,k E D O]),
  ([P L O R,N K Q R,N G K R,N D J Q,N I J S,P I L O,P E F O,N E J R],[k A A I,k K T G,k L D I,k J K T,k I L O,k J F G,k E D D,k D E Q,k I K I,k G M B]), ([P M Q S,P L O Q,P D G K,N D J S,P D F G,P L O T,N K Q R,P I M Q,N I J T,N I J S],[k A A A,k A A B,k A A L,k L D I,k I E E,k J Q B,k E I A,k A A K,k K D A,k J K M,k I D M,k J E L,k D T E,k G F Q]),
  ([P L O Q,P L R S,P E F G,P O R T,N D J Q,N D J S,P L O T,N K Q R,N B D G,N G I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k K R S,k E D E,k E I A,k E I B,k E I D,k A A F,k A A K,k F O E,k G O T,k J E J,k I J M,k I J R,k F M L,k F M O,k F M Q,k B O Q,k E L K,k D F J,k D I F,k B I L,k J E M,k D E Q,k J I L,k D I D,k G O R,k L D K,k B F L,k J G G,k K A I,k G M D,k G O Q,k D R J,k D Q S,k K E I,k G M B,k J O I,k J G B]), ([N K Q R,P B F I,P E F L,P A B D,P E F R,P L O T,P E F G,P E F O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G O,k D T T,k E D E,k E I A,k E I D,k E I F,k A A F,k D I K,k A A K,k F O F,k B G M,k G A E,k F M J,k F M K,k F M L,k F M M,k F M O,k F M Q,k K D E,k E L K,k F M R,k A R S,k D F J,k G E R,k E J E,k E J L,k J I L,k D K D,k E D O,k B D F,k A Q O,k E O O,k E M I,k D F A,k G J M,k D I D,k B E B,k J L J,k J L R,k J M I,k E O M,k E O T,k E Q D,k G G F,k K F K,k I B Q,k I B S,k I D O,k J G K,k L D J,k B R K,k B R S,k B S B,k E L R,k B S F,k J K O,k L D L,k A R G,k B R O,k B R Q,k E B M,k D F E,k B Q A,k J O R,k I I E,k I I J,k J E D,k I G T,k F B S,k A G I,k F T D,k E O D,k D I I,k I E A,k B R I,k B T M,k F R T,k K A L,k F I Q,k F L S,k I L S,k K K A,k F S I,k G A B,k D B J])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D E F,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G O,k E D E,k A A F,k D A J,k D E F,k D E J,k D E L,k D E M,k D I K,k A A K,k D A I,k B G M,k E L K,k F M J,k F M K,k F M L,k F M O,k F O F,k A D R,k F M R,k E J E,k J I L,k A R R,k D F J,k G E R,k E O O,k D F Q,k A Q O,k G J M,k D F A,k B E B,k E E Q,k J L J,k E O M,k G G I,k K F K,k D J O,k L D M,k J K S,k B J B,k J E I,k B R Q,k E B M,k I G Q,k I I E,k I I J,k G G D,k F B S,k G A B,k F T D,k D B J,k F S I]), ([N J M T,P O Q T,P K O Q,P I L O,P L O T],[k A A A,k A A B,k A A G,k A A L,k A A M,k L D I,k J S L,k J L J,k E D E,k D I K,k F J A,k A E F,k D F J,k I M S,k A J B,k A J D]),
  ([N F G L,P A B D,P F G M,P L O T,P L R S,P I L O,N D J M,N E F G],[k A A A,k A A B,k A A G,k A A L,k A A M,k L D I,k D M G,k B G O,k E D E,k A R S,k D I K,k A A K,k D F J,k B G M,k F J F,k F J G,k B D F,k J M I,k D M D,k E Q D,k G G G,k I B T,k J F R,k J I E,k J O B]), ([P A B D,P E L O,P L R S,P O R S,P K O R,N F K O,P D E F,P O Q T,P O R T,P L O T,N K M O,P F G M,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D I,k B B A,k E D E,k E I A,k B Q O,k E K T,k D I K,k D G G,k D G M,k F F L,k B A S,k L D Q,k A J B,k E O M,k D O F,k A J F,k L D R,k I M S,k I O E,k I O I,k J E E,k J T O,k F B S,k A J Q,k G F T,k E Q D,k F G K,k F T A,k D I T,k I G J,k I E J,k J D G,k E R B,k G B I,k A Q G,k D B I,k A Q F]),
  ([N D J M,N A B D,P A E F,P D I K,P L O T],[k A A B,k A A L,k A A M,k L D I,k K M J,k G F G,k A A K,k D A Q,k J G M,k G G I,k F D M,k D M O,k F S G]), ([N L O Q,P K Q R,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B R O,k B R Q,k L D O,k B G O,k E D E,k E I A,k A A F,k B Q M,k B R M,k D S M,k E K B,k E K J,k D D F,k D I K,k A A K,k B S E,k B T J,k B G M,k F F L,k E L K,k B Q O,k E M B,k F Q J,k A E E,k B S F,k F R I,k L D Q,k B D F,k F F B,k K E T,k D M D,k A T Q,k F Q M,k D G E,k B F L,k F L A,k D M I,k L D S,k A A R,k D A K,k D A M,k D A O,k D A Q,k F I F,k G I G,k F K G,k F K S,k J K R,k J R E,k D D G,k D B K,k G G M,k L D T,k E S O,k K B G,k F D L,k F E S,k F S G,k D M O]),
  ([P K Q R,P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k L D I,k L E A,k E D E,k D I K,k A A K,k D A I,k A E F,k G F A,k A T Q,k D G E,k F L E,k I R G,k D F J,k F J F,k F J I,k J K S,k J E I]), ([P J M Q,P G L R,N G J Q,P M O R,P A E F,P L O T,P D F I,P D J M],[k A A B,k A A J,k A A L,k K T G,k L D I,k A M A,k D D F,k E M G,k E S J,k E S S,k J F D,k B R S,k B S B,k B S F,k K E I,k J F Q,k E T A]),
  ([N F G L,P D J M,P L O T,P D E F,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L D I,k B G O,k D T T,k E D E,k E I D,k E I F,k A R R,k A R S,k A A F,k A L K,k D D F,k D I K,k G E M,k A A K,k D F J,k B G M,k A R M,k F F L,k B O T,k B O S,k D F Q,k J G J,k E L K,k A F O,k E S B,k F J A,k F J D,k F J I,k A S R,k B D F,k F J R,k D D G,k D M G,k D Q E,k B J T,k E S G,k E D O,k D D B,k D M D,k D Q R,k F J Q,k E I T,k A J B,k F K D,k B E B,k D O F,k E F M,k J L J,k J L R,k E O M,k F A B,k F I J,k F I K,k D A S,k L E D,k I Q F,k I Q I,k J E K,k J I J,k J G O,k D M O,k B B L,k F S G,k G G R,k F D Q]), ([P D J M,P L O T,N K Q R,P D E F],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k L D I,k L E E,k E I A,k E I D,k E I F,k D I K,k F K G,k J E E,k K D E,k B O S,k A E F,k A E M,k D A O,k G F A,k I F J,k E O J,k E O L,k E O M,k L A S,k A T Q,k I O A,k B L J,k D L L,k D G E,k J R J,k J R Q,k E O Q,k A J B,k E Q I,k E Q L,k D L E,k D O F,k I M S,k I E Q,k G Q E,k I E K,k J A J,k I R A,k B A O,k B R S,k B R O,k B R Q,k E Q D,k B S F,k B Q A,k J S L,k E B F,k K A L,k F G R,k J T B,k D O Q,k B R I,k I D F]),
  ([N L O Q,P F G L,P L O T,N K Q R,P D E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L D I,k B R O,k B R Q,k L E F,k E I D,k E I F,k A A F,k B R M,k D S M,k E K B,k E K J,k D I K,k G E S,k A A K,k B T J,k K F K,k B Q A,k E L K,k B R S,k E M B,k A E E,k D A O,k D F K,k K F B,k F R I,k B S F,k F F B,k I O E,k I O I,k A T Q,k J T R,k G F T,k D G E,k E Q D,k D O Q,k I D F,k B R I,k F R T,k K A L,k F L A,k D O L,k L D S]), ([P F G L,P L O T,P D E F,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L D I,k L E F,k L E G,k B G O,k D K G,k E D E,k E G T,k E I A,k E I D,k A A F,k D I K,k G E S,k A A K,k K F K,k I R A,k B G M,k K D E,k E L K,k A E E,k A E F,k D A O,k B I F,k K F B,k A F G,k G B O,k G F A,k L A S,k I M E,k I M G,k I O E,k A F F,k A J J,k I O A,k D L L,k B G Q,k A E O,k E O S,k E O T,k B A A,k J S D,k D O F,k E Q O,k F G J,k I F D,k J A J,k J D F,k B R S,k E E A,k B S D,k B S F,k J L R,k J T J,k E M M,k K A F,k D I I,k F L Q]),
  ([P K M Q,P A B J,P M O R,N D J M,N E F L,P L O T,P D F G,P F G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k F K I,k E D E,k G G F,k D E J,k D D F,k D I K,k G E G,k G E S,k A A K,k E M G,k F J D,k F J F,k F J G,k B E F,k A F O,k F F L,k B B T,k J K M,k J M T,k B E B,k D M G,k D Q R,k J G T,k J L R,k G M R,k F I K,k A E R,k E S S,k A E Q,k J F D,k B R S,k B S B,k B S F,k K E I,k J F Q,k E R M]), ([P L O T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L D O,k L E B,k B G O,k D T T,k E D E,k E I F,k A A F,k A A K,k G E M,k L E F,k L E I,k B G M,k F F L,k B O S,k E L K,k A R R,k A R S,k D F J,k D D G,k D F Q,k B D F,k J G J,k F J D,k F J G,k G G I,k D M D,k B J T,k J I L,k D M O,k F K D,k G G G,k F J Q,k F S M,k B F L,k E F M,k E F E,k B E B,k D M I,k L E J,k B F O,k J E L,k J F G,k B R Q,k D S M,k B R S,k J O D,k B S F,k L D R,k D A M,k L D T,k G G M]),
  ([N L O Q,P K O Q,P G L R,P B D K,P D E L,P B E G,P E G K,P A B J,P I K O,N I J S,P M O R,P J M O,N I J T],[k A A J,k K T G,k B J D,k J K Q,k B R M,k E M A,k E M B,k J O I,k J K R,k J R I,k E R M,k G D B,k G D F,k G T A,k J G B,k D S S]), ([N D J M,P F L O,P I L O,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K M J,k B G O,k D T T,k E D E,k A A F,k A A O,k D A J,k D A K,k D A M,k A L J,k D D F,k A A K,k D A O,k D A Q,k D A S,k E M G,k B G M,k E L K,k F F L,k G E O,k A L I,k F J D,k F J F,k F J G,k G E S,k G G I,k G I S,k D B D,k D B A,k J I L,k D D G,k D M G,k D M O,k B F M,k D Q S,k E F E,k G J F,k F S G,k F S M,k E F M,k E R G,k G B D,k G G R,k L E L,k G O J,k J E L,k E S S,k F E B,k G D A,k J I T,k E F O,k E F Q,k J R I,k K E I,k E R M])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N J Q S,P K O Q,N A B D,N D M O,P I L R,P K R S,P J K O,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J R G,k B G O,k E D E,k D A J,k A A K,k D A O,k D A Q,k D A S,k B G M,k F F L,k G E M,k F J D,k F J I,k G E S,k J J Q,k J J S,k E D K,k D D G,k D Q F,k F K O,k G Q S,k D M O,k F D O,k F S G]), ([P L O Q,N A B D,P F L O,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E M,k B G O,k E D E,k E I B,k F Q I,k A A F,k D A J,k D A M,k D D F,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k E M G,k B G M,k B O Q,k E L K,k F F L,k A B Q,k F J A,k F J D,k F K F,k F K R,k A J B,k G I J,k G O J,k B D F,k E S G,k J I K,k D B J,k D D G,k D M G,k D B K,k D O F,k E S S,k D M D,k E I T,k E S J,k E T T,k J I S,k J J A,k F E Q,k E L F,k E M B,k E S L,k E T E,k I S F,k I S G,k B E E,k E G A,k L E O,k E T A,k E L E,k K E I,k F E R,k D S Q,k E F Q,k D M O,k J I M,k F S G,k G G M,k F D K]),
  ([P B D I,P K O R,N A B D,P D I K,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L E K,k E D E,k E I B,k A D O,k D A J,k D D F,k A A K,k D A O,k D A R,k D A S,k D A I,k G E Q,k F F L,k G E M,k F D K,k F D L,k F J I,k G E S,k A J B,k D R T,k D Q D,k K A Q,k D D G,k D O F,k G I J,k L E M,k L E Q,k A B Q,k B R L,k A B O,k E M B,k F F E,k J R E,k K A J,k D B M,k E S O,k F A A,k E S J,k A B G,k K B J,k E A Q,k E D O,k E R O,k G D G]), ([P K O R,P D I K,N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E K,k L E R,k E D E,k D A J,k D A L,k D D F,k G F G,k A A K,k A A R,k D A O,k D A Q,k D A R,k D A S,k F F L,k G E M,k G E Q,k F J I,k G E S,k G E T,k A J B,k D Q D,k D R T,k D D G,k D B K,k D O F,k G I J,k L E M,k L E Q,k F S G,k B R M,k D M O,k E M B,k F E R,k F E S,k J R E,k K A J,k E S O,k F A A,k E S J,k K B J,k I Q I,k E D O]),
  ([P D I K,N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E S,k E D E,k E I D,k A A F,k D A J,k D A L,k A L J,k D D F,k G F G,k A A K,k D A O,k D A Q,k E L J,k B O R,k E L K,k F F L,k G E M,k G E Q,k F J A,k F J I,k G E S,k G F L,k D Q A,k D R R,k E D K,k D D G,k B D F,k L E M,k D M D,k A B Q,k E S G,k E I T,k E T E,k G K G,k G K I,k E F M,k D M O,k F D O,k F S G]), ([N A B D,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L E K,k L E T,k B G O,k D T T,k E D E,k A A F,k D A J,k D A L,k A L J,k D A T,k D D F,k A A K,k D A O,k D A R,k D A S,k B G M,k E L K,k F F L,k G E M,k G E Q,k F J A,k F J F,k F J I,k G E S,k G F L,k A I S,k D Q D,k D R T,k D D G,k D M G,k B D F,k D M O,k G G R,k G I J,k L E M,k L E Q,k D M D,k F S M,k A B Q,k A E M,k E S G,k B R M,k A E L,k E I T,k E M B,k E T E,k J K R,k G K G,k B F T,k E F M,k B D R,k E G A,k J I J,k J K Q,k B E E,k A F J,k E M A,k L E O,k E R M]),
  ([N E F G,N K O Q,N I J M,N J M S,N I O R,P E F I,N D J O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k E A A,k E I D,k D E F,k E F M,k G E A,k G J G,k G F E,k E A J,k B F B,k J J K,k D M D,k K A L,k G J O,k E G K,k D F J,k I S A]), ([P D J M,P I K O,N I J M,P E F I,P J O Q,P D E I,P O R S,N D J R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k E D E,k E I D,k D I K,k E M G,k B G M,k E O I,k E O J,k E O L,k E O O,k F S Q,k F S R,k E I T,k E J B,k J I J,k J J L,k G J L,k F B A,k E R O,k L F B,k D J I,k F F L,k I I M,k D E J,k E E Q,k G D J,k J J K,k I K M,k K A L,k E B T]),
  ([P M O R,P E K O,P B D I,P A B D,P J M O,P O R S],[k A A A,k A A B,k A A I,k A A L,k F B T,k B G O,k D K G,k A D O,k F S T,k B G M,k E M Q,k G E Q,k J L D,k A Q J,k G G T,k D F A]), ([P E F G,N M O R,P O R S,N K O Q,P A B D,P B D I,N E J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k D K G,k E D E,k E G T,k E I D,k I F T,k A A F,k A D L,k A D O,k B S I,k D I K,k B G M,k E M M,k E M Q,k F F L,k K A D,k E E J,k E L K,k G E Q,k D E J,k E L R,k B Q E,k F E G,k J L B,k A Q J,k D L Q,k K A L,k D F A,k E B T,k A G S,k I K L,k I L K,k J K A,k G M M,k E O S]),
  ([N K O Q,P M R S,N D J M,P E F I,P O R S,P A B D,P B D I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k K F K,k B G O,k D K G,k D R M,k E I D,k A M Q,k A A F,k A D O,k D L R,k D S I,k E F M,k D I K,k A A K,k A E D,k B G M,k E M M,k E M Q,k A Q D,k E I Q,k E L K,k G E Q,k G E T,k I G I,k J I L,k A Q J,k A S R,k B F B,k A M I,k B F M,k D F A,k D G E,k G I O,k A J O,k L F E,k L F F,k D E F,k D M D,k G F S,k G G G,k E A G,k D F J,k J L B,k K A L,k E G K,k I R R,k I T O,k J K A,k G O K,k E O S]), ([N M O R,N F I O,P A B D,P K O Q,N I J Q,P I K O,N D J M,P D E F,P F G K,N F I M,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k E A G,k K G O,k B G O,k E I D,k A A F,k D I K,k A A K,k D F R,k J L S,k B G M,k E L K,k E L M,k A F R,k G E T,k J I L,k J L T,k G E Q,k A S R,k E F E,k K A S,k K G Q,k D G E,k G G G,k D S A,k D O L,k D F J,k G O G,k I S A,k E O S,k E G K,k J J S]),
  ([N E F G,N D J M,P B D I,P A B D,N K O R,P I K O,P E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K F K,k A M O,k B G O,k D K G,k D R M,k E I D,k A A F,k D E F,k D I K,k E L J,k E M L,k E M M,k E M Q,k A Q D,k B O R,k E I Q,k G F S,k E J E,k B R K,k I G I,k E O O,k E L R,k B F B,k G J G,k L F G,k D M D,k L F I,k J L D,k I M Q,k I M R,k B F T,k D F J,k B F S,k D M J,k G I A,k G I Q,k F S T,k F B T]), ([N D I M,N G K Q,P M O R,N I J S,N I J T,P I K Q,N G K M,P L R S,P O R T,N B D G,P D F L,N I M O],[k A A J,k A A L,k L D I,k G I B,k A A K,k G I E,k E B M,k D I F,k J E L,k J G B,k J K M,k J O I,k K E I]),
  ([P D I M,N G I M,P J M Q,P A B D,P B D I],[k A A J,k K T G,k E O A,k F S T,k E M G,k E E M,k F D B]), ([P M O R,N D I M,N I J Q,P A B D,N I J S,N I J T,P I K Q,N B D G,N G I R,P E F G,N E J M,N K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L D I,k D I B,k B G O,k E D E,k A A F,k D E T,k D I K,k E L J,k G F D,k B G M,k F F L,k B G B,k G E R,k J L D,k B D F,k D E J,k I G B,k A Q O,k G I E,k D I D,k D F J,k D F A,k D I F,k G I D,k E S B,k G G T,k B E E,k D Q T,k D T B,k E F Q,k I L G,k I L I,k G F Q,k D D E,k E B T,k D E Q,k J J S,k L F K,k E O S,k G M B])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N K O R,P D E I,P A B D,N B D G,P B D I,P E F I,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k A A S,k A D M,k E D K,k B D A,k B G O,k D K G,k E D E,k E I D,k A A F,k B Q M,k D I K,k G E Q,k A A K,k E L J,k A B B,k E M T,k B F D,k B G M,k E M K,k E M L,k E M M,k E M O,k E M Q,k E M R,k B O R,k E L K,k E D O,k B F B,k A Q J,k E J E,k E J L,k B R K,k J I L,k D I D,k D F A,k E Q A,k E L R,k A G F,k L F D,k K F K,k K G L,k L F G,k L F J,k F F L,k I F M,k I F T,k D E J,k D F J,k L F L,k G T R,k L F M,k D K J,k E F E,k F A M,k G F Q,k D T B,k G O R,k E O S,k J J T,k J K A,k K A F,k I K L,k E B T]), ([N M O R,N K M O,P K O R],[k B Q I,k B Q G]),
  ([P I M O,P D G K,N L Q R,N I J S,P K O Q,P M O R,N I J Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k K T G,k L D I,k J L D,k J J B,k E I A,k B S J,k D D F,k D I K,k A A K,k E M D,k E M B,k B K D,k A D Q,k J I L,k E S S,k B R L,k B I L,k J L E,k F E L,k J K S,k K A B,k I J R,k J F G,k G O Q,k D E Q,k D Q S,k G M B]), ([P L O R,P D G K,N I J S,P E G I,P A B D,N G I K,N I J Q,P I L O,N I J M,N L Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k J J A,k J I Q,k B R L,k E I A,k A A F,k D I K,k A A K,k E M D,k J E I,k E L K,k A D Q,k E O K,k E O R,k J K S,k J I L,k F E L,k J F G,k I J R,k D E Q,k G G A,k G M B,k J E J,k D Q S,k J L E,k G O Q,k K A B]),
  ([P G K Q,N K M Q,P A B D,P K O R,N I J S,N I J T,P E G I,P D G K,P I L O,N I J M,N L O R,N E I K,P D F G,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k G M Q,k E D E,k D I K,k G F F,k E M B,k D M D,k J K R,k K A J,k F F L,k I G R,k D E J,k D E Q,k I G Q,k E B M,k E B Q,k J I K,k K B B,k A M A,k G G A,k J E J,k J M J,k J Q B,k E Q D,k K D D,k I D M]), ([P L O Q,P G K M,P D F G,N G K Q,P A B D,N I J S,P I L O,N I J M,N G I K],[k A A B,k A A J,k A A L,k K T G,k L D I,k J I K,k D I K,k E M G,k J E I,k E O J,k J K S,k G G G,k D T E]),
  ([P G K M,N D J Q,P A B D,N G I R,P D F G,N F G O,N E I K,N I J S,P I L O,N G I K,P K O R,N I J T,P E G I,P D G K,N L O R,N I J M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k G O Q,k E D E,k D I K,k G F F,k E M B,k L F T,k J K R,k L G A,k E B M,k I G Q,k D E J,k F F L,k D M D,k D M J,k G G G,k B E O,k E O L,k J J L]), ([N E F G,N G K M,P Q R T,N G I R,P D F G,P B D I,P O R S,N D J Q,N F G O,N G M O],[k A A A,k A A B,k A A G,k A A L,k K T G,k L F A,k D M J,k D M I,k D K G,k D I K,k G E G,k A A K,k D A I,k J F S,k G M R,k E M Q,k E M R,k B D I,k J G I,k J O B,k J F L,k J K M,k E O B,k E F I,k J L E,k G K Q,k D M L,k B E S,k J I F,k J M L,k I B T,k E Q D]),
  ([N D J Q,N B D G,P B D I,N G I K,N E I K,P Q R T,P D F G,N F G O,P K O R,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k L F A,k B D A,k D K G,k E D E,k A S A,k A S B,k A A F,k B Q O,k D I K,k A A K,k D A I,k B F D,k E M K,k E M M,k E M O,k E M Q,k E M R,k E S B,k E A J,k B E B,k E L K,k E M S,k B F B,k E J L,k B J Q,k J I L,k D I D,k E Q A,k J L A,k L F Q,k G O R,k G T R,k L F S,k L F R,k B F L,k E M B,k L G B,k J K R,k B D I,k D T A,k L G D,k G G S,k G M Q,k F F L,k A E I,k D E J,k D I Q,k I G Q,k B B M,k D D D,k E B M,k E B Q,k E B T,k G K M,k J E J,k L F K,k E O A]), ([N D I K,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k B G O,k D K G,k D T T,k E D E,k D I K,k D A I,k B G M,k A R M,k A D R,k A E F,k A K T,k D I I,k G E J,k A I K,k G E K,k D K I,k A D O,k A E D,k E M K,k E M M,k E M O,k E M Q,k A Q O,k G E L,k A T Q,k A I G,k E J L,k D F A,k B F B,k D G E,k E M I,k E Q A,k A G F,k A I S,k D I D,k D M O,k A K I,k A M Q,k L F O,k G T O,k A Q K,k D S B,k B J Q,k J L A,k L F S,k E M B,k B Q S,k J K R,k B Q Q,k G G S,k I G R,k I M M,k D I F,k D E Q,k D F J,k E R T,k G T K,k G G O,k B E E,k L G E,k E O S,k J J Q,k J J S,k J K B,k E B T,k B E O,k I K J,k D M J,k D B Q,k F F L]),
  ([N J K O,N G K M,N K M S,N L O R,N B D G,P E F L],[k A A B,k A A I,k A A L,k K T G,k L D I,k D I K,k G I K,k A D Q,k D I F,k G A K,k J F R,k A Q O,k E B T,k D F A,k B B M,k A G K,k I I A]), ([N G K M,P E F L,P D I K,N I J M,N G I K,N J Q S,N K M S,N L O R,N B D G,P A B D],[k A A B,k A A G,k A A J,k A A L,k K T G,k E D J,k L G G,k A A F,k D I K,k E M B,k E L K,k J R G,k F L Q,k E D K,k B F M,k E F E,k E F M,k J R I,k J I J,k G J D,k E O J]),
  ([N D J M,P E I M,N D J O,N J Q S,P O R S,P D I K,P I K O,P G K M,P D F G],[k A A B,k A A G,k A A I,k A A J,k A A L,k G J D,k G G G,k F J J,k G G F,k A A F,k J R I,k A K J,k E L K,k E E J,k G F F,k F I L,k D J K,k G A B]), ([P D J M,P I K O,P D F G,P E F I,P O R S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B G O,k E D E,k A L J,k D I K,k B G M,k F J A,k F J B,k F J E,k G F L,k E O J,k E J E,k E J L,k B D F,k J I J,k E O O,k E Q A,k E F M,k L F D,k G J O,k G A B,k D J K]),
  ([P I K O,P E F L,N J Q S,P O R S,P D I K,P G K M,P D F G,P E F I,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T G,k F L T,k L G K,k E D E,k E I D,k F J J,k A A F,k D I K,k G G F,k G J D,k F J B,k F J D,k B O R,k A K J,k E L K,k J R I,k E J E,k B R K,k F L O,k E E J,k E O O,k E L R,k J J T,k L G J,k J K A,k K A F,k I K L,k E B T]), ([P E F G,N J Q S,N L O R,P I L O,P D I K,P D F G,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k K T G,k E D E,k A I I,k A M R,k G E G,k A A K,k E M B,k F F L,k F J A,k F J D,k G D S,k A I G,k E M S,k D E J,k J J M,k G E R,k E M I,k A Q O,k L G I,k D F A,k L G L,k A G K,k E D K,k J R G,k G I L,k I I A,k D I J,k B B M,k J J S,k E B T])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N J Q S,P D F G,P D I K,P A B D,N L O R,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L G M,k E D E,k A I I,k F J L,k D I K,k G E G,k G E S,k G F G,k E M B,k A F Q,k D E F,k F J A,k F J B,k F J D,k F J E,k D D G,k B D F,k D Q K,k E J E,k J K B,k E J L,k D M D,k E O O,k E Q A,k G J J,k G J O,k G T K,k E E Q,k E F M,k B E O,k D M J,k G I I,k J R G,k E D K,k F K O,k J I J,k D M O,k E O J,k E T S,k G F S,k G I Q,k L F I,k J R I]), ([P I K O,P O R S,P Q R T,N D J Q,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L F A,k L G F,k E D E,k E I D,k A I I,k F J J,k A A F,k D I K,k A A K,k A L F,k F L T,k G F G,k G Q B,k F J B,k A I R,k A K J,k E L K,k A L D,k B Q M,k E B F,k E F M,k E J E,k G F B,k G F F,k G Q D,k E D O,k A M E,k G M T,k G J M,k G J O,k D M O,k E E Q,k D J K,k D M D,k D T E,k L G K,k G A B,k E T K,k F F L,k G G F,k G L J,k G M G,k D D I,k D E J,k I G S,k G M F,k E E M,k K A A,k E Q D,k I E G,k I E I,k K A L,k I K M,k E B T]),
  ([N F G K,N D J M,P A B D,P D F G,N D J Q,P K O R,N I J S,P I L O,P D G K,N G K O,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k A S G,k D D S,k D J L,k D M E,k D T A,k E D E,k A R Q,k I M L,k D I K,k A A K,k E M G,k G A B,k A M R,k F B D,k F B E,k F B F,k F B G,k E E Q,k G G D,k A M Q,k E J L,k B J Q,k E Q A,k J L A,k G T R,k L F S,k L G B]), ([P G Q R,N G K M,N I J S,N G I R,P Q R T],[k A A B,k A A L,k K T G,k B E S,k L F A,k L G F,k D I K,k A A K,k D A I,k J M L,k J F T,k E Q D,k I D S]),
  ([N J M Q,N G Q R,P F L O,N D J M,P D F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k K F K,k G L F,k E D E,k A A F,k D M L,k E L K,k F F L,k B M E,k D E J,k I I E]), ([P E F L,P B F I,N F G L,N A J M,N D J M,P F L O,N K M O,N I K O],[k A A B,k A A G,k A A I,k A A L,k K F K,k I I J,k I G Q,k A A K,k D E T,k G G D,k G E R,k G A B,k A Q O,k D B J,k D F A,k F S I,k F T D]),
  ([N D J M,P D F G,P Q R T,N I J S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L D I,k L E K,k L F A,k L G F,k D T T,k E D E,k A I I,k A A F,k D I K,k G E G,k G E S,k A A K,k D A I,k G F G,k F J A,k F J B,k F J D,k F J E,k G E T,k E L K,k A K J,k A L D,k G G I,k D Q K,k E J E,k E J L,k E A F,k F L Q,k A L B,k D J O,k D M O,k E O O,k E Q A,k G J M,k G T R,k E E Q,k B J Q,k J L A,k L F S,k E M B,k L G O,k E O S,k G Q A,k L G Q,k B D M,k E A B,k L G R,k G G G,k E F I,k J E L,k L G S,k E B M,k L G T,k F D B,k K A A,k F T A,k L I A,k E Q D,k A M S,k D E J,k I D S,k I E J,k F F L,k J F S,k D I S,k D M J,k E Q R,k G M S,k D B D,k D R K,k G B G]), ([P D F G,N I J S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L E K,k L F A,k L G F,k L I B,k E D E,k A I I,k D I K,k G E G,k F J A,k F J E,k G D S,k G E T,k E O J,k E O K,k E O L,k E J L,k G E R,k E A F,k E Q A,k A Q O,k J I K,k J I Q,k G T R,k D F A,k E B M,k E M B,k L G O,k A G K,k J J L,k E O S,k B E O,k L G Q,k E D K,k J R E,k G I I,k I I A,k D M J,k D E J,k F F L]),
  ([N D J Q,P I R S,N E F I,N J M T,P J K Q,N O Q S,N K O R,P F G L,P G I K,P D G I,P K O Q],[k A A A,k A A B,k A A I,k A A L,k A A M,k K T G,k L D I,k G O M,k E I M,k D E G,k D I K,k A E E,k A E F,k F E T,k G F A,k D O F,k A T Q,k G L R,k D G E,k I R A,k G O G,k E M A,k D O L,k I T I,k J S R,k G L S,k E G K,k J B L,k J K I,k D G A,k D M S,k G E T]), ([P G L R,P Q S T,P A D M,N J M Q,P K R S,P F G L,N J Q R],[k A A B,k A A I,k A A L,k A A M,k I S Q,k D I K,k G E S,k A D R,k A E E,k A E F,k D A O,k G E R,k G B R,k G F A,k A Q O,k A E K,k A T Q,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I S D,k D E F,k J Q M,k G Q E,k E Q G]),
  ([P Q S T,N J Q S,N E F I,P I R S,P A D M,N J M Q,P K R S,P F G L,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B M O,k L I F,k E D E,k E I D,k A A F,k D E G,k D I K,k G E S,k B G D,k E G K,k E L K,k A E F,k A E B,k D A O,k E G S,k B M E,k G F A,k D I F,k A T Q,k G I K,k G J A,k D G E,k J R E,k A E M,k A J B,k B Q M,k D O F,k I M B,k D K Q,k A K K,k B K S,k K A I,k E Q G,k G Q E,k G Q Q,k J B I,k J J S,k D G A,k D M S,k G E T]), ([P I R S,N E F I,P A D M,N J M Q,P K R S,P F G L,P A B D,P G I K,P D G I,P K O Q],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L A S,k F L M,k D E G,k D I K,k A A K,k D L L,k B G R,k A E F,k G G L,k E J E,k G F A,k A E M,k E O L,k E O M,k A T Q,k D G E,k A J B,k D O F,k I M S,k F G J,k B L F,k J R D,k J A J,k E M B,k J R E,k L I E,k A M F,k E O S,k L I G,k E A S,k E K M,k G Q E,k E Q G]),
  ([N I K O,P B D M,P A B D,N J M Q,P A D M,P F G L,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k B G R,k E J O,k D I K,k A A K,k A E G,k I M M,k E J E,k A D R,k A E F,k B M A,k G E R,k G F A,k I O E,k A Q O,k A T Q,k A J F,k D F A,k D G E,k E O K,k E O L,k A G K,k A J B,k E K O,k I F Q,k D O F,k I M S,k E Q J,k D E F,k F F T,k I A K,k J A J,k E M B,k J R E,k B J F,k E D K,k E J T,k L I I,k E F B,k G R M,k I T G,k J Q M,k G Q O,k E Q G]), ([N I R S,P K R S,N G I K],[k K T G,k B J L,k E F B,k J F K,k B D R]),
  ([P M S T,P K R S,N K O Q,P E G L,P F K Q,P F I L,P D E F,P E F M,P A B D,P B D M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k B B E,k E Q L,k E I L,k E I A,k E I D,k A A F,k B Q O,k E J O,k E L I,k D I K,k E L K,k B Q M,k B I G,k L G F,k A E F,k E Q E,k F G S,k G F A,k G J T,k G K J,k I O M,k I O O,k A T Q,k D O F,k E D O,k D G E,k I E K,k I F A,k I E R,k I K D,k E G K,k J D L,k K A L,k E E G,k K E R,k K D B]), ([P K R S,P F I L,N F J Q,P Q R T,N J M S,N K O Q,P E G L,P F K Q,P D E F,P E F M,P B D M,P F I R,N G I K],[k A A A,k A A B,k A A G,k L F A,k B A B,k L I K,k E I D,k L I L,k I M B,k J B F,k J R S,k B L B,k I S T,k K B I,k E E G])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N D F I,N D M Q,P D F O,P B D M,P O R S,P D E F,P Q R T,N J M S,P F G K,N K O Q,P F K Q,P E F M,N G I K,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K T G,k L F A,k L G F,k E I L,k A A F,k D I K,k D F O,k D F Q,k D G A,k G F G,k E L K,k A E F,k D Q K,k A M K,k G A D,k G K J,k D B B,k D B D,k D O F,k G Q E,k L I M,k E D R,k E G A,k I S S,k J A G,k J R S,k G Q G,k E Q L,k I K G,k I E S]), ([P D F I,P I K O,P D J M,P J O Q,P O R S,N D J R,P A B D,P D E F],[k A A A,k A A B,k A A L,k A F R,k B G O,k D T T,k D I K,k B G M,k E O O,k G J R,k D M O,k F F M,k L F D]),
  ([P M Q S,P B D M,P O R S,P D E F,P Q R T,N J M S,P F G K,N D F I,P F K Q,P E F M,N A B E,P I K O],[k A A B,k A A G,k A A J,k A A L,k A A M,k L F A,k L G F,k F G T,k A A F,k D I K,k D F O,k E Q G,k A L F,k E L K,k A E F,k I R J,k A L E,k B B O,k G F A,k I O M,k A T Q,k L I O,k D G E,k A J S]), ([N J M Q,P F G K,P Q R T,P F G L,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k E D E,k E I D,k A A F,k D D F,k D I K,k G F D,k E L K,k A A T,k A D R,k A E E,k A E F,k B M E,k G E R,k A B F,k G F A,k I O E,k A Q O,k A T Q,k A D D,k A F E,k A J G,k K F B,k D F A,k D G E,k A D B,k A F D,k A J F,k A G K,k A J B,k A B M,k A E K,k E O K,k E O L,k I F Q,k D O F,k I M S,k E Q E,k L I J,k E K O,k D E F,k A O J,k G K K,k A L F,k G K L,k E Q J,k G J S,k E J E,k A L E,k I A K,k I A R,k B L F,k E O O,k A J S,k E A T,k B Q M,k E L J,k B K S,k E Q A,k E D O,k L I Q,k A J A,k D F Q,k D F T,k A T D,k A T F,k G J I,k D I T,k E Q S,k L I R,k J Q O,k K A I,k I S M,k E E F]),
  ([P O R S,P M O R,P Q R T,P F G K,N B E G,P D E F,P E F M,N E F K,P J M O,P J M Q,N K R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k K T G,k L F A,k F O I,k F R A,k J R I,k B Q Q,k E G T,k D I K,k G E M,k D M A,k E G A,k A O K,k B Q S,k I M J,k E O S,k J A F,k A O I,k A M J,k D J D,k G L T,k G M A,k A T Q,k I T S,k I K G,k D G E,k K A A,k A J S,k E Q D,k I D K]), ([N K R S,P F I K,P E G I,P D E F,P Q R T,P F G K,N B E G,P E F M,N E F K,P J M O,P J M Q,N D M O],[k A A A,k A A B,k A A L,k K T G,k L E K,k L F A,k A G B,k A L Q,k G K A,k E G T,k E I B,k A A K,k B R J,k E G A,k A L R,k B I F,k K D R,k I T M,k A G M,k L I T,k I G G,k E M B,k E E D,k B R L,k L B L]),
  ([P G L R,N F M Q,P Q R T,P K R S,P F G L,P J M Q,P E G L],[k A A B,k A A G,k A A I,k A A L,k A A M,k L D I,k L F A,k L G F,k I T T,k B A G,k A A F,k D I K,k A A K,k L A S,k F M D,k F O J,k K A A,k D G B,k B G B,k I A G,k E Q D,k G F A,k I G B,k I T D,k A T Q,k D E F,k D G E,k G F T,k I D G,k I K D]), ([P J S T,N M S T,P F I L,P L R S,P D I K,P D E F,P A B D],[k A A A,k A A B,k A A L,k A A M,k B O B,k E I D,k D I K,k G F G,k A A K,k K E T,k A E F,k E O M,k E Q D,k B I E,k G F M,k K F K,k I D S,k G G J,k I G G,k K B I,k D O F,k E E G,k F G K,k J D L]),
  ([P M O R,P E G L,P Q R T,P F I L,P K R S,N I J S,P B D M,P E F M,P F I R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L I D,k E I D,k A R R,k A D T,k B S J,k D I K,k G E O,k G E T,k A A K,k L A S,k A E B,k D F I,k A D R,k A E F,k D E O,k D F R,k G T Q,k I A G,k G E R,k G F A,k A S S,k I I O,k E L F,k A Q O,k A T Q,k D E F,k D F A,k D G E,k F I A,k A G K,k A J B,k J A R,k I F R,k D O F,k E M B,k D I A,k L I S,k E O J,k F G B,k G F T,k I O E,k I G J,k J R I,k F L B,k E O S,k B Q M,k G L T,k G O G,k D O Q,k L J B,k L I L,k E G K,k L J D,k J T R,k K A A,k K B K,k J A D,k E E G]), ([N J S T,P I K O,P A B D,P D I K,P J M O,P F K O,P L R T,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A L,k J T T,k E I D,k A A F,k D I K,k A A K,k K B Q,k E L K,k F L R,k I F G,k J T R,k K A S,k K B K,k G Q B,k A E R,k E O S,k E Q O,k J S E]),
  ([P E G L,P K R S,P F I L,P E F M,P B D M,P Q R T,N I J S,P F I R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L F A,k L G F,k L I D,k L J E,k E I D,k A R R,k A A F,k A D T,k D I K,k G E O,k G E T,k A A K,k A E G,k L A S,k A E B,k D F I,k B S I,k E L K,k A D R,k A E F,k D E O,k D F R,k I A G,k E Q E,k G F A,k A S S,k B Q G,k B Q J,k G T B,k G T D,k A T Q,k D K O,k A R L,k B B Q,k D G E,k G K E,k D F F,k D G Q,k I F Q,k I F R,k A I D,k A K E,k D E F,k D I A,k I L L,k I L M,k I T R,k L I S,k E F B,k E G K,k E E G,k E O J,k J B T,k D K T,k G F T,k G G L,k D O L,k D O Q,k E D K,k L J F,k E Q D,k L J D,k I D E,k L I L,k K B Q,k K G O,k J T J]), ([N D F I,P B D M,P E F M,P Q R T,N I J S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L I D,k A A F,k D I K,k A A K,k D F O,k D F Q,k D F R,k D G A,k D A I,k G F G,k A E B,k D F I,k D F J,k E L K,k A D R,k A E F,k A S S,k E Q E,k G E R,k G F A,k A Q O,k A T Q,k D F A,k D G E,k A G K,k A J B,k I F Q,k D O F,k I M B,k D E F,k D I A,k L I S,k E O J,k F G B,k G F T,k G G L,k I O E,k D I T,k D Q K,k G A D,k L J A,k L J G,k D B D,k D J F,k E R D,k F T B,k I T T,k F D B]),
  ([P B D M,P E F M,P Q R T,N I J S],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k L F A,k L G F,k L I D,k L J I,k A A F,k A D T,k D I K,k A A K,k G F G,k D F I,k D F J,k A I F,k B G B,k E L K,k L I S,k E Q E,k E O J,k A G M,k G G I,k I G B,k D M O,k I M M,k D E F,k A L F,k G F S,k A L G,k I M R]), ([N F I K,N I K R,N D J S,N K M O,P F G L,N B D M,P B E F,P D I M],[k A A A,k A A B,k K T G,k L D I,k D M Q,k I R L,k E I D,k G A T,k E G K,k I M R,k K A F,k I E D]),
  ([P L R S,P F I K,P I K O,P D E F,P J M O,P M O S,N K Q S,N K O S,P F I L,N F J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A T E,k J D L,k J D M,k E G T,k E I D,k A A F,k D I K,k G E T,k A A K,k A T D,k J D O,k E L K,k D A Q,k B I F,k D G E,k I M G,k E E G,k K B Q,k K D B,k J T J,k F R T,k E O T,k K A L,k G O G]), ([P K R S,P I K O,P J M O,P O R S,P E F M,N K Q S,N F J S,N D J M,N D J S,P F G L,N B D M,P D I K,N G I K],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k K F K,k I D T,k I E B,k L I K,k A A F,k G F G,k A A K,k D G D,k D Q M,k B G B,k E L K,k B D G,k A L D,k G F A,k I G B,k F L Q,k A T Q,k D E F,k I O I,k D G E,k F G S,k G F T,k I D G,k D I T,k L J K,k G G I,k D F Q,k D G A,k G A D,k J B T,k L J L,k E E F,k E G K,k I T R,k I K D,k F B T,k D B D,k F T B])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P I K O,N D J S,N B D M,P O R S,P Q R T,P F G K,P E F M,P J M Q,N F J S,P F G L,N G I K,N D J R],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L G F,k A A F,k D I K,k A A K,k D G D,k F L T,k G F G,k B G B,k E L K,k A E M,k A L D,k I A G,k G F A,k B Q M,k D Q K,k F L Q,k G J D,k K F K,k E L F,k A T Q,k E D O,k I O I,k I G B,k I E F,k I E A,k D E F,k L J M,k F G S,k G F T,k E G A,k D I T,k I R Q,k I T M,k G A T,k L I T,k D M O,k G A D,k G G I]), ([P J S T,P E F M,P F G L,N G I K,N B D M,P Q R T,P F G K,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k B G O,k A A F,k D I K,k A A K,k B O L,k G F G,k B G B,k E I Q,k E L K,k A E E,k A E F,k A E M,k E Q D,k B O M,k E Q B,k D Q K,k F L Q,k G B B,k K F K,k I D B,k I A G,k I O I,k A T Q,k A O K,k A O L,k I G B,k J A J,k D G E,k I O E,k D E F,k E M B,k F G K,k G F T,k L J O,k D I T,k E D K,k I M M,k B Q G,k F L B,k G G I,k F B T,k I G J,k G A D,k F T B,k D B D]),
  ([N I K O,P I L R,P E F M,N M Q R,N E F K,P A B D,N D J M,N G I K,P F G L],[k A A B,k A A I,k A A L,k A A M,k K T G,k L D I,k K F K,k D Q L,k E D K,k E D M,k D E I,k A L J,k D I K,k A A K,k I M M,k A O K,k G G I,k A O G,k G F J,k D F Q,k G A D,k I M S,k A T Q,k J A D,k J S I,k D G E,k D I T,k E Q A,k E R D,k I A A,k D B D,k I G J]), ([P F M Q,P M O R,P J M O,P D I K,P I K O,P A B D,P E F M,P D E F,P B E F],[k A A B,k A A J,k A A L,k K T G,k G L T,k G B S,k D I K,k E M G,k E O S,k E Q M,k J R I,k I B M,k E L J]),
  ([P M O R,N B D M,P F G K,N I J S,N M Q R,P F L O,P J M O,P D I K,P A B D,P E F M,N G I K,N J S T,N D J M,P F G L,N L O T],[k A A B,k A A G,k A A I,k A A L,k K T G,k L D I,k B S G,k J T S,k K F K,k A S J,k A A F,k G F G,k A A K,k B R T,k A O L,k B B K,k B G B,k B D G,k A L D,k F L Q,k B A D,k I G B,k E E G,k I O I,k A T Q,k D E F,k G F T,k D D I,k D I T,k L J R,k J M F,k L J S,k B R A,k D O O,k J A A,k E D S,k J A E,k E G S,k J A B,k E F Q,k F B T,k F M A,k D M O,k I M Q,k F T F]), ([P E F M,N I J S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k L G F,k L I D,k L J J,k B G O,k D T T,k E I D,k A A F,k D I K,k A A K,k G F G,k D F I,k D F J,k D F L,k B G B,k E I Q,k E L K,k A E E,k A E M,k A L D,k G F M,k A S K,k F L Q,k G B B,k K F K,k G B A,k I O I,k A T Q,k A O L,k I G B,k I M B,k I M F,k I O E,k D E F,k B M E,k F G S,k G F T,k L J Q,k D D I,k D I T,k K A A,k L J T,k I T O,k L F Q,k E G K,k D O L,k E D K,k K A F,k L J F,k E E G,k I T R,k D F Q,k G G I,k D M O,k E T M,k G A T,k J J S,k E A G,k E O S,k G Q D]),
  ([P E F I,N O Q S,P F G L,P O R T,N J Q T,P A B D,N M O R,N D J M,P I K O,P F G K,N K O R,N B D M,P B E F,N D J O],[k A A A,k A A B,k A A M,k K T G,k G A T,k D T T,k E I D,k A D J,k F E E,k G J G,k J L T,k L F I,k I S A,k K A L,k E G K]), ([N L R S,P B D Q,P A B D,P D F M,P M R S,P O R T,N J Q S,N E F M,P E G L,N F J O,P F I L],[k A A G,k K T G,k A R R,k E G K,k I K F,k I S L,k I F F,k J S G,k E Q O]),
  ([N M O R,N K O R,P A B D,P D F M,N K M O,N E F M,N D J M,P J K M,N F J M,N G I K,P F G L,P F G K,N F J O,N D J O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k B Q F,k D S E,k E B A,k E F E,k E J M,k E L A,k D Q G,k A J E,k D K T,k B A A,k E D K,k B G O,k E I D,k D E K,k E K T,k D I K,k E L F,k A O S,k A K F,k B A T,k G F A,k I M B,k I M D,k B G M,k E S F,k F L G,k F L I,k G O K,k A K E,k A T Q,k D Q K,k A B J,k B T K,k A E R,k E O S,k E O T,k E Q E,k D I T,k L G F,k L K B,k D M O,k G G I,k D D A,k F S L,k D D L,k G G B,k D B R,k L K D,k K A F,k I D J,k I F E,k E Q D,k E Q O,k L J F,k J S G,k E E G,k I S M]), ([N K O R,N E F M,N D J M,P A B D,P F G L,N I J S,P D F M,N K M O,P J K M,N F J M,N G I K,P F G K,N F J O,N D J O],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k A J E,k B A A,k E D I,k L K E,k B G O,k D I K,k E L J,k I O E,k I O I,k G F A,k I M D,k B G M,k F L J,k J L D,k F B T,k J R I,k A O T,k A T Q,k D Q K,k I G M,k I M R,k E O S,k D O L,k D G E,k D E Q,k A O F,k F T E,k G O G,k D M O,k E F M,k G G I,k G J K,k F S L,k D D L]),
  ([N D J R,P E G I,N D J M,P J M O,P F G L,P I L O,P D I K,P K O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K T G,k L D I,k K F K,k I A I,k B G O,k A A F,k G F G,k A A K,k D L L,k K F B,k I M M,k E I Q,k B I K,k G F M,k G G I,k I G E,k B A E,k I O I,k L F Q,k B A A,k G A D,k D E G,k A T Q,k D O F,k G F T,k D G E,k F G J,k I A A,k J A J,k I G J,k I G K,k E M B,k D B D,k D E S,k F B T,k G G D,k F T E,k D J I,k F S K]), ([N I J S,P Q R T],[k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L E K,k L F A,k L G F,k L I D,k L K A,k A A F,k D I K,k A A K,k D A I,k G F G,k A E B,k D F I,k D F J,k D E K,k E L K,k A E F,k A L D,k G F M,k F L Q,k G F A,k A L B,k I O I,k A T Q,k A O T,k D G E,k D D I,k A J B,k A J O,k D O F,k I M B,k A O M,k D I A,k E E D,k I M F,k I O E,k L I S,k D Q K,k E O I,k B M B,k E O O,k F A D,k L K F,k L K G,k A E T,k E Q A,k A E S,k E A T,k J S J,k I A T,k A F K,k E Q M,k A E O]),
  ([P K O R,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L F A,k L G F,k L K I,k E D E,k A A F,k B Q O,k D I K,k A A K,k D A I,k G F G,k F E M,k F J F,k F M O,k J D D,k E L K,k A E F,k A E A,k D F I,k D F J,k D E F,k F L Q,k G F A,k I O I,k A T Q,k D G E,k A J B,k D O F,k I M B,k D I A,k L I S,k E O J,k G F T,k G G L,k D I T,k D Q K,k E R A,k F E F,k D B D,k I G J,k G O G,k I B K,k A E R,k E Q M]), ([N E F M,P D F M,P A B D,N K M O,N K O R,N D J M,P J K M,N F J M,N G I K,P F G L,P F G K,N F J O,N D J O,P E G L],[k K T G,k L D I,k L K E,k E L J,k I G M,k F L J]),
  ([P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k L D I,k L F A,k L G F,k L K I,k L K J,k D T T,k E D E,k A A F,k D I K,k A A K,k G F G,k F E M,k F J F,k F M O,k F Q D,k J D D,k J D R,k E L K,k A E F,k A L D,k G F M,k A E A,k D F I,k D F J,k D E F,k F L Q,k G F A,k A L B,k F F R,k I O I,k A T Q,k D M O,k D G E,k A J B,k A J O,k D O F,k I M B,k D I A,k L I S,k B M B,k E O J,k F G B,k K A A,k E O O,k F G E,k G F T,k G G I,k G G L,k I O E,k D D I,k D I T,k D O L,k D F Q,k D Q K,k E D K,k E R A,k F E F,k D B D,k L K K,k F A F,k B B R,k L J F,k E E G,k I T R,k J A D,k L J S]), ([N K O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K T G,k L K L,k E I M,k B G O,k E D E,k E I D,k A A F,k D I K,k A A K,k E L J,k E M G,k B T L,k D A F,k E K R,k E L I,k E L T,k B K M,k B G M,k B O R,k A D Q,k B T K,k B T O,k F O S,k F E J,k D L T,k D S L,k E B Q,k E J R,k E K E,k E L M,k E J G,k A Q O,k F Q G,k L E Q,k F R J,k B O F,k D F A,k D Q K,k A M I,k E Q A,k G M L,k A G S,k A M F,k E O S,k E J J,k J R I,k I K B,k G I O,k F I S,k E O J,k E K L])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D J M,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k K T G,k L D I,k L K L,k E D E,k D I K,k E M G,k E K I,k E L T,k E O J,k F S S,k E K L,k K Q M,k F B M,k E J J,k I R I]), ([N J M Q,P A B D],[k A A J,k L D I,k L K L,k L K O,k E K I,k E L T,k A M B,k K Q M,k D L J]),
  ([N J Q R,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K T G,k L D I,k L K L,k L K M,k L K O,k L K Q,k B G O,k D K G,k E D E,k D I K,k A A K,k E K S,k D K A,k E J J,k K F K,k B G M,k F O O,k A E O,k E M M,k F J D,k K F B,k B G Q,k E Q M,k D I I,k D F J,k I M F,k B A A,k I B M,k I M S,k E D M,k J R T]), ([P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L K L,k L K M,k L K O,k L K R,k B G O,k D T T,k E D E,k E I A,k D I K,k A A K,k E M G,k E K I,k E L I,k E L T,k E M F,k K F K,k B G M,k A R M,k F O T,k A D Q,k A E E,k E O R,k K F B,k F Q L,k J I L,k F E L,k F F D,k I M F,k J E O,k I J R,k I Q R,k I R A,k D K D,k D Q K,k J E I,k D E Q,k B E B,k D F J,k E M I,k F I F,k D I D,k J K S,k G O R,k E F T,k L G R,k G M Q]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K T G,k L D I,k L K L,k L K S,k E D E,k E I A,k A A K,k E M G,k E K I,k E L T,k D A J,k D A O,k G E M,k F J F,k F J I,k F J O,k J E I,k B E B,k J K S,k L E Q,k K B R,k D Q D])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [N D J K,N I K M] := by by_contra hne; exact p7 ⟨(by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne), (by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p8⟩
  have he10 : EvalCl fn [P B D F] := ⟨P B D F, List.Mem.head _, p9⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1.main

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,true)],[(292,false)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x44f4036ea481004ec032ea401001e40372e181001dc0372e101001ac032a6141001cc0372dd01001ac03ea1d41001a403aa1d410019c03aa1cc100194036a1d410018c036a1c4100184032a1d4101f00ca8710407402ea1d4101b00ba8710407c0372d88101500ca9610400f800ea8650400f600da8610400f400ca8650400f200ca8630400f000ca861040340366180100b00c98600402402e618010070e800a98620401439802a618010040e400a8764040000000f041b40261d9010000001fc100dcb520400bf00ba952040066009875604006400987540400b600a86570400b400a86550400b200a8653040700261d101002b802a19141002b002a190c1002b8025950c1002b0021950c1002a802195041002a001d950410029402ea4c8100c009873404007e00a863704007c00a863504007e0065437040079100261c901001dc000007c1009872204007300a86230400720087525040070008742504006e008742004006c00873250407c0310c94101d00a43250406c0210c94101900743250405c0190c9410150054325040600290854101600a42130405002108541012007421504040019084c100e00642110403c01cc848100d00732100402c014c848100918010c848100710010c84010000002bc10042103040000006f0400c8408100000027c1000008f040000005f04000013c1 0x1006bc7ec261d9201006c03f72ce01006b83b72ce01006b0372e4e01006a8372e0e01006a0372d8e010068c7bc261d8e0100690372d4e01009882ea54e01007a4261d4e01005e826194e01005f0372d0e01008e82ea50e0100784261d0e01005c826190e01006f03725ca01006e83ee5ca01006e03ae5ca01006d836e5ca01008a83b61ca01008a03b21ca01008983721ca01008903ae1ca010088836e1ca01008806ac3e61ca01007f86a43661ca01007f069c3261ca01007e86942e61ca01004dc68c261d8a0100684261d4a01004c826194a01005f4261d0a01004b826190a01004b45e4261d8601004a826190601002680185a40181b801cc81c10041700097325040085e400c6c80086cc01e116c09872180400fd09862180401ba0fb32180401b80eb32180401b60da32180401b40ba32180401b20d932180401b00b932180401ae09832180401ac0d632180401aa0b632180401a809632180401a60b532180401a409532180401a2065321804012e09874080400bf09864080400e10dcb3080400bb098630804017b126098720804012409871080400ff09821080401720b32108040170093210804016e063210804016c05321080400af00fdcb40400ad00fdcb20400ab00edcb40400a900edcb20400a700edcb00400a500dcba60400a300dcb940400a100dcb9204013f00dba94040) (cond (Nat.blt j 3) 0x100783b29cc241004bfdd94c241003c7b2e882410089ffb5c824100897fb1c82410088ff71c824100887b71c8241007fffa9c8241007f7f69c8241007efb69c8241007e7f29c8241007dfb29c8241007d7729c8241007cc2ef2e9c824100dab6a18824100da32a188241002d72e9c424100a87aa1c4241009ff2a1c4241009f6a1d04241002b72e884241005f7b5c84241005eff1c84241005e7b1c84241005df71c84241005d76dc84241005cf2dc84241005c7e9c84241005bfa9c84241005b769c84241005af29c842410098ea588424100c9aa1884241002bdd948424100bf7f908424100beff508424100be7f108424100bdfb108424100bd77108424100bcfe908424100bc7a908424100bbf6908424100bb72908424100baee908424100ba6a508424100b9ea108424100b97dd08424100b8f9d08424100b875d08424100aff1d08424100af69d08424100aec1c9d9084241008843fb72e01007fc3f72e601007f43b72e60100aec3faea60100ae43f6ea60100adc3b6ea60100ad47d4372ea601007cc3b72e201007c43f72da01007bc3b72da01007b4372e5a01007ac372e1a01007a4372dda01007903ae1da010078836e1da010078c3f72d601007843b72d601006fc372e5601006f4372e1601006ec372d9601006d8888261d9601006dc372e5201006d4372e12010021ed (cond (Nat.blt j 4) 0x1012ed2df6a195241012e52d72a195241012dc8fbf9d95241012d48f3b1d95241012cc8eb71d95241012c48e32dd95241012bc8dbe9d95241012b48d3a9d95241012ac8cb69d95241012a48c329d9524100aefb720ca4100ae7b6e0ca41011fea194ca41008a3dd94ca410089b9d94ca41008935d94ca410088b1d94ca4100882dd94ca41007fa9d94ca4100783b2e9c641006fbb2e90641006f32e9d0641011bd1aea1950641011a7aa18c6410119f6a18c641011972a18c641007ba9d94c641010e7b710c641010dffa90c641009fbfb5c8641006ab2e988641010e7aa188641010df2a188641010d6a1948641010bbfb508641010b3fb108641010abb7108641010a3fa9086410109bf690864101093b69086410108bf290864101083b290864100ffb7290864100ff05c32e90864100feb2e10864100fe32a10864100fdbf9d0864100fd3f5d0864100fcbb5d0864100fc3f1d0864100fbbb1d0864100fb371d0864100fab2dd0864100fa3e9d0864100f9ba9d0864100f9369d0864100f8b29d0864100f83a990864100efb2990864100ef0f86a190864100ee85c79d90864100ee05bf1d90864100ed85b69d90864100237b00eccef058dd950864100497f2e9c2410048fb2e9c24100487f2e90241003ffb2e90241003f72e9d024100ba7ea1d024100b9faa1d024100b972a1d0241 0x1017a190a9c6c1017ae18a906c1017a618e886c101789d0a886c10178cfe5da8c8681015bd8a61c681015b54a61c681015ad6e90a61c68100da194dd06c10118adcb282c100fe9c87282c1016c9087282c1010f29cb1c2c1016b90871c2c1010e29cb102c100fc1c87102c1010d29cb042c1016990869c2c10139a1d6902c100fa1c86902c1010b1ca904281014bc8661c28100ead885d42c100ca9949d02c100e9d885d02c100c9994dc42c100cad909c42c100cd58dd0428100deffb72624100deffb6e624100de7fb2e624100afbfb2e9e41015b7fb2a1a41015afb72a1a4100ae3f2e9d24100adbb2e9d2410128bf2a1d24101280acb2ea1d24101587faa19241014ffb6a19241014f7b2a19241014ecaab2ea1924100d872e61524100ba3b6dd524100b9bb2dd524100b93fa9d524100b8bb69d524100b83f29d524100afbb29d524100af3729d524100ae89e32e9d524100ae36e5d524100adb2e5d524100ad3fa1d524100acbb61d524100ac3b21d524100abb721d524100ab36e1d524100aab2e1d524100aa10d3aa1d5241013e7b7195241013dfb6d95241013d7b2d95241013cfb6995241013c7f2995241013bfb6595241013b7b2595241013af72595241013a7ee5952410139f2e59524101397b21952410138f72195241013872e195241012fd2efea195241012f52e7aa195241))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x656e1ce8101c8a1969cec101c8219690ec1012a5d9690ec100d9256950e81014e1a999661ce8101be2a1b90ac1014baa0f90ac101bd2a1b50ac101bce5b61ca8101bc6cf61ca8101bbe4f61ca8100cd64f550a81012a1d8f28ac101af9d0f28ac101b9aa1b1cac1010cee8f1cac1013eaa0f1cac101b82a1b10ac1010b6e9710ac10119dd9710ac1010a6e8f10ac1013c2a0f10ac1013ba0f29ca8101ad6e721ca8101ace5b21ca8101ac6d721ca8101abecf21ca8101ab64f21ca8101aad8f21ca81013820f290a81012fa0f1d0a81010bdd96e8ac101181d8ee8ac1019da10ee8ac1012da0ee9ca81019f656e1ca81019ee4ee1ca81019e58ee1ca81019dd4ee1ca81012b20ee98a81012aa0ee90a8100ae64ed50a81019ba1969cac1019b218e9cac10198210e9cac1018f990e9cac10199a18e94ac10199219690ac100fb5d9690ac10198218e90ac100ff1d8e90ac1011d20e9d4a81011ca0e9d0a81011c20e990a81009fe4e950a81009f51b20e950a81018cd6f99661ca81018c56f18e61ca81018bd6e94e61ca810023f6018b16dd8850e61ca8100ed194dd0ac101889d0bb06c10119a9cb706c1017fa50b286c1017f1d0b286c100dbae8b1c6c1017e190b1c6c100daae8b106c1010eadcb106c1010e29cb106c1017c290b106c1014ba58a9c6c1017c618a9c6c1017aa10a9c6c1 0x405a5cbaf76b040060d3aa3ddac1001832ca8f76b040060c2a3f9da8100182ea8fc76a04057bcbae76b040060ab6a39dac1001828ca8e76b0400609aa3b5da81001824a8ec76a040762dbe876a040760cbe876a04073eb8e876a0407fcca8d76b0407faba8d76b0407f8a8dc76a040736b9d876a0407f4563ba8c76b040732b9c876a0405f298fa75a0405f298dc75a0407eca86fe4b0407eaa86fc4b040537cbaf74b0407e6a86f74b0405e698fa74a0406ffa87ec4b040571875ec4b0407e2569765ec4b0407e0c65ea4b0407be865ea4b0407bc563765ea4b040525cbae74b0407b4a86e74b0407b2a86dc4b040561875dc4b0407b2965dc4b0407b0865dc4b0407ae535765dc4b0407acc65da4b0407aa965da4b0407a8865da4b0407a2a86d74b0407a465dca4a0407a265dba4a0407a065dc74a0405a0985ca4b040529875ca4b04077ab65ca4b040778965ca4b040776865ca4b0407744fb765ca4b0404bdba6c74b04076ca86c74b0404b9ba5c74b04076cb65c74b0404f7875ba4b040768965ba4b040766865ba4b0407644eb765ba4b040762679965a74b04076073c865a74b0406e6859874a0406e473c659874a0404f476ea83a040572d9e873a040570b5d873a0404bb765ca3b04056cb9c873a04056ab6c873a040568b5c873a0404b3765ba3b04056496b873a040562) (cond (Nat.blt j 8) 0x12ec00a82110540953108043ee58e0120e062dcae76b07b7288641b9ca65a048b0657c09aec6e9640d012c994e9cac12c0329c8c1010f48c1add5e11ec3f71da01014104c8243b2386b55f44757a201a804dc039d9141483f6a0e0107d6310feca8805511df9da17d98907c818a52b20fb9658047b45b9ca76a040131341e58b58ecaed1b83ee54e016ad1acedca74906e729d6813b50fda728043f69da01117b8cf4187d2a6edca40906db290e81736010e10a01dc3f724e0177076e2a22344bbdc8ea7b045b43f721a0100df82cdbb93f807fa5245fe00edca5043fb6a2010fdca68043f72a2014217e81db959f48192a47f07e0390381be94f8476a2af43d00c742304a2ea171d2c12c8017d4ce1b9bb71d024116801fc53ecff002619501098542805d957ec49ea17712c10fe0b60ba853805b817bd3c93c1d842df7239dac15340fdc8580614f1cac101ac3727fa2c101ab3b67f22c101aabb67ea2c101aabb27ea2c101aa3727ea2c101aa3ae7ea2c101a9b2e7ea2c101a92e7fb628101a8ae7fb228101a82e7f72281019eb67faa281019f2e7faa281019e327f6a281019e2e7f6a281019dae7f2a281019d36e7b22c1019c3727aa2c1019c36e7aa2c1019bb2e7aa2c1019b2e7b722810199b67b2e281019a2e7b6a2810198b67b2a28101992e7b2a281018fb67aea28101982e772a281 (cond (Nat.blt j 9) 0x10b95308055b14d88428101c8db8ded05204bc4ad3a8ab47bfb72192417676a06ba0fc865804de1ec321ff92c17f827601afdec03faa0e01b5da83a053907a5fd5d89ad4dd003717b47b365b8114123c1bdae840ba3f5921a40b06e729ca8148036e065c9ea18e5af403f2e4410fc94380489c29c66a1dc9ea4b041ac3f724a0192c741a06e71d0a812c06b6725064aecf290a81b9ca43a05ed003ee4d0101e99e9402a0c8c100a98300402a4c9c10a50623313e0921a70b05a883ee48601063b9ca42a0405af064f8cf02adaac3dc3d43f6a160107a0fda81805cd83ee50e0143d062a82d01d41a4193d6a4004310704cac1949a41e43f259601dc9e76b043f725601060064cdee825948601683ee54a0100fb954043ed48601303f710a01b96dc4b058f802590d81da6ec4b05eb83f698e010c18330a24b26730742fdda7ec4b0406796b506a07e00eca4504a1e41c3fb1da0167100ec745046019d5ac54893c09e49d6e5b10ec10790607a66657298e8116e729d28106566c2ec95c742a058df71fa92c100197b729c24163a742a04df9986d7290a81dcae74b04056d009543406e5710ec1b95dc4b07b710c24101994bcd04ae681a83fa9da01257c8b3400634c2bd98ddedb90bc4e4661e3601a02d590fdc9680593ed697c0dddc1aa1ac0b96538041804adf0198018f87ae7ac7a62ee 0x5ecc400dca81041d091601b51c2062ad20750018a400dca8605df418b1007210105c39ae01e8182b0fdb51805cb5c871a040064dd5800261948173c06a12e288981827640060d15d00321cc010fdc738059edce5a5818240c18a30618d51ee72a0e811a007901cdc18a7b93c72b064f2a0a810fdb938046a020620c072f727060808ec0061e019c9004c84c418a300fecb605cc1dfdcb83fb6e6010fedb5805d00feda10403fb2901711f4e17020187a061d81874061c8ee8ce9eedc8719048129fea821904186e0619003fa9d41fea7109045ebfa9d02415301242a713693c862a05e9d23f179f01c95c85fc819334a06f5177065f04886edc874905fbdbe37239d2c193c842a06e7210e81060ac02ae330060a807f37784706ff35bec181fb0193f064f5fb9da83a04032a0c8147800986300403218c0100a763304182e060903fae4e010fdc838045a89f82f03f718e01b9ea76a04e904943cd2f58e83aee721968193c652a04d8804646f3762066ac1861060fc183b060e4e84dfc5182d83a02dc2e4b942fd8d477742730ef0e90e6003c9bc9d841a003f7290100edca105184a066a0183e060f01838060d8df8df2cf2a0a8100a8213042c42d0b802e98c030e30b209dbc9b83a8390384052e0b50b20b400183a37a060d1bb1cec4d04c018b04ef76dea65329054b02c03e82cacf218a81)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x418b10dca858049a46d83729da0177657375be9c6ca4647a4768523521740b0419e706384a202066854e145563018418fb06237d0019e6241d1086ba72a042063e418f737b0686c18040611418ddec0067907062ad1cc906184b510b9213e96b875a04e00fdba505eda7fe4b04d7770019b41ad56b00a87530419bf09852180514f9068cdbc0029d0c0149de5dac18a43cdd509c18f1137853a72b065b69d6810dc853804365886011a5ae9ca8185ba72a043f6e5a011924f21790ac151dac0065b9497b6e1d2410fecb880436e14e01b85c42b040061b85f3b29d02414e9062a003b29d4172dca7ec4b05da1af81871060a4372196014e443a062f65769ce810d9520804c2402e615c17e6b86c72b0436e19601dbfec8a076ff2a281c86e42b0729ff92c173802e5710ac13c3fb2e6014f001e80fedba74904c01e881872065b9dd0186506699dd8193057f4f72e85af72a7f900ecba5043fb2a60176e00a73250403fb2d01060fd09dde002a1d0416a7062a52c81871066f0dbc02a589c15ff732ca92109049eee9fb12c10e41730dba7680656e9ce810f5dbfecaa043f6e5601b9da72a04076816b16a6870731ae11d9818370c1e83f729e0116e1395a036d2b91627297610f03eb012e42a41b00062d418b3062c4fcc4ac27e856e13816c07501d9818b65ab5a7132db9e76b05a9d2400164 0x12390639599d12ba1c18766ffedba40904fe55e0197563ba72a0418b962d2802e59441003983fb2ce013ed46d1ad064fc0062fd984183a064ac1a6c0ec2b4061c0ed8fd019704a2470062d43fb18e012f914182306084cfccf7a1fe92c1dcfe86a0437194e01012dd2c72fa9da811b65e11320ca7528041d40060c8192306990182606ab419bc67100b84300418b81700699448c182f060a41827dcfea8a04ed04c91ea6f74b0418b4153854ee10a81227062b44f82e32fa9d281cbea65a05ef87e4006594196336d7210e81061b83fb2d6012a300ac03f8200300dca840402ad1fa0609418f6068ddfe41aa0068e4c0608dff4ea43729d201ca6e74b0418a80a17b90dca658047bf21b9d2c1064ec40a40a5db8e74b042e656e10e8101ff818ef068e01a6f3a47fc3a2063adee81a5fd9fea1ae9d281b86c74b04186207372832653185ba42a040063c418ed0638c1864063e818b5645b8a887bc18e960029d854100a762504029d954100a7211054bdde3b288424100ba325040328c9412198018781837290e0100ca425051cdd4e90ac10649818735b10818af5b736a06772000194ea41881cc00699c57b833c1c3fb21a01001a7f064a019263a43ae95dca3a0418250699003290d410d9521805ecf21fa92c10818a742c06c0a102e1f292c100b874305ccb7ea4b040066fc372a0e01468) (cond (Nat.blt j 13) 0x418ad0629d24331b11ee065f06fed7210a81061a88c88cc0062b4197e06afc4fc0321d0c12a600cba71055066d41a432a2701978064c14a50ec1875b9dc76a048fc00fb9628049f803ee5901060fd4d43ed94a010fb621804fbd52a35be001969064d418a4065d41ab60641c03726141065c84d4a27d00dcb9004bebb6e5d241db9ea7b05ed8865d0281060c47dc7980061f8196f061f018764222380fc86ca74a041f7f729c2410fec838056c12cc0065e01935067e0187a065ac1aac12c2741264419b6063fd4b1a849cd000cb8770418273002dcc9412f200ba736043fb2da010668141c36e58a0100b965604036e5901060acef436d88601270b6ca72a056a80064e41870065841aa212226a267b96ca3b041e019a55a84f126d060e4ef42a028c0064a418a40f800ecb8504766c0a64270dc8638041836066893b000639018a34ad3e95a4340065841968067a0186a064ec1a7c0fc0f606aed7bd0c14849801afd00853200419a31eb1418ad0f395ba83a050903fc6f3b2e1d2410f7edba3290418ac57f3fe264776062802801b0183000192c061941936069dc3dc8fc032e614123b53f4e2edca329041831060b6e5728ec107d07b0fb064843980066fc1861064c81a73067ad0064c03cc5882dc8ec2065f4197b4273fd23706294cbc0141860064c41a72064bc3c83b019ea0b64f24f7 (cond (Nat.blt j 14) 0x1474064b84c419b553cdbfea8a047980066bdbecce8d81bcc4b42a7fa908241573006b418f4063c819e30623380c3ac1ae0466c86ec4b0418ed062d419e04f1060a419f36340018fe067b8cd98063b8ba819bf50e07b0620e817a061f81e41e819fa0ae155f841f11292818ba63356e56c067c85bb23a9da8186ca72a0418a000eed28cac41a255a40019b96f3362242e594a014b10689c41f047f0fec9380419fe6e157a0dc96380406a9121ec874090419b2065a818b11290f80b6521806db29d68100ec81d40063c4b2bd1c18e1066c81a61068fc2066c1ba81e4cbccf41f41927063e41d91fdaf91f479019fd067e55e94ac2a8193e7a20af00a0638019b12bc0638819b357014cf01a767f86f9061d1894ae419e40b96218052a65b29ca81061f8372596013b32fd0018ec068e862b800cba730418bb066b01a3b0819f757406589b901cd4e4ca41c01dc18ad1be0a401f8c19ba063c81920278173b95fa4b045ac18a3061ad4e6e7e9da810019292ff062e419aa06bac18ad06cd01aed00a7545045a90f019a706694193d1aa062c018ae0bb6c187432e3241ba0b80cb8658042a4032e10c10ac0a9568064d437254e0195c842a042e5486011e3b9fa75a044f018620a727f0019af062c419a206b8c18a516c062cc4f82a8e068b469c3fb6de016c3fb2de010a7139074060ed80c197e 0x51cb8ea7b048e83bf6e3a9ec14ad00db86404c001aa706ac56d5206acc19e61bf7ae14689300d884c418a8017bced41dd6cd6fc19b63b900cb967044912a15c030678deac5fccd4ca0c9a18f28ac13a91bb06294cfc006eb5391381df51e12a8183132018cf8036e19811c0372198122b125066dbfec6a05fb10f40069f81b3406706aa17a01aa606aa8193a5c1a275ef5819bd76373f32d3ae07050cc865b87f77f34b84b64a64a4065c05b0bf05cd6896815f819b7066cc19af4a206c32f0db6538048e05c1db8036dd901b9dc86a0418f6ffa9e81225001b2f065841a79064d41a2244f32d07706206a957a819b8481a7f06a841aa3008653704906ad019a91bc22857893ba72a0469c029c80c106ae86a15edca20904186d0e400b86510554ac865ca2b055adbf1df8e0659c19a8752a41b05add8edd4a81001b2620c91cc56e8e903c14f08ad70bf2f24783217e75ac001973066b84ce5b29d68186ca75a04bac2f0bf88a0197e00cb871055b00069ac1b21065d54069dd6f019aa7302fa06cc419f400875410402a1d0c10074202041a70069c8ea87e0d136470eca4209055f568d6841948420116106991acfb29d0641668eca41090614a906c10c36e18e011468061ed01bfa1ae9d681171673005edb8549047a64ee14a8101c843c419b137e6fd069901a666f512f0ab5767b57b17a9))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x51c59adff01baddc9f76b04490fac18214a43a53002e60dc1068b81a303802ea15810ba5428072979d2c1143fb216012221b3220069807ccb62bdcaf76b0419657299281001a2766200ca85204b1fc3f52273a823337a2a0378b9dca5a0402a646563f06fac02e54d015fc07c63652200ba6500419f3208888d6e171d2c1279b9ca85a0418ef1f6b5dc74a0402e14c811f61ff0fdb538072179d2c1229010e0d7f393ba62a04d676070ba16e99281671fea62190419e7272e3a9ac1001a2406bb47f40321950106ca8032e14c100cb8630402e194010678c937ddc8fe7b049d0183f06b885067c48924ee18a81cb6e74b064ed90a8107089ff99985a09d00061f87d01ae8067edee58a01ae22a624ac8acc21673f027313c6652b10019f631085284b95c864a043800061ec1ae57be066b5ee1ed9f8001d5080106f8589019f306af81ae006cc01b56916f16e01ab4138067c419e900b5302044f9684faee721d6816b5061942d484201063acfec2e550a0166d95ca74a0437254a013aadcfea9a04feea579d2c1060bc006ee93c5dd13b5ea8cf8029d08c1060f4cb018270608d3a12d819a20fd36a0634365ae066fc0401d81c2306add7dc258c420106ac81ab406ae088419687e17bf7bd5e65ba63d33b36d06095ff41821062d939819a02002e58d015ab0601854e97a64e34b3060e8197d (cond (Nat.blt j 17) 0x4186907389ae0fb41b744be00eca8705b747063a97141f4fc0188183aa14ca41cafe76a041849c89ec188aa3b21486412f312c0019290db9538042cd2a02d1a00192706f9d4aea179d2c106bbc8f81d818f906d0b106e01ac81ae4064943984b01b6f067fc1b6b0b70b506a88186a2b806db5ab41fdf3be063c8186243006198eac18ea0ac071b01c2542d071b81c2d6af360411a43faa12016a84273793f55723f118fa49a4d072449ac18e106990ce5d85306955bb426108201086e18072641b0495a6c0069c4a91b0ea0a30649960a4642a70b06172992810018ff06d94196b0659e16e9d28195ba74a04c1793a8068ec2550820106206b941a6b27ecb8e76b0509884281ec86219041e4006adc18f82ab0ff06d8819f206cf82e42a82a01a75060d773f9da81060e0df418bc07e070f81bf73ff06cfd9fc1c510fea85804fe4f8da810e8f9c183b3af0638d0841caa3b53bb23b0fea658042614c20123b00eca6704ca1cc21729d281ec6531907b29c4241dcafe7b06e77196811e52bceca62190461a2b95c74b05b0095424048ec254842010ea852a71b040068dc9a9e4740018e706af4182836d062b01b81c2e06f9cfbc1c30069a8326f1dd3a9ce810628cae8006af419eb2b6060a8029c84c1064b019241fd0ee3a642200cba2304e8d94ee8ac13b10688899069c006a8018e17fe2b2 0x12f1401abc06ad13b1ab81e51482610c201743a10b042864f6d8a81edca10904e9ed8b286c10019704818ab0af06ac3b2fddac1062b83fb5da01062cc18a70f5072d41c6e476072dc03fb294136100fec7507b2bf9ec112100edc710617b1d2812e485dc74a06e329da8106a952f614ee8ac10fed938043fa14e0100d8532058bc03fa1d410fed5380757a1d28100193f068e4bc85981ba906e9c1ba506e85b9c4803981ca6070fd19c3c43bc1abc0629018a006288187c523069c42e41e4fe0192c6c1bff00eba820403aea1c136f181bbd06ab01aa1069e4afc1d8b91f4ed1251ab101ce2008621004dc40219050106853f4018f827306d00193a0e1072841c3a462062e41b82e88c41801b01a78063dee179d2c1001938503e44fc1ba2068c81b7e0ea0e806ad4187d2eb06e81b802c81c8fc419256e2061cc1c2407917c061d518c2fc1c7f06acc18793beec753290418fc4fb070dd0fc1ab029090af90e874610e212e7721681b9dc75a051881973001af3064d03d44ec1b7e068b81b7a0e60e406ac418753ba063e42ec1c7b070d10f07a428cb9c18710ae43f6be061bc1c20075178061e41b7c6bc06e3ed0648501d3e10850dc36ea16012e30fdb858041aab2b9a95c74b05657d06da40190804106680bf8be76e39dac10af001aed064b82d41c75070b90d878c1f41b7806fb8d80186b)) (cond (Nat.blt j 19) 0x1067982a41ec1c613b506cd81d3006da999ca074941b640d96538042594c20106da99840150c081066ec1aba175066c419af7b5071070a81c26065ec196f77fb28424172116563b6396b3179db6ea4b041af406bc8693b2fe9ec1b82ca1b058c018367b2da8107b001ae40a0072070e0eb01ab8063dcd0648418f906bc1351206ad81ab406ab81aac069c81a6406e9c2e990a01ecaf74b0594edcac107394a941afb06a9c8237b6ca74a04cc03b21960153b642a04ec803fb214106cb888ba1bdd2c1276fa19681001aba00cba43040194c9410699bfb29c241068fdef91d94ee90a81dbea65a041b260db5218050fc0066b41ab3072841bc18e8ecaf76b04032e98c17d4bc18e8063904c81cf2072ac1cf406cb9fd8032ea0c107090de01ae606be41bf006fb1ba24eea0a813b8feca219043999e039c1ae8699065952067c0bf3fb29c64100a8713041be6fec71090492ea06006b8ee0b1c6c10c1d89f4490c76b0748ddb41d290086412041cad0019a22fd93db82a049f9d06dab67aa168176b0d954280656e9928100197d06f8d2941bf736b06bb002150dc10a90ca843804ec1d92d8b1c6c193b842a049c8ba43a03c13bdd9150fb1f6db9d2c1001977069f59062c82d81ab7241ae606ef5ad418bc062c03f81cbe071dd1fc1ce006be81c7f06fc4d941a711b32b013f066dc4b76fa9da81 (cond (Nat.blt j 20) 0x106d8cdb72e1d0241001c29074d47063c018e006e88afddacefc5b9eac1aab070fccda5b6e8e81001bac7a30729c1caf2cc074d418f8074cc1ca93fd06df83c41c77071d41c712287a97a70626f943e00da76004d9c1c6a22b0e100653020403b61c410c02a1d441623062e87ccee5fb1f061060f806a606fb41ba5ca75219048a01a753ad065d24f69ca8193dba2a0474aa7e474006e8c1c7e072980372a4010feda98041b320e6066ec19b367a67867663806cd01801b7f0fed86804cdb2e1d064106ba1f954dd042810719d76ebd87ec4b040071e4fb41b2d0e1641d6a06f99eb81b7c38506b941ae106afd866506ed9ac76e3a92c1070b18ee10a8106dc18fc6fd6cf6fb21a812bd066001cef06c847c4b06de01d6c76f1bfb29024106866096ba43a059b41c2747377163ba42a04606dac1898e86e96b818adfe87409041bba331001afc06fb08c8029d00c106098183037d06fbe5ae9ce811ff07089db0abc3b218e0106d99d27b27a062e16a489818a832d06ed80073981af80b406ee47a3fb29d24122d06db8183c068071acefc1b60071a41aeb070e41c37070cdde5cbc1a64edd0a811b83ff22033e06912e72606c8bfb2dd24121d8dda5d9e4ee90a811e737c1eb1beedba419076ebb12c10639dffc6e7fb1042415617aa0a793db72a064edd4a81061a80065fc197b63e2fb06be00 0x196dba4a055001d75069fc1ce17819e066306fb81ce50f7a82c71b0402a08541060b01b7707f06306788ed81a6e73b5d6941cf5073f41e41e81cf746b13f14995106adc3e5dcc1cbd0dba8380402a1c441edba71904013b06af54fc306acd13c0075b81a78072f970609c1b7207a7819bd3b1069a5cd925a0066e419b1073c01cf8074075073c91981bb413a6c43f34450c1abc53e85da74a041ab13cd001b7c075b01a76072f01bb254182506dc01e1c066ecebc1a670eca8580419ae073bd18d83f03a4f618a8113693dca2a0403290841067e41be1076a1fd01a2900ba5450419b26350e9072cd281cbcb579077c819ae3f75363b62391bf17e06ec418ae06b8c5fec7419043b003b1d1c1060a03cc1a76eb9dac1036ebb1ec1d8ec76a06176e92810fed858040074f81a687260098656055bc206acceb05d018a447c06ae4182e001a6516916a36206e902550c20106fab2e188641436210a040064072e81ce279f06efc19656be5bc0fe0c1c2906ce01a331f3072a019f172c676d8eca7a05f001c2f070c01881bbd0658d6e83fb65a010fb072e50b76fb2a28106fd43b2a0e014a90eca82805ae01d6006cd803b728c159ebe14e90ac13aa30a074e81bfd06ed42614c6013620dca758041ae618ef01a62531740b04dc4260c42014b083a521a065b6e968163e72e066f4037d232376))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x48ec1c2dfecb64904f0fca658043b29960100feca704a1ed47806efc029cc541470078f41caf3eb063e656dd0e81fea2109043b4e8003a8c9413f82c03a90d4163adb7ea4b043fb6560195db73a04006ee01ca9064f4dc4cb9193b6e9c241175060f418ec069f01e305c5001cb406ed81ca7064ecdbc1dba078d656990e8100ca76404406da81ba2464078b51ae56e90e8143f4c183906eac0076c01d344a806ed02f02801e5de01869129067fc1d0fcc306ec81bae06ea81b6e06da01ca33fd57f07799c98ec40329914172307c06506dfcf3fe450a4edc00770619c1bb20ba07e067f4fc41aa9067e59f1dd81d324a606fd01c2717a073f81cfa130709174632075f0032a09416b2994ca410c1af013200ca72105eac1cf527d69b70006ad19e18cb67b1da81baec76a04036595011c4cc1986d4006f067c59d01bff073d84a01cf24bf7ee060fc1baa0b2076067d4fa41aa1074a01d300ac0ad074a91f81bec1722c029d0841653a42b043849d85daec76a04188693da62a0436e99601072941a28001da0067ad9b9da0190183913f0699f6eb9d2c11770a33ee061886d849418e60019e966c067876e3b1ec1710885d41800060c019402594c4100d9634041cea060cc1b7e0a606a067a4ef41a75073f91c81bb2166068ecd19106895dd81e270962108041abd0096424065ae9d281 0x418b30085327041eb3075c81d3c070801bae7e6073c4ea568819a50dba828042b07d402a0c8410c1b72061c128508c1bfa073b5643a08e065001c2b3611356a34b206ab19fc1825001eaf074e1f895f81d6e0dba748052c41bf9061e41cea06fa50d8006c841c28073e87901da2075e81c3e0fe0ff5fe06907ab41d6c074d81d347e05b67b657c400372e8414bd072d0b073a0db860dba728052b88f4187606de81ab706f981be0060d2576e9281432ec7fa4b041c307403b2dd41673001ceb070881cf2063074b81c38181e71581d6606fd01ce5065e4a1ea3ac30eb55a01d764ea1be33800cba75044ac1ba137c0da6796754a8a85c42b041aa1019176dfb12c17f6069fc006bd81ce6781d6106fbc1ce0065d0500dba84041c32074a0e9d5896a86e01bf006fa81bec7721fa471064fcfcd9b1595dba3a065771d2817e806cc8006bc9a0749569c1d3d075b53841c2f081be906f8c7dc1ad5641920079900073841ce80c1df4641d3c074981d6c4e0070b81d2406fa81cbb065bce8d4f8e95e881c2406de0dcde98e886d01e67072e6169d0a812d1d448d2811e419223ab5c1e6206edc1bb34243d99d140006bbc1cbf070c81ce7073981ce85c1d3a074901d6a4be070b01d2206fa01cb9065b4e854f0e8de801c2206dd8dc41dec7acedba549041e6695b643a05e896886c0029d94c1) (cond (Nat.blt j 24) 0x166a1685396eb72ba85d74b06a575d2c1078bc1ba76732f4674676234001e3e06da018261226700670718ae76a168157766a6e7001d2506d984a088818f030194fec036e614100dba87041cfb23d00db932056662068881a380798c02594d8166a075c03063c41a7b06a9c1aa34bd63106ccc9990f899c1d7a074ac8cc1c3acb86209041da70ee3290e9001cff7c1c3a00edc9504484037258812f91fa3f3220072edee81a3933b2f500db8620418b52ff13b77f06bc01c2300ca423041da206b8c18260fc13d06cb41d23001cfa07185a3f0076e41db76c4e00372a5810739d8d91401a65073c419f9072d4f075b32dd4ca411939c36e9d60100dba74041a6a069f1180be81deb072d01aee2f986db75a05dc04d003594d01074fc18bd3652f077706ba01bfb0f56af075edffc7c40073cc1b34070e81db0248b41d664c1ce10679c1e3263c076c84c58c0a070e0fa4dc01ba0141e7d06c941e3c7b47b0072c41a755f96f80aa0dba8480488418a14780db8438052888fc1aeb2a12300709bb1d08241075dd5982941f81aae1ed0a6001cef078901b7c141d62076b84b58b06076b0f3e51f2073dc18bf00a742004c9419a4072b02d01a2a2ccb03c418a700db962041d3c0688c02594d01001ceb073f01d22073ec1daa12962800dba86041ce2281da7072e0032e5d41070b8efc7b002614c01 (cond (Nat.blt j 25) 0x10729c1ca5076807ec1823da6e74b0435a40db9438045e19809a47e91fc8880065841af3267070c194f5cac10fed658041caa075ec196107299ff81ca2072a01cac07426e6c193c27479cc99905076e002e50d012feb9da74a06e7699681070ed9d000729a4f590a8193ca42a075ba9d281066e01c354280c007989f064d04981aef06b8c1939065072901b099930a926c077c0914d67993ca72a043b29da0166823c6e406fa363a9da81001ba5077b01eef074a42941ca00682623d68c3949a12133b9d865a056e451e25ba06dd8029d094123106c8d2f4cf48cd3ea18b286c1002849915c018018e05690fc06ef0006e84cb16d65769d281066f56d7b69c4241065980079d01b7e064b41b6f077901e364d9e8183c1386a6064a03e81abf23a00fed92048fc1c771253656c03f6e54100fedb6055fc206ee41bb53ea13163b6b7001e7006de98fc8d81de093da82a041dbb060dc4cda841ab822c06ad01928071cdb00dc93204192200fed94043fa54e013ba07523800fedc604031d094193dc72a048a88a01b30112e19d8a81bcdbbd6a0ae889d8da4f298a812ea6632fd95ea64a05ab418e1101cf6001b70232071a8036a14812449cbe968f61b9d2c1066ac1cf3edc71090418bd0f02b50f91e2001e6206db018fb06aac7fc1b2d060a84999d01aa906ab418f60739520719803b6e941669 0x41abf2bd075ec1d7906c8ff9d4ca41066b01b38728dc9e75b041bb93a00c954280400669c1ded077c992bc0f9069840365cd01d9ecb7a041b2306206688c00d9434042817d0a073bc8ec86b67b29e813330689c1c7e072809bc7f7b23e9ec1d9ea74a041834d9ec83a041ce9075b8192306495d4f28ac1072cb67b1d6810f4001ce8076e41c7e28186c141d6d073901cbe6b5060f367a996817694b92a3001bee077065e003654d01301ea50ec2af07e841e35078cdab019753fd16a06ae881c18690ba7428042e9d0201075a01b2c0a01396e72a007097fb1d024106e9d6c76579d2c10a73740a200b965404006ee07dc1976761075901aea001da107890196e163062c039578c03b661412a7072fc69482793ae0709456bfd9ea76a06e4f28ac106ca0193d0a106dd88001e20065b0384a901b81cbc0a427e1a4075a41ac294b5bf37d07d281d3f06b941ae1060f887621a86b414eacdeffb28824118032909c100ca746041b746b56e1067c01da60789c1e250659c1939064dc18a93af6ae4e867f074e9bec1a76001db45665ae729ce810778c0074e41820060899e0e800074e0183706af82e89f56a42b9a17e06ac01e211eb07a072c5aa81de9076881935fec8749041ca07fc06080df06fc0065981d02e01cb307b07580032e5dc106b8c02e9d981079bc9e4196606c381caf072ac1cad))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x106fc8007d13d32007e9c18be0c1dbb2796fa06d8418ba06091ee01c293ef06a06fc767b21a810628c007e9418bc076fc1ec19e607bd0bf81d3606e841b7d06de5b1c1d2c06fe419ed74e953a041e7d2f07e3ecfa81a05fb86a257b1d2816f70fd965804192877a6fa62c57100ea742041c40077c41eee075541b7106deca941f7f062d98470067811e81c8be03881b87081c0633a58cbc1efc3ba7b07a6409001c35070d09c8ef01f7c07cd5cf41f7e062d41db81342f70e107ba5c902b8f84cbc36e59601074a803a9d0c12e07a3079dd9a01c09c462258b286c1001dec066ec1c01ee9401a43654c201069b43f654e010e472b06da81b7027e451cc1acbc41a4cccca1dec3fb6ce0121ea01ca4101bf10748b67f1da81079c598acf658a81068840072841a24061dc1df40748c1e6f079b6cf650a81b3da82a0767b1d2811ab2a400ba41d21069c89f0a849dde9cdbc19f26b9077c02e8263c1019ec001cba068cd1b257290a81001e681a2b3d862a0419ea001c2206cf41b6306d9c1b3b3a907da41f2272a07dac18a21212e43ad2a462a6c5cbb23ddac16f016fd9ec85a041c3a06f95cb5b99ca9b95c8db8dde89d40076f01bff3a607d981d7a066a4b842ac1cf947576d72d07ab41afe2be075f01b240c1bbc06ce9ca843a3140076ec1bfe7419a82e00aa073e018a2151d1db1cb01afd (cond (Nat.blt j 28) 0x42e41c4ad1dcc020282e07adc19616fd07bb41d69067e41d7b079b01eb3365075f59c81f7cb5c863a05ae6d7720e8108aa0b981ab2075bc19a30b62b100282f079d803fb6d01075e45f8407ac41ee90a0c1bd59b5cc83fae560166d075d81e6707ab8d81fe83dc18ea074b01d72626079942ced769ce81072b41ab8079dc1975070981c240628dc81df00078dc1de417b33e075d81a260bb0b807f00d9837041e7f781e62068a82c01df8282d41b7e06df01b7a06de1fd4036a0d817e87ae281e7a4be00cb95705a00dc96604acc9182fc19a4065f0527f0c1a204a854197e96c875a05f9d2bc1b2e06a981a81aae064fc1ebb001f68075c1f900298c80107af41ea16206b33ce41f94007e881d6e7e2173062e0824db419fc7e407a80f380076ec1f6517233500a754107fb295241b96ca5b041f7e077b41b6d7a4075a81b6f7be067e803b720412d3f037218a0107ecd7e46062cae57292c10ec963804d9419f47b8079e0700b6534040372d801062b0016832b06ff09c019e107ac41e75069e9a9daa038436e48601b6dc93a05ecc3fb6da0100c9c18ab43706fe09b15b89c41de006bf03067b436e58e017b05c192c07aa01a75069fd1bc1e3e001e320086320041eaa46d069cc00788958819bb069c81ea9001dbd06d8dee81e2713f32200d9635041b2c079b51adbec299cb83066e418a5 0x1001fb2106901db8076d81ea70c192a076c81ea54b4073bae9f712c106be01c6607adc19b5001e7b076d01ea5076d8a8821a21bb5712a0060f1aa89fd9801938068e98dc1db05b9001cba076d41801f2507bb41db376f07a901fe548e0ca84183595dca4a047e4007eb50781f23076c41ea207bb4197707ba46e0dec1db336d06cc018274f31c332900a8703041ae506bb42829729301c41fb1060a1a9c007880029d914196ca74a05e902e590a01001cb2601efd076ac1e7c37536706ca81ee57671b22819c18fb0a0f81ee7065c5cb41da92e30a0a01e7a101823382807c818797a2b96ca4b053fc1a280d96428041d711ff1b4001caf541ee4065b81ee27641af1c19002e59401077bc18f707be41da7079e01fb900ca845041ebe076a19f19f4182e07e9c1934b5ca43a06d71d0e810709761fa92c17387e74fa4fb001ea03c283507af8196872407bd0db01d700688030652c807d98ac4bbc1a2206aec1d7807ad98c82fedb29ce812b9001e7e34283307af0196672207bc81d6e067f819fc076801e7107ae85b8da81da213e7a4149b84859901d365fe630fec8649058d9fcd8e0036e54810731e55ef0608018f2075e81e6d0bb072d81ae107a817b9788197e0e3621070b41d60ea7fc4b04187b4a90090a0bc1eb806589bf81eee075a819fa075f01e6d1a33663382e906bec1d727f4)) (cond (Nat.blt j 30) 0x1078981a3c065b01db6cb7fa4b07b7f2e28107a8c3b61960187dba4a061b6dca81fedba09041eea874ba0b041b2a00817fb729241076ccbd18982b4007aac1fe0181f3c0c1b315a1101eb34e22fc081a7b069d81e693e506fa5efc507a8c1bab3250799d7d4007aa81fbf141f3b00fedc505380be95fc1b2f0a1d41efe066a02ddd91ee41bf7069801f74071f435fd0788000c1de107ac81dbd076fc1db75e60659418bb664edbfa8b040077b41fbb3a91e63548c32f73374bd401eae081f3107bdc1af406bf1ac41db50a0e0cb1b73807f80281ad81837001fba077b01ce63a831488237c2f64bc07ab41ca3065881e6307aacde81d321e5069c03a1eac1c2152a33b061a9ea4efdedd1c5be81836060882e438002c6ac790e9c1dbf2ab201f2b08183f06194e85acc68c9e9ab01cff00287807cb81a6e7a307ca86a878ce981faa07ea01be7079841bff069cc1c25070841abf0e4062a06073f89d5aac193007ab41cb90818302773bd1a23673a00e3001ea20738c7895e0907df41ba207f8dface94287707cb41a6d7a206f981e6006af852747e6073f419b5069c8de01ca00709018a71787bf07ea41faf06ffbb27ddac10ec9538041f2307c941d2d6af0b40b9b3dc72a042f85c4006f881e3c07ca41c200628c5d05074ade901a6907c8c6949d08cdab42c84c5ec1bcdfedbd09d41c600bd (cond (Nat.blt j 31) 0x10ed9638041ae6001ae907a981dc1e3507c98286f0789c28a6078cc1e2f078ac19bd066ec2a019b9065cc192f07c88186f077c43b65960167f180329d1015b76b1edcfa8b041e387e5060a43ae50a010a6061c418b196da74a04d281b65001f2d071078b419b307ad01e2f07c8028630789d8b41e29065b41e256c1fab6ab076dc5101dfd37c7bc06e6b96e000edc4204037290413c18ad0b87f824aa01f67001f2a06e6a8076d0031cc941077841e2b07bf028650a1f019b1078a419af07be01de767607ac01e25065a41e215c1fa70a0fd4078c72bb71e8100dca7104e6ba181df506cf803699141feda7090418a70eda658042c5fcee571cec107cfc0066078a81e66063f8183e06588287d77d85ca42a041fc3fae4a010edc858041f390628721b5d2c106acbb6bdd2c172f0ed9538055b257690a81001ff8141e22078f81db2077e819a007a841dfc07bb41df2063d81df6064e82830060e0dd01b41b3106ce4287577507876d77407cd01f2a061b01aae7e9179da6f74b0418c3b724e01c9da65a040697fedca7904dbc37290a0106cac00788d7077d41ee60a0bc03b2e84100fedb5044077c41de94faebdd2c1079ac1e3806980ff41b27feba70904007fb12341e3407da0f07afd3b8ca0b081eaf066b1107ca81bf506a9c1e75001dfd44d94196f078a41d7d62bfedb749058a41e67 0x1078e8506cc81b370a30ed65380419bf5c1ba6699771ca8195dc72a05afdffd7ac28b3067e44e41eb3002f819ec07ee01fb6069886068e01a54441ba35f32d6f000a1dc2f42e920798c1f6a57900fa74507b73e9ec10dc742804a8c1e7807da428aa7419c1f33067a028f507bf5bd81b2f07ec82413141bbb001ea53ed067dc3b6dda01063fadf72928128adc00a1c82d81f7207dd81e7407d9428a66418ae73d06106dec1b7d06a86ec72a065b71ca8186dc72a065b71ce810fe8658056bc2941fa56385e600edb860618f10ac1064bc3b6e560195b863a040079e02b0286806ed4f801f3907506ae3fb72824107b89a90361da81c6e075f5cc81eee06eb16ac1b2007e8c1a2507ab65b290a81064d96a000a3801e6707ce028a1066b41f22066be1d3282c107cc41ba96a807da1ac61b290a810636e36b40a1c41a2533407e8400a1802981f3356207ae41ea6079e01e6a1c28bd7b40618c381ed41f6a07de01f7c07dc803ae4d0106bcc1ae506be8780183a07ba01a81827071b01c68070f018e3061f7fb69d24134197cfeda409041b7a37596da72a041ba30c962180400a007cb41e6e67907bec19ae0edc768041e3d07cb8286f078a41e2500fa845041876196c721f692c10edc8680418b6066a01ebf06bc41f74067db71fe92c10e4ebfdc8a040078f41e6b079e55ac19eb065c41f6b)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x41d25062bc19a6b9ed76a07b67ddac17f6078801da90e3b96d72b04d946572062e1fec193107093f29c4241fed7109041baca82d71b05fdc193c0bd101fad95da64a041bae003f08d14cbb6bddac1278064e400fa0af078a01ebe0a0c8a0a0a81b6a0a0983ae54e01101ff5732068ec1f3c073f81cfa0629018a2434caed76a05d9c1df67e200dc72305e9000a2c03d860a0801f2906b99cc003b21c4107ae4282d0a0856c61fb712813ea15d8c1d3f7be00dc42306e4f10ac1003c41fad0a2ac2ec282b07b07df96b43079941c6272b3e772aca7ed4b05be01cbd078d83b5ce1cfc1bf1074ec1f790720a407ec01a7a6f00a606d064b83139072ac2a8183007fa01b2006d941f33001fab0ef0790b90a0a4b079ec183a0e80a0079c41ee107acc284292420307f844b5cf41e6106f98286506d3bc064b5cf83fae5a010028a707ea41eb107afc1eed07c801f7a5a906cec1b2d06cac3ae58e0106498407cbc1b6107f8ad729ce81130739c8da76a041e3c003a41cb00c1927067001837061f41fbc06ca0007e8c39c1caa062fc1cae16d06ef8ee4187c735b3ca72a041be75e41241f007ea81fb806206cd0192406f06306500287f07ac43941bc1f725a10a4802bc1ea307dd01c260a2d4fe4180389a079aca0682c18bd07207cf819eb1f2c87fa4b041f6d20f8c19f00ec862807b7f21a81 0x1001e6a5f5001e69065c40079a15b401a117e001f6c00cba870400a085ae800a088bfc00a085bdc007d9c032e9dc1001f6567b001ffd7b700293177f0029323f60029310658800a4c1fec007decdb4007cf929800a4ad8b4007dfc031d9141001f7c00c754504007de99cc007de4021d5141001fee571001e2d063880078b558c0078b002550881001ff9061d8007ffc3dc007ff9ec0007ffd59000a1901e261600a1a81f7306cc0a07b00a7205041f2307cc4286f06ebc1d3e06ed01d64075ab2d94ca41063cdaa56bc18380718418391c029c404106fe121403b61d41544c05896b81df10eda768041cbfb684241060cc9004e41f6c06ca7721c424106fccd00dc873041c81e35640369c8c100da716041b32769da81060b43b725601862da1b056904981de3ed8fa7b0400a3a81df613000edca2041ef307d8828657c283f06dfc28370a0e41ca0078f403729cc17360a3d018fc5403b6e4810659c85e9069bc1a6d241fba07dc018e122c074c81d2e57e0609c19af070c01828060854901bb806eeacf258a8106094037218c10a2eca0ec081db2343a8e07ee8196906ef113c0078e1a0a0e81b7ac8ed76a0727b5da8144192c12e536ecafd7b041b3d076b01f720e6004981dbd0a306dec196407da41ced0028bf077ac494036e58c10a0d01b740a0b0282e5e0069981fb107d9c1d29) (cond (Nat.blt j 35) 0x163a00a4103041ea5560281b6407017c072e41b3e0030a1f81dfe645ac2969072a41e9cc41eb436606d9c2ec2a7e57a0a59daf0cfc1b630edb93805b8949401690a59c1ca70a5a41ca90a58c29650a1b0282b0a09c1ffd070a44a8b16116e067b81efc078c01e2c079901c790a6bc287c07ac81dfa06d849b81b652b30eb653804259082011bc0f100eb86407723e9ec1632079facf194a8193b652a0418fdebfdc6a07aff6a28106c9ff69082410029390a1885a81bff0a4f4293f069a43e41db00a1c03c02872077d81b71069b41d840a2f01dc6cc1ea4071b5ff83b618e0186da75a0400a1bc1df3069a81b6e0a8ed1901ebd06dc81ea16419ae06c9ae7b61a81008abb6ff2ac1008a3b7f2e6810089bb7f2a6810089019fa0088c6c002222210088419f9008807cc01ffedfca8a0401fdedfba8a0401fbedbfc7b0401f9edafc7b0401f7ed8fc7b0401f513b007d039001f3edfca7a0401f1edcf76b0401efed8f76b0401ededfcb6a0401eb12a007abb7f1da81007a3b5ff12c10079bb73dd2c100793b63dd2c1007881ceb007846a401e0fedba790401be1b8006f7fb71d241006ec6b001ba137006e7fb61d241006dffb615241006d7fb728a41006cffb728641006c7fb71c641006bc1df0006b849001adfedc7090401abfedc4090401a907a9c01a8fedc10904006fe437250e01 (cond (Nat.blt j 36) 0x5ae4012506c883c048c1afc0f306e901a3b06af9a9c29250a4858982abd0a0c01a41eb90a5f990edb85805adee371da810027370629564f8005f82ae80a5f81cbe067cd60ee075fc4076fc2b96b96915903e0186c853a71b041baf0a8cd98028b007d9d94e9c2c15a7060a4017b0a5e41cb94c2a9d84297b072eddd43ac1d7c08bb81ab10ae0b906dd419ed36a073803a01ce86bd07bf029bb07706b43e22c003c920a90e50ea5e417a0a5e01cb80a5d8297a241bee079a41e73072fc1e750f50a1882a79061a419ff0e80a2cc2f42e02d8287f070801d2d07395be01c6e57607dc1c8c2870068a818a61c1efb076cbfa76a057a030625e91f26af96dc74a04eb064ac00286b068853b72b043b614e01005d029740c1e63303916f829700ec079bc19f90a1e5bc81f6a079b4283c071a1bf41a240628028c2fc18630b2072fc1be80ef0e20a5c81cb273a27662d00964260428674a75e33a76a900a1720a5c028a5078941802072881ca006185ed42941b6e0028a406e8c5c4296d081e3407bc819f60a3b828765600719400a28c1ebd06df02836203802aa357f07ae41e237828b91700a5c01cb00602210a5b01b0cc860a1d41c64060e428a9081bf6433001eb80a2881ebc06dec283516f0a5ac707889d0a2e02fccc450a1d01c63060e028eccb8fa7b041a82a7f079c43e025504201 0x403b69d41da7fc4b041af20a42fd001c3f06cedec401620a6b01c2e0a6a829e20c4cc1deb07ea01db30a5c81c6a071c01ff60a0d8283208287c2252bc0649c00a784286f0a5801b65077d02c02a02dc292e4742a71ca942d400630edca880431382220a2cd4e0292c063c159018a9076c03d4296f2a518a8c282f0b100fca4504013d0a1ac293c077c019220709d2b41f7d077881dae0a5b452a10f50b10ae00db87306e9ff12c1063b0282bb86c42b04007de41daa0a5a49fc7dc3bc1d780a1cc3fcacc06cb0a89003721d417ba1ee441bed06fa418e32429b70a5fc286507fec283b0a4d85982a7706ee53072ec1ae706bb49ec8c82a439003f29d4196d843a041fe90a5e618f1cac1141864063e47e0036e10c10619803b6e1010a30e307da81b38075d436e90a01004a47cc28a427e00906f8428e213200dca75041cee079fc28bd081ae463006ba83ed8d11c41e48fc040706efc28e0073b52fc1e7e13006cb43ed7f0790c06af53bc8f88991c161381376c607ea41a28062a11e99c19076802bc5f82a2510283b0a0c436990a01ca6f74b040353b029a64be677fca6219059dcb6ae0a2c01e81ca306b8402c0329d0c106ee428ba079e064e912a06c9c3d57d83b71d201079bc1e09a9286dc74a0418a00a4a01fa707fa41d660ab8018e963e0a6843b81b01cee862dc1b05b12e369da81))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x12600be7a5073ecc84036e1c4116c13e753c40b043a21b71d681002981ebc1a357c0a5c1ed818ed07ad1ee04e41e284a40f40e6001eeb0799c1e6106599e803a42e40581a970740a19428ab0a1f46c0297e07598293407ae818c1b37081df21429b1001eb91a007ba42a6c874c40b041fbffca74090459019620f006f80394384d074b178429e2002801c120660a29c1d620a4c01eb606ccd5dc1b2d4c28790aadd5e82861073f4297a17d0a2ac297c0ab945cc28391c4d44dc3bc2a65078f01a0180369d4e01074bbf1d4ca410a1ac18eb0d85218041a2a2c5273082a7e2428e05730648419200018f896b853a041dfd063fc288007a06a3018028a1074f0292a07ac01b2d655c41b273428730aac55d0283b073dc297417716d0a0cc1d370a32c70ed9628044170074a02aac0639818ef85db72a061771ca810a0a01db30ea13a0a2b832ee063cc007af01e38078c81937063c82e83b6e5a01001bb196dc75a044d81daf17e00c7525048b48b8029d48010b10a6c81cf6002932067f518818bd0a6c42966073bc1bab0b013322b076b00540329d1c1785842a370a7ac29b50a6cc28790a0bc28270a1d41c3f1740a5a85e82af60a5a01c3716b284fc1b2107ec41dbc0a5ec1c73071e41fff0a0fc283b00fc875041ba6068dae1b712c10b60eb86580498c612000d874304aac3c21b69ca81 (cond (Nat.blt j 39) 0x41efc1bf0a5d86c41da807ce01fea07f801bab6fc071941afc6e90feb858042a30069ac6bc6c6e3b5da816e80a196e7aa1681776067e8007ca02c81d01d7f7c2a3d0a8ec1d7d207bc28610a0ec1e20077f019a31261dbb8ec83d81d3318297207be01c710a113107f986946a029bc07086e8b706c1b87dc4b044803b6e1a01863ba2b0401b007bec9cda0a8d81d2e541bc28c1cae07ca41d7f07cc46d41fe107eccab06a1bcd5c1bd04d068c2e8794bf82ec3a1dc15b82dc0077e81b81d790a20ac06dbc1ef21b60a5b01d7e07cc01fe007ec8aac1b79060f86884a50a01da22ea1a64700180a8d81d7606d075e02846b82aa4446f82af60a6d42971071b82aee07efc1fb707ec41c6a06f00fca7704296a12407cb8ba01bad08183c23c42606d946904bd1b80071a0296907cb41bb006ac46901faf24312c0fd2dae95887bafc76a043844a4007cac1baa2a606abc1fad0a8c028ee0eb31d81ec8036e9cc112b0eda858043b6a12012baca85329041fa16f36e4067edd0b042c1185e000b107180296107c94a801aa917c0a8a83b2a120156f0ff074c419280b966f6f056d85db74a05d0f042c1067d848c4845d0ad028e50e2a62dc1b06eb71da81735002ac80a8981d2a0a7e82a24741ec5f81ee90ac9c6a01d6d0a4ed6c81ee1074a16881a81b3e7b71c6881d3a0a4e72dd486411428e1 0x10a6fc31fd2a873606f881c2206fb01cb206d17b0a8bc7c06c0d841e2195dc64a04006906ca41f7f07e8c282b074888a47f01f6d070a11f4f0a2887c87b86b994f1cac100ca71305dd4206fa01cae06d942a2b7300a4e85cc2aa80aa9058d795ae8012e07df06ac1b26578077ac8e81cf70a8981bbb6255ed33c06698613717d0829390a4bc1de1121006b05f01cfe22576d0abf82b281f8069d618b1c6c1962c71b0657618a810fe004a41cfa2217695e86201f485dc64a041df6076ec1ca5102aa1069c298b1c6c195ba62a041d7d7700a6a9dc5ea049400a3b02926078f4197b1ad85dc42a04012356d07ff403b729813280abdc68430a4b429270a7f82b610728729b5d2c10e0001f3c06fdc1ffa0a4ede8850a4c5da08a2e5b1d2c112a076f02be60a9e16c01af11819f90a1b89d8792ebb5da817a7dca6219042f1807ec597b068000eba840431c1973001ff40a4d5df02af507cd81bf10c1b302c3aea1601003e003b2a10106e996d82d81a2e065bddc43b214e010c3ae14e0103aff2a2812e7cafd76a072175d2c107f8c00a485ce06f01f2c06f9c1bbf071bc1b260a7b01b2d0798842c1a27b9ed85a048ea14f5cac11ad03f71c4241dc8f76b0614f1c6c12f500bb01f2f0a1a028aa0a1981dff06b88283e2210eba768042a650a9846a428371ad0769429c3b72a601ebfdcaa042972)) (cond (Nat.blt j 41) 0x41cfe0bf0a7fc28ee07ab41a301b31a30b300313e070844b42b403f29cc10ea0ab983fc1fb30a99c1e2f0e30a7f428ec07a9c1f7b068b88c06c46842bc1dbe0ae005b029090aacc29fc0aebc2ba307e881cfb077a419e407606fec0329d1411621fc0a698297c12a07de41efd07cacbdca741905ea898429f867ddca41090440ab902ae2078901de82eb6aa0eb8638041f7007dd00259490133b5f8069f81e677fa0059830a7d81f7c63d073d44f47dc4941f26077d47182ba90a5dc1ef80a68440700aab41f82b7d066f81c41bf50778c19b30a4dc1af3066f019ea07db81c8b981d0ce88c85d42b042930001f09c02b2d074b480a8f81e26261063902ae10aaa47d40371d1410a3e029740a4d09b8da82075a028a60a9c01eb100588297d06c06fc4485af4fe3f729d241dca7409041eae0a9b44903d81b8cd329ff52c1c86d42b042929004f41d49a41d260a8d41d2e0a0dcb0aae82aa20a5a028f20a5881a3a0a4f82a3926800eca86041c61072edadc6a42af506facda0cd08b030a5dc296d076277065b0d8c3c8fc8cc018ecdcaf74b051a4013a0a0d029650a8d81cb96312640ade41cb70a4ec1c98cc7ec7881bed00ca703041e71127079e42bbb95ba63a042bbc96dc43a040298c9c15af0a9dd8869c2c1070e01db40a988bda1b710a8106590dd468801330a0b41df007e941fa1 (cond (Nat.blt j 42) 0x41fbe0a9f8cd8ea8039321e346d5a25817c2ba06bb02a3907f8c41e90f7b9dca7a05ab4e8c1d2f0a1f129c19f0fdca409042a613a707e8c29fa00f21a1b21951c2a3406ffcadc2a3607ec02b356a8dbeca6a05aa82a7b062981fa30a8fc19ed0a1d41cfc07498cf88c800903be003079b000c2a3e0020abd004525541ac0a0901d790aca42af10b0c029b50a6942c340aa98dd1a94d85a88fa429f50050ada00182aa60070a99c01c2a6c00c07f9c02c1fea00a0a2d40249fc02c68c1c3200a1a20ac0091a1070b802468003b29d0100717e0eca758040145f14a00105ec3b29d2010020ad80026b344f84a83d42dc1e350abcc2b3528c078cc794e98307eb89c89c42a2807fb01e3a071ac2bf40a1f028740aecc2a2e0838018fa2fa4e40708c9887b54b00081fad0a89cc0f40abc81e320b62c4a41e3407ef428f607ad42f01a387a34671bb1ab0bb00b0b5284a05984d47942a380c287a0a9c01e38243b02a260a6e428f507ac018a8239ca75329041cb00a88c01741429f6243c42aef078bc1c232f6126078c4ba42b2d0eca9380458c1c260b21c2aec13907ee49989d41d2293a742a043e9d0e01071e01c6c0a884286d0b90a3c01eaf068c82d46d40170143b42aeb078ac1bff2f2122078b4b942a2e1600708c2bc400fca71044d41fb526226107cd42ba0082beb0a1cc286b0aea82a25 0x10020d70a3a40118075ac010c0a2ebfda7a04008d309840082881b3b002101e740020adec00a7402a9b0a8a8fa400c8802a6e3b29e810062803ae19810044c03add90100307407323300306e22f00348fa8018b075b00141a41d6f0041f506c86eca4a040087cd7001dc1981d4a06406b1440700a2e81e7f4e5068b82b330600aa817901fe007f901ffa0aae8dc8f980181983b194e010090a8800202a290070a8b001c1b403b1d9010060a0a001819003729d810040612600030a0880082ba0001b01a580673472330aa985092dc1a202c2a722a7073fc01e359806c10623e31af0e0a2b41d6c0a6f16ec2b3c0a1fc1d2400ed76404dbc1d2f2261f6124078cee3729e81007801a550c03f29d0121ae01d3a074a898cdb001be3d34581dadca10ae83b290a01074d90dc1d2807598b90da82a20260082b360609c1e2e0a1cc7b47e08f81d320018950a79429af0aad8d9800603de0631bb1060a1fc1e684ae067dc2afc00ca403042a6827d073d42a7c082bbb1660a7f5ac01fac0a88c02d6ac1d60075f828f207eac89c006135d0c2b3b0a7a43b729e013a6163074c81fbf0a1fd6f81e640abe003df386d9b29921417d0ad8ca9c36af3a5074c4287e0798d2a419f20abdc40a9916a01fa6))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_case2Proof
