import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  h 12 13 14 = true ∧ h 10 11 12 = true →
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  ¬ (h 11 13 14 = true) →
  h 9 11 13 = true →
  ¬ (h 5 7 8 = true ∧ h 6 11 13 = true) →
  ¬ (h 5 7 8 = true) →
  h 0 1 2 = true →
  h 2 3 4 = true ∧ h 13 14 15 = true →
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  h 12 13 14 = true ∧ h 10 11 12 = true →
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  ¬ (h 11 13 14 = true) →
  h 9 11 13 = true →
  ¬ (h 5 7 8 = true ∧ h 6 11 13 = true) →
  ¬ (h 5 7 8 = true) →
  h 0 1 2 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  h 2 3 4 = true →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  h 12 13 14 = true ∧ h 10 11 12 = true →
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  ¬ (h 11 13 14 = true) →
  h 9 11 13 = true →
  ¬ (h 5 7 8 = true ∧ h 6 11 13 = true) →
  ¬ (h 5 7 8 = true) →
  h 0 1 2 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 4 = true) →
  h 1 2 3 = true →
  cupCap6 h

/-- Part 4 of the decision list. -/
def H4 : Prop :=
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
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
  h 5 6 7 = true → h 8 9 10 = true →
  h 12 13 14 = true ∧ h 10 11 12 = true →
  ¬ (h 11 13 14 = true ∧ h 2 3 4 = true) →
  ¬ (h 11 13 14 = true) →
  h 9 11 13 = true →
  ¬ (h 5 7 8 = true ∧ h 6 11 13 = true) →
  ¬ (h 5 7 8 = true) →
  h 0 1 2 = true →
  ¬ (h 2 3 4 = true ∧ h 13 14 15 = true) →
  ¬ (h 2 3 4 = true) →
  ¬ (h 1 2 3 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 2 3 4 = true ∧ g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 2 3 4 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 1 2 3 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1


namespace OMACombCase1


-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1
-- Credit: @dicksonsam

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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false)],[(2493,true)],[(1400,false)],[(18,true)],[(564,true)],[(3567,true)]]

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
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> decide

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

/- ## Clauses as bit masks -/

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

/- ## Resolution on masks -/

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

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/- ## The certificate stream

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
  (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x43965ed952810a9741804016f1341700fd13d0bb1720fe1600bc0bd0be0ed417610a043d1aba97539061d658ec10e8dca963904380013416a13512f16b1371380b616d13b0b8681a81ac60ed0ee0a8742804032a61010ed0b8161987b96b044fc58f6d9442410b7164163005944c05984c84cc2c459c5a03d418c2cc19819cf102d038c2d44fa595042411600c76548043f8012c16212d1271630f012e12f1300ae1650f11661321331340af7c2c321f65ac10a8c8db97a043821f2e5681064d965109076594c24106400b9651044d52064974b53b041944d44c8198d317650a0419aa5ed4ec1066067068069829731a041a81ac1b01b400fc0e51250e60f8ba96439045ba96109040259050100641030400fc0fd1330ff12007e1341350e2136122124402800150c1c14429c1a0c004310004010c4081dc74309050dd942810f1843961b050dd946811330f84328040321d18100f8744041c21ffb5a81061003c04983c43ac49c2d03c83cc3d01c84a04a42d44a83dc1cc0261d54100dba950421d0ca010719875309040150404198751090402a1d4c1009865105e0c8654805306406507dc8dba7a04197b594c241edb5309054076531805d2594e81a74b53b043c03b8329d0a01dca9759043f2a62010ca9828072bfb5e81ca7fe5b060a594681fe531090432084201d74e53b07235d0a81003ac2d82c03b01e42e02e43b43b81e82ec2f02f580ac0610cb9548041a03cc3f21d2010e2281943c723fb5a812bb594424111b0ae7212594e8166d94c4241003941c82c839c2d432a552011c380800db653045001bc2bcd0e33c741f0ea311427531a043a11b95310906a1ed96c184a953a0432ea1201002942f029c2a42f82ff21f6dac1c87d65b0403b6d941ed654090400b607b0b70640a4000009f042e01902980261d4c1004210204321d06014001d5040136d9504241d65410906a5ed96c1ca9d65b0432a5d201002b01dc1e01e42b42b82bc1ec1f4021d5141075432804025d5001542961b0772550e41742961b04032e55810c874280432d50a01c87db5b07b6d50e41001fc2801b01b42881c032a1d2010a87418072b6e6281417530a06e61d4e410018c194036ea001a87db6b06a1ed92c1edb6439040781d1f641d4000017c17c1801841d41d832ea62010fedc78041881d94c201875964b061e50ca81875943b061da50ec10ca87280431d4c2010c76328071f6e5681c75db4b071f6e5a81edb410907b6d0c241952b41b06596d0ec1a95b43b061ea596810ca95280772a592410077400000fc175f009876304c0ca98480772a5da41080000000f057000002f057000006f0400001fc1000008f0560098765043fb726010fedca8040372e4410098647040261d1c10cb98480432e592010a974280661ed96c1427651a07b6d94241b65430906e5944241ca9db6b042a59520100000007c1000004f0400002bc100000bf043fb72201654310906590c42419843109043210ca0100c87440723659281879654a07b6594241 0x48945dc325952010ac17727106626b1e60b70cb65480499c7dc6ec1a47d46d47ec2983dc87529046e41ad0009c08d49c47f88f86f09c89cc7fc1e81909809877261d6410a70fec988041946cc1ec8123124eda963907aea58e41c96eb3b046a4781a0feba8807facc864159aa95b32b0438c2a402672682332341b326926a23723823907f17e1b0007530204321cc20198732190401d4c98177b5948641343e02c06da1258ca8187a953a0612a54a81ed6321906e54c8641952b61b072a758ec1075320807b6d8424184a932a04ca584281007ec8dc7906888e4794a0fedcb8045cc6a81e9d2484281eda9539041c81f3136a4a8148032d8d41a92b31b0772cc4241007e08b87cc8bc6f07e87f05e88c08c46f43fb712012311fe0650bb068987db6b045cc8a43fb662016058c7c85a612594a8106a074069ba93219061d64cac1075210804187ad948641652b31b0713654a81c8feb6a07657acec107d06307531080401ea2201eb2211ec1ed1ee2222231ef1f11771781b1005421104617d20d1f81a21a41f7b98653907b6d94641372a36dac10a865480401e41fa1bf1fb1a81e61e71e81fd1a91fe1671610bb0a71621630a80a9ed65319045b02a44e87c001e21f81e31bd1f91a61e61fb1a700fedc40469c7a05905b81e06a372a1d6410feca88045cc7f8321d020112c0075422041e403f2a1010631b37c9b6542190759508641542631b0458aa1f596c14058c3fb6a2010a2169486904bbb6a586412f1f6a5681007a86d46bc5e06e04d87b05e44dc10c8420117a586c002595081126ba9521904ab653219040254c8010ca9328042078144e41b8a006a05c45c92124062ba95319061254ca81007806945b86b85bc4b41d01d44d6ea58c6411872801be1a316c1aa1ac16d12b1310db6548044c9d254c281742931b05d2594a81749520a06a56d8ec100a953504185498c4281edb63190401b417f1b51a01a11a21b71a41a51a616506adca9619046c01a018509d4c2811aa4469e10a586c1006c05ec5d46c44f85f45f86cc4fc5806806846886a659508641ba96519041b05a6e594c641b96421906596cc6c1eb96539043ac32a59201cafeb9a044bd0ca9eb3b07facc424117bdca931905094c4281842931b0432108201005ac6845b05986884bc5b85bc3b468c6904c05c45cc3e0021d91410f80764328043b561210054303041bca0ed0fc00754120401d904811220076422045d0015040c1068875a93b0661d84241ba93109049642931b044dc5b05c8013f17516013a1761231611621631781241790e21260bc5b721d4e410bc0bdedb6539043e7b5950e41) (cond (Nat.blt j 3) 0x4cb8cbcab4d8cd90cc0cc85e4b907e42b0b9ae61d8a4133806eb9862190441ed16300db655049987edb531904720032633c32732133d3292a833e33f32b13032d1740a76548047d0b83ae61da410aa13f0ad1600b01b3b98651904c9d946813310a8732804a987b53b0713618a81feb53090761bad6c100bf0cc8bf4bdccccb80bf8bfc9f8cd0cd4c84b84498b88cd8c8c5a8b8c4cc01508501007421404210842010c421080419589653219055007653604b8c01d4c90100753220401d8c98100c765404b8448962e35c7b6e5950a4117b17e5c6d449f13594a810fb26d0fc23e441a570b1c4db32a0432a82aaca8d96b0449c4a802ed32326f3253262f213b00a876504ab04d870badafeb9a0550fda8480448e12994a81223eda65390723f69a8100bfced65eb3b06196a4ec12331fe00b8cbe4b90af8be8a9cb98b9c994becbf0aa03b4aa4ba84c402594cc1ba96539049f9627c0ed27aed965390565c5f9923b12a0ee0ef876932b059524cac10ee0762108046c4abb1f6a5a81169b9652190658acc6c10beda9eb3b07b6a4c6410feb988041d9482010ae167529310a0402ea2af2eb2782b72b82362ec2ed2790be2ba2bb2bc23726126216a07541080432e5960100ba967041d2e9950e410722ef0f30c841080401d50081546210a04926ad987539045d85dc99c2e0994a8eea1d4e41da8753906ea5886411751210740760f3c4d962a048cd518c4281071d96eb3b042a42ac4dc2b402bb2a62bc2a82a92272bd2be0af26b2ac1b70f31be0a75308049c41d4029d9501272c7da65a041d01d41d82c9027900a9654048e802a1d0810a95308048e81e4ab6e614864107bdb6542904e3f13614a810b7ca7db6b0403ae194100a8654043f29d201cafeb8a042a14ca01cafed8a04bd85eb3b0402732a927426e2aa2372761f52ab2ac23807d23927a0e123a26026200a986604907d0adc7db65a04a901f48abad950a410e1654b32b049b08bc3941b02e76a7adac10fda988042e76bfada810bcfeb3209041f828002a026b2652a122e26c26d26e1ec2a22a322f2702712721ed0b82310065425042b07a04b7b6d88641ed65419049d47c2552d8ac12712211ff1bf0af1e10b05851320eaa9cb65a061258c6816dc0e679fa9cb63a0418018418818c023d2792262641e427b22706c1b61ed0bd0650660b70e106707800db635041a3b6cc4241008fc9d898498c9e09e46f06f46f8490027423f2392752222602612621e02772232782642652661e1170 (cond (Nat.blt j 4) 0x1104b89df6a7ad6c1964b53b04700f9cf84ff4ea8fa0da0ff8ffceac7c08d01f84f82b89bc4fc7ac2a450af182ab136d4e8100f90fe8f94efcfecea0d98ff0ff4f80ea47b88c802a5d94113b26c13c0e2d96eb5b042a3ad4c86412bf00f84eece90e949acfbc9b89a403f53e03ba3f63a33e13e23e33613f73f83a43f93e636222d2f22f33a100b9643047087421804dc47e8ad0dccbe01ecbe8bf4ae4bf8fa8025d08812fe3650ca942804bf8bfc7d6a52d4ec12ff3202e6829431a042acc88c8cc9003b83ee3b93b33ef37c3ba3bb3bc33a3f03f137d3f233b2260ae33767721d8a412ae17d33536d0fb1e72f31ac00ed65507b6d486412f216e073974b52b0402e588c107800d54350423af33d33b2b01ec0b13e10780ba00ec4f9cec8fa0ecced0ed4cccfa4fa8eb46ecee07fc7c81bcebf2a7552c10a9432804406e07d87a962a047a050710ad3bd0721c2d82de5cad46c11c8241f01f4a07e07f00eb0f88eb4f8ceb8ebccb8f90f94ea06d8ecc7e81a8eaa1e594a8108721080481e40a93b9729651a042a5cca010b00b184a972a071365ca810fca848041d01d765f94ec107507600ee4ee8e98e9ceecef0ef4ea4eacec652d94e813adc8db94a04bc8efc03b637b3b73643a23a33a43223b83b93653a63a73a832316800cb9860432e1d2012b30741bf00edb6304bf0025950012e93bb1bf2ea3ba1e1654d884281b96530904adb6d94c241132370987d65b04784c84bc61d6d8ac11a31e12f21a71c7ecc84babae54c241539610a04893fad8424116f953b61b045acba83210860100db0ea0cd4dd0bccea4ea8cd85ec6fde2e52fcba9530905d254ca81e653219076a7996c1101d8bffb658424120310c820118417900d94e84cb8db0bb0e88e8ccbc5d06e05b40310c90116ec4da93a06a4ad86c1175165749320a054c9842c100d94cfcdecca0d98b98df0df4ca45b8dac6c8e88a881d94ca013cddca965906ea5942413c7a8cf909d94281676dbb56c1076510805d36d1f363b6d44241ed5321906125cca81381908e6a1f54ec12e51a413deda965906a4ad46c113d00db4ce0db8ce4ce8cecae4dbcdc0cf4cfc6961e594e812a724d85536417000cd8cdcce0adcdb4db868c036e59813681e200b9653072bfb6681cafdb9a045af6dbf96c13ff94c86410c873280765b94ec187a963a04032b36132c36232d 0x52b50b138938d1bd1c13912c12c8be1d79f3ab46c4710610ec12f00b6540040261d0c10614e9987b64b04fd2a5ed52c106017416632f0fdb988049fc1985f859c5d85a01c05a7b550864117606ec87d54b076db94ec1c7db94a0650ad46c1009432004394bcaa52d8ec1a93b51b051983d0321c82017dca4c4281431650b0404794af47a47443d47b47c3fb4b14b243e2e737a3682a42a52c3fb69e012e20feda98069f6e5681a7db65a050d49bcb990b9184180c392da1e590a810a7432804d2fca96db5b069f6d9281134135642b51b04046f4a547046a4a64334714733f14a74a846b4344354752bd00ba963040150c80100543220661d50a4136c0643d0c801950dc10db6538041841a21d258ac14a926207421080401d0c80112e2ef441804a50c7d964a071f6d9281c7da94a0428828fad5086410a9360c7db54a050a832a5ca011240b7643b51b05ca50c681010f51cd0e11d1085184efd1d51d908899d08d1dcf80aacee8ab83c0c3e61ed87db65a0432a54e013e600c752404031d51010ed0c721080431d0ca01874953b04fa89e440f23383e8872961b044fb1361ca81010b91a8fdced51ad1b0fe08f4a843a43b83b0984042d4693f63b446a46b3f723c2a0532961b040254c8c127b33223e0ec0e90e6011950a9198fcd0c50c90ccec51a0fd0fd4ec8d9068d0b031d4ca013fd0f6d9502411e63b61e83b83a10bf0be010b109d18cfc1194fc4fc8fb06f09dbad950241b654209046f4afc9d8a802ec042943f42a4244603ed42c42d3ab4614624253ee3ef46342f4302772e033d2e12bf33e2fd3fa0ff26a36106b2343a6c97db6b04a88fa08d0ef119c9acdd89c8b911985e89b460af2793ff27713543b0c9732805090dec2e09f61254c6810b82bb3783b1427310a06ea5cc6410108d0e50910e8f9d09909ce950ed0f08b4fa50f50a89c43fcbdcfd0e809f402e595c13600e00053211047ee61d4864100954350401d94981162590c50c8b12742deb9651904c42f2ac3bfad946411f337674a953a0769fadac10ed3750cba74806e9cc8641ba87519071369ce81327510a042ac042b37642c42d1fe3fb2621380ac23b659464100965130713658e81dca951906e58c86411e600763200438403ee4243ef36f4254261f73f423b0b00ec0e01e40e2ca9db5b072a7f96c10af0bd962b51b042f858c03ea3e44203ec36b4214223af2373ba0a73e633d33a283c43c863741ec))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x153f57b5285665684e657d52957e1250fe3eea550e4100a954507b6a55241a95b64b04efd4d93c8da97a05484036d91412fe5314bb6d0c64136d526431a04150c420187a652a04bec6c42fea56cc6c11b1729510a054590c281015b14c55b54e54e92e15b95bd3f01b51e83c14b8025948811538c01d5098136408ffc18849d48c052e56a4f756c4f84f92fd3ab37f37b0c7542804056752c5684f553556a4f64f70684f9875a94b050c7b6a59241ba9421904dea1d650ac11200c75208053d94990c281ba9430904053f5244ed4ab5614ee3770074324061d24cac1874a93b04cd0053b52652053c4e95285294a753d53e4ea4eb7078c64694b23bb4b3273348a90e8014c81810065303046d03d801484101ba96309051d53c0f014d94853ed4dd39148948d4912894e14e53953994e949949d4a171be2605333a44f9dca962904fad1f8f8d39e1d658ac13e952c4ac32e0f100db98204036e61010cb9828054992d93a8c9cf1490a954180433b04b30874108051c87f91d10d46951dcbdd2b4bd069cbc51c0884052e52f47a5305314be4ff3663e4dca9539041a570e16138f1f655281621e58ca81d95e63b057014a93d51d54b14b6552d8ec1ed9543904dce0a58c681529631a050e323654a810148d3b94911bd4993d06acd8c2a54ca01879532a047cd1d52dcca109cec0ca94b005204eb4e55214ae4ed4ee46c5225234af4f04f14f23fc2b233816c07e07f985321904014c84c107e00542170402150d410cb85380439801d951810e737c22823c2cda068c2d039824ab07b0bc525013e53e939539939d1953ed3f12a53a8cc53d8d9cebc2cce3343c5b11b53c4bbc02a5510147d134201ed487a954a041ec2ad40fca878052b01805f32a7f9ac10ab2bdfe632190429d3d94e63b071f650a81013c92fd3cd3d13d50e51d13e90b93e404ba4f04b54f147e4bc4bd4be43c4f24f34bf47f4f443d32806d00b9861041b88c4ea032a1520100a875105f13b2703b594c86413270065323045a04f90cd0f839fad8c8641db8e65b04afd0f81d0406c974b62b051ad0dcbd6a36e5e811b62fb1610a00b3013992ad39d1d12c92cd0c93a13a51d51d81952b41a91921d258ec1079074320804e16a532650b04aae50ad86c1383c8bfcfa93b61b051d0489006e4538004e04ab4a54e146e4ac (cond (Nat.blt j 7) 0x15390615721ee46a42506d5a90c9742805e757805e40321c9010075202054eca9875439042bc0150c4c10bf0c95428060a55068137ec95db3b05952cc6c13ad074310806ea5d0e4113c1ab4620a3364017fd7a97918816b57ad7b58858896b96bd7bd5b12e14b49e96ffaea54e4152f576ba97549056beea1d52411a74e73b347e2460c765280432594a01c76db4b0725b6cec10a65b50a80ac3a30ab0aa017dd6f16957957e56996a538aea590641101b02d9499042815a2017d80190c8810ee0d96328040190c481d96eb4b07fad0c641017b96cd5f16f17c15f56848b81bc1901d968159805ed5b25ee57b5bb5f057c57d0ee3ff3fd42f3674a21aa016d97b16c57b55e96e16e56e94e17b97bd5ed7c02dd294036e19415325295ad00ca9540508c280e30a5a057d06057c16156264284390f90036594010fed65804342a0a03fa13b13c684f6a5b6cec169b3720179979d6cd6d14c97a17a55d8ff839d1ec2f068cea55fcd80ff2e55086411832950a01361a54d63b043fb69601016ad7857896bd78d7915c43895acfd41ed4e41e51d85f8cecfdfad950e4133d016fd6916b43802a91e0d0074215054d558579cfad188ab4fb0bec5e805bd5a25ab5290be0a8476054210804580ab8abc4f0253f5e53e92f32f9178016ed6815a549d6f55a8fcc1f81fc3dcecc7016e95fd5a169969d6a14996f16f55a549cfc802ea59412e30a44724e746700ba653056c14ac29829c032a5d013ad07d5e24c32a1c20156c1f63d3d15e0313a07907a0f23ae00a96350405b45795625a05a15a25205b65b75631310b5567987421904956512a52b0ca7548041a4eb0700b96350402e58c413f206833a3e2123075420804491098c4281952b31b04ce005ac5ad57957a5af53c4610a4169565016ad5c14e55e53dd4e91d802a59141067ba943190419d83a3016a15b54d95d13d16a94dcf814ecfc8fc4e80fd0cc81b3b6cc864112b3603b91e1e5482811c6d91067532066016955a94cd5c55cd3c569d6a14d13c93e13e84c16c13a14b8ee419c4a4c0097541042550ca014e168cbcfb0df7b6d8c2413ee32c3bc3b40095420061e550a811b01e10ef729541a05ca550281541630b04b85ca504281327a94b31b04057a 0x406e06ab6e16ac6ad62c6e26e36706b14f806a50b0076544041d950a010ae6bc56037600b9655059a55ad384e80da4ba99b8d94da889002a5910127e4a036a987d54b04bdc7fe1ea5928126f00b9513052bc7fd8f99bc9b61ca546c137322226b374223d94e53b0479806b66b76a26a36a46226b86b96a66a76a806028db7b6d9524136d6ad6760a96528042a594e010ca965804ff06887e18dd8d46f59a0dad994562a6642003659141ed9421907b650c64116d13e4a901ab9abd9e99ed9f17e9ac58f9800db96404d903ec29c01950c41163ed96439052942a590a0134fd880fa0fbed963190403658d414324ba0fa1610a95428043e9980687b64c4241431872931b043e48e31f654a8101a8da919bd9c19c57bda95a998cd9cd2ecd5ec538202a58c6011be63946523663bc95d63b045e41f45d87178ed95319046b528090063103048a519c7019f99fd9a99ad9b17a9a81a858b92d88335631078166ed96309042a58ca011b82301b91e622e6351740fd171e65421907b654c2411793202f94622301b9542b61b048b088c6a36ff996811a61a5019859dd9898f19e189598d99199578d9e59e999989989d9ed99d9a57910a4b8c7d06a45e0bfce845894c18f81a0025d4cc1759532a0402594c414b41730c95328040254c8811720095324048b91acd8d2b832e1ca012b1626edb875904e5b84fd6675e25b213d5e41fa5f84652eb729531a05ca58c6814a14754b95b51bc717adca5942816401d080812201ff185c978d3b431b81f327b2e90ebe65420904062e5f76355f81f6729430a0599d50d842c11b742f1a7019998ad99d7d18c98d19a57d57d97e1882ea590241070531640b0521b4620a93b41b04062c6626276635f06305ae6646655f146c6666325af3f436c12d5704c032595015a8c9db65a046bd800c8722043f21ca015710fec7280403f26101829531a055dfad94c641653b41b0727fada811c1e96d87b58b654319056bdb5e9c75eb4b04784187fad04241729530a054d904281018c97f41d950e0163c43a1f3017e98c17d58c56f97f95f18c98cd7d96fd8851a002a5d84133907606542437f4250642aa4794274284294690c1d06ccc84c88d9a1d254ac1018b57e17c96ed6f0aa030765418058dd0b405f562b5f062c5b95f75f957762e5f15ba5bb62f5fb0f64e4)) (cond (Nat.blt j 9) 0x167867f4b55f10f2009643505f070234b98754905bfd507a07c758642a04ca8cb03d41dc3d01e807627787797267657666e477a77b0fedc5805da16bc4841ad7e4f096432804691000b9645043e9be8795cad072846e50c4241ba84219048895b43148420146856b4b17610a81ed932190402e4c8c1eb93219061d764ec14a10fed87805493613acec101cd1da9cd5dadbe1cddce1db1db5be9ced9983d19b5cac2dde317b02190ca011770643108049bee61d92416ec6fd0ca865805be402a191410b7ba84319071d7652c1c76d94b05d610ca812206f95ac987631904073f76072c72d76176272f73147809adc7bdbc41b0073e73f72b72c7616ee0e81381b01f76f7c7d965a06e550c6410b213c0b32781af0b401cedcf1ca1ca5a9dcf5cf9badcadcb55cc1f06a40150c9012ba56c56a5ac0065435052cd1c8bacbb49275335389bd6d8bda61d4c64101cddce1c91c95ce9ca0385ab9ad559559d6a5cbdbe1af1ae807217377236a27396e67270e007712b1263fc5f457a7345384a66f12ff46600765240518c25362f701bf9cd1bfdcd5b89c85a81cd9cddc8db91ce1c942f81d41d81dd7c9cc96d9bbd18c5c06898fde5a843f43d5ab009653505967123d1c65a8986421904ae0b9831d0820130d5ae2e46b619b9c32a192010ac3aea194e410aa6334006f872e72f6bc6fb7307316fd6be6ff5b06e90cba8780565aab96310904309b89ac54c446c072c6f872e6bb6e610e01bd1ca9cadcb5be5bed0f968ee6190e41234614b8072872967472a72b6b872c1fda7d954a04aec031d0901279b98743904ae36bae62810a0728631a071f6a1a8107dba864390721b64ec10c864280406fe6ff66a7216ae00d9535053f01e15e01e50b8ac31f658a8101bf1b9dbf9bb02947bea576cec15720ca9628055b90a81d9082014a357501b85bddb89be198dbe5be9b99a9dba14bc28581335ff37f4bb2ac864953b04aa88cc9f47ac03b655413a4555a81aee590c6412f8eb96439042a190a01008642204fb83c76d4c8641eb532090402d4c4c10ca842804600a965604bbf29b6d6c10feda68045a64d53b0406e96346eb6786261f264a953a058ac7c99f432990a01728431a054fb2bfb5a8127753fc7d642a07593acec101ab1b89ab5b919c41ad826723c2ea2b926a36e26b36f (cond (Nat.blt j 10) 0x12af081c44b01a407e87fe7e97e37ff7ac7eb7ec0608018217ad0a87ae0a50696a022c0c9d85c3ae50c6412b80bb0bc343c488ded4dc02f83e99a102bc0ba0bd01f99ff1ff5fa5fa9ffdeb1ec1ec57f1ed19c1edc07e67fc7e77e87e97677fd7fe0a57ab1a54a35240e9066619f460087525047c9ec17d1cb4ad76a1d524162d087fded14a0885ee01b4a9d0ac07fa659432a04a9829007e07f67e17bb7f77a47e37e47627f87f97a50a07a662e07d0616787a900b94350428830617b0a7db96a042a53b47e8d9cec4a8d7b828d7b42d17b029829d9f14a03c43a16b070a20aa0a401fcdef9ee1fd1e85f85cfdfd9e881f5e8c2f9207a1375149ce0b10b2875d94b069db652c10c76518047d8294d8d999fb14803b59ac31d4420107ec5da84a061d64c6c1758431a040314c901675009310304283176a4e81eda9109041e210aa46c101ec1f99f9ded1cc9fa1fa5dd9de44dc824a921da50ac11606605bf4f31612390e837816201eb9f91f95dc9ec5ec9cc1f9ddd1ed42bc8c802595141ed96549041a5d9d45401d909814ef482d5ddcb125eb96549058d42d53d160e3103801a095ba07e00d943507653acec113963913a23237113b01e9def5ef9ea9f81eb1db5eb9d8832a18a010bb00ca8640618a4c6c10b70f51350f1a64d93b0407b87b97a67247bb7bc0ba06036936b1340b61330b901e85eddee1e91ee9e98185d9f176e528187db96a05dc01a8031d91012829028c9c5d864a07ae508241d8eb96a04077a7b07757b173e77e7b373f76013a98764390402590cc17362695e226beda943904025908c14bb0c764280407aa7757ab7777787ad73a1a4b96543904989d9128807a87a97757767aa7ab77877977a6a41320e91f63266ab4e17690f54f21227d109cf9cb56b4f4fa7201c601e9dea1cd5dd1dd5bcdea5ea9cddde1a8c4c43a1da03d03d81ecc7396ff23e2602a15a176052106b00db95607ae550e415a114ac1cab2a36d6c1b985439042a150a0101e85e89bb5e91cc44ad7e97f139848152a58e811221bd3ffcafed5a04cd7553acec1331c7d542a04077c77d76976a6e877f72c7a076c76d76e 0x1001876061881878061941867096b81a80060f81874060fc187506088186106189f801876061dc186366806090187806195ab01c8ae4fe159df88fd0cdd3d96b01a8f6170733a61df1b87320613383360604293b01251271687f97b647000db93605dec19321b6cec100ca86605dd432995201162a65db3b045b86985b00060e0186e061bdff0183b060f1ee81870061c4183d6627fe060fdda9a987e01b0accfc9584fb8cc53c019093a0771060bc186c16214cc9a3aa0ff1201217f35a246a1e7874d93b044a1895e131122066d86eb3b056a94e2ea188641001834061a8186b060dc18387b6061b4183b7661f40682af3ee53c53d7b83ea5a214e341a400c8400176c060a818671b75a07ec7ee06186e614c2412ad94c82415bc66c5b9001830061981832060cc18347b2061a01869060d4190aacfa9ed0f98ca55f83fb65a010fed978058e8036e588100db97204cc18df661d0e4137300b98710418381f2db6541904c001828060f81829060fdfb0182b060b1ea8186006184182e060c1ce99d87a1c2a33e23be321ed9876905c1dd815d9ff8183b1ab131083e1f80637953643958e5a1400060f0183d060a01829060a9ea0183e060fc182d73867468a85f86e61d4a417e2060cd8d58ed952d4ac1675470b985319042d96b80060e018397e67a4060e8183b7e867058ef0bec4b03cdeecbf0dd03a50d0824a2c00608418370608818257a306099527c3bb7a53b756f30da6e59506416f40cbe2e61d0a410c0060d018227a0060d922797a20fb3b456c3265233f60018337fe060d1f84182006085dfc1835060d989df8c182466b449e0edd498eccbd92d49205ddee049ded8032a1d012f63e736e2a10e30e55f642ec76d93b052e5d218ca81076310805a8eea18c64162e12da75d93b044a8e8007f6060b1fddfc4182d7ba7f97fa778060b8182f7fb7bb6207bc7fd664289c53fceb12bb136e4e8100b9865041d9f95ebc2fd48c31d94e016e70c75408053f261950a415345653e40e25ff0ba987621905ab81d831d882010f94f1ba862090407ed0608dfb818247f07f10609418260609dfcdfd1fd45917e1da8036e61815f80ed0ec2700e83a04aa07b06007977a0c54328042a0bc5e98032a1d810ca7658045))))

theorem ok : empty (outer blk 11 455 12 0 start).last = true := by decide +kernel

end CC8

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1]
  intro h hp h678 h789 h567 h89a hc0 _hc1 hc2 hc3 _hc4 hc5 hc6 hc7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 11 455 12 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert h567
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert h89a
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · have h1 := hc0.1; revert h1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · have h2 := hc0.2; revert h2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2748]
      cases h 10 11 12 <;> decide
    · revert hc2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert hc3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert hc5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert hc6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · have h1 := hc7.1; revert h1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · have h2 := hc7.2; revert h2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x400ad00cba8204013700db98604013500db9820400aa00da9840400a800ca984040000004f0403b71d0101800edb6504012a00db9640403c02e6194100d00b98610402c02a61841001980365d8410019002e5d9410018802e5d841002d402a1d941002cc2a80261d94100400edb57040000007f0403b6d5410019c032e9481003c4036e5581003bc036e550100f00d9851040340326144100e00d97510403002e5d5410028c0361d4410028402a1d541001fc02a1d441001f41bc0261d54100238007a06c009875304007d00c765404007b00c765004007900a765404007700a765204007500a76500400730097654040000005f04032e90810000000fc100a9842040600261d1c1016009874504074021d91c101b008764504064021d90c101c008754704068021d514101d00765460406c01d95101001d8036e4d81001d0036e4d0100000007c1009873704034021d4cc1010007653404006b00db924040000000f04021d89c1004008752704000000af04021d49410040076526040000002f0401d94881001900290c901001880250c901001800250c88101e0094320040700210c90101a00843200406001d0c9010160074322040500190c8810120064320040400150c90100e0054322040300150c80100000023c100db9160401c010c80810000002fc1003210004000000df04000033c1 0x1004b432e54e01008cc35d94e01008c431d94e01008bc29d94e010049432e60a01004ec3b71ca01006e832e9ca01003fc32e5ca01003f432e58a010088c35d94a010088431d94a01007fc29d94a01004b43b710a01006b032e90a01003c432e50a01007dc1d950a01003b432e4ca01007cc1d94ca01008d832d0ca01008d03290ca01008c83250ca01008c02a50ca01008b83610ca01008b03210ca01008a82a10ca01008a031d0ca010089829d0ca010089021d0ca01008883190ca01008802d90ca01007f82990ca01007f02190ca01007e81d90ca01007e02d50ca01007d82950ca01007d02150ca01007c81d50ca010028c32e58601006a429d946010069c1d950601006941d94c6010068c29d94201006841d950201005fc1d94c201005f41d94820100780310c8201006f8290c8201006f0210c8201006e81d0c8201006e0150c8201005c41d944201006c436c84201006bc32084201006b42a084201006ac31c84201006a429c842010069c21c8420100694218842010068c1d8842010068429484201005fc1d484201005f419484201005ec29084201005e425084201005dc21084201005d41d084201005cc19084201005c415084201005bc5c810c84201001d05bc03fb6d410022000716003b72d0101600edca404016800fed9504013f00dcb9304013d00dba950403803b72101) (cond (Nat.blt j 3) 0x1008fb724c8641008f3ee4c8641008e82b2ea4c8641008e0cc661cc8641008dbb58c8641008d3ed8c8641008cae98c8641008c2e58c8641008bbf54c8641008b3ed4c8641008aae94c8641008a3e54c86410089ae54c864100890abe614c86410088bd94c864100883594c8641007fad94c8641007f2594c8641009bcdabfb6d8241009b4da3fb6d4241009acd9bfb6d0241009a4d93fb6cc241007df72d4c241009eee614c241008fa6194c24100b9661d0c241008fccebfb6c8241008f4ce3fb6c424100cdbfb6442410079bfae44241014fba91090401e5dcb610904042ea5842410078772d4424100cba951090402aea4c4241007c83b72a201007c03b726201009c83b6a62010021bd009bc9b032ea6201007a43b729e010079c3b721e010099832ea1e010078c3b729a010098832ea1a01006fc3b729601008f832ea1601006ec3b71d601006e43b71960100b9036e59601005f432e5960100a8c3f9d960100a843b5d9601009fc3b1d9601009f43a9d9601009ec329d9601006a43b7292010069c3b7212010089832ea1201005ac32e612010089436a61201005fc3b71d20100aa836e5d2010058c32e5d201005e43b719201007e032e99201004f432e59201005cc3b715201007c832e95201004dc32e55201008f431d95201008ec29d95201004c432e60e01004bc32e58e01 (cond (Nat.blt j 4) 0x100f8d2fbfb6d4e41012f3fb654e41006f3eea54e4100fd86eaea5d4e41011b50fee61d4e41012d3fb594e4100d93fad94e41006caea594e4100ebae6194e4100ec52b3fb6d0e41012abfb650e41006abeea50e41006a2ea5d0e41010b6e61d0e4100692ea590e41010c90a661d90e41011fbfb550e41005faea550e4100ed6e6150e41010bd08661d50e4100dda61950e4100de51d3fb6d8a41010a4feee61d4a4100fe6e61d0a41005c2ea590a410108cfd661d50a4100daa61950a4100db51a3fb6d8641005a3eea5864100da5193fb6d46410118bfb6546410058beea5464100df0582ea5d464100fccf96e61d4641010ebfb59464100babfad94641004e2ea59464100cd2e619464100cdd0cbfb6d064100f88ee661d9064100ccd0bbfb6cc641010b3fb64c64100af3fae4c641004abeea4c641004a2ea5cc64100eb6e61cc6410108bfb58c6410048aea58c64100ec0e9e61d8c64100ff3fb54c641003f2ea54c64100ccee614c64100eb4dfe61d4c64100bd26194c641003d2ea50c64100de661d0c64100bba6190c64100c9e6150c64100bbcfabfb6c8641009ebfae48641003a3eea486410039aea58864100b8ae61886410038aea54864100dd4d9e61d4864100af261948641002f2ea50864100d8661d0864100ada6190864100bbe6150864100988adfb6cc864100983fa4c8641 0x1015e61e590a81015de1e550a81015d61e58ca81014a1d658ca81015c61e54ca810179d5be1e50ca81017959650ca81015e5d6190a81015ddd618ca81016fd5d5d610ca81016f59610ca81015c61d76c6c1011a24cb6c6c1011998cb6c6c1011914cb6c6c1011894cb2c6c1011814cae46c1015961d6d86c100abaa4ed86c1010e94cad86c100aaaa4ed46c1010d98cad46c100a9aa56cc6c1014e61d6cc6c100a8aa52cc6c100a82a4ecc6c1010b24cacc6c1010a98cac86c1010a14cac86c1010994caa46c1014ad3f61d6586c1013ee1ce586c1012ae14a586c100ffa0ca586c100ff1cca586c100fe94ca586c1013c61ca506c1012861524c6c1013b61ca4c6c10118a18a4c6c1011ee14a4c6c100fb94ca4c6c1013cdd610c681013d90dd94681013d109d94681013c8f98c9d94681008daa4ec42c1013a52ee1d6442c1011ae152442c1014b12de1e484281014a996484281014a1d2484281014995208428101388c9d9428101489518842810148bfb6a5a4101483fb6a1a410108d3fbfb6dda41012cd297ee61d64100ffd3ebfb6d9641013e3fb699641013dbfb659641007dbeea5964100fdd3cbfb6d9241013c3fb61924100fcd3bbfb6d5241010a87baea5d5241012851cfe61d5241011fd1c6e61d524100fad39bfb6d8e4101393fb698e410138bfb658e410078beea58e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x50a2a5ed96c101aeea1ed96c101ae5aae61ed96c10108aa5ad96c101ad61ea59681017a29fb7128101ab21db6d2c101abe1d76d2c101bbf2b6e528101bb7236e528101baf1f6e528101ba61f6e528101b9f1b6e528101b965b6e528101b8ddb6e5281019fe1d72d2c1019f61d7252c1015e2a32e5281015da972e5281015d1d72e528100f82a5ad92c100efaa6d95281019c61d6a52c1019be1d6992c1019b58fe1d6592c1018f61e595281016df6fad4e810199e1d76cec101a9dd76e4e8101a96136e4e8101a8dd36e4e8101a85536e4e81018f61d72cec1014e1d72e4e81014d9972e4e81014d2932e4e81014c9d32e4e81018ce1d6e4ec100df2a5ad8ec100deaa56d8ec100de2a52d8ec100ddaa5ed4ec1017ee61ed4ec100dcaa5ad4ec100dc2a52d4ec100dbaa5ad0ec1018861d6d0ec1017fe1d698ec1017f57be1d658ec1017b61d258ec1015f615258ec1017a61d254ec1014fa19254ec1017cd7961d650ec1014ea19650ec1017861e594e81017b61d76cac1013a2932e4a8101399d32e4a81018c69710ca81018bdd710ca8100cbaa5accac1016f21daccac1018a6a2d0ca810189d96d0ca81016ed6b61d658ac1016ae1d258ac1016a61d254ac1016d569e1d650ac1013f219650ac1016b168e1da4cac1016bd6861d64cac1013da1964cac1015f61d24cac1015ee1e594a81 (cond (Nat.blt j 7) 0x101ea32b6a6281001836edfba7a040060d3b7ee5e8100182bcadb97a040060c3b6bedac100182eed9fb6b04052eba9fb6b040060abb63edac1001828ed7fb6b0400609bb6be5ac1001824edfba6a0400608bb7ee5a81001820edfb86a0406eaa8edc6a0407ae87eda6a0407ac87ed96a0407aa87eb96a040733c97db6b040731a97db6b0407a4c87db6b0407a2a87db6b0407a0777987db6b0404ed77e87dba6a0407e367fcbdb96a0407e1cadb96a0407bfc8db96a0407bda8db96a0407bbc7db96a0407b9a7db96a0407b777087db96a04076e87da96a04076ca87cb6b04076a761987cb6b04066aa7cb96a04066876687cb96a04076487ca96a040762a87b96b0407aeedafb5b0407aced9fb5b0407aaed8fb5b0407a8ed6fb5b040638eb6fb5b0406a97a4edbf65b0404a4ba9f65b0407a0ed8f65b04077eed7f65b0406bab97f65b04077aedfba5a040778edfb95a040776edfb65a040660a8edc5a0406b0c97db5b040727c87db5b0406acc97d65b040723c87d65b040763cadb95a040761c8db95a04073fa8db95a04073dc7db95a04073b6f987db95a040739a6db95a04073786db95a0406f387da95a0406f187db65a0406ef87da65a0406ed87d965a0405e8a8cb95a0405e6a7cb95a0405e46e787cb95a0406e587ca95a0406e387cb65a0406e187ca65a04042aa96ba5b040664 0x4ad4e7c2906fdcf16bd2c54cad82c16a136d4e81842961b043b610a01012a08f818e900d96450489c02e590c1964db1b0460713ff2b52f31b707007800a7524043b61ca015c1b5d90e9d6ae506cc2c101f916d494a147523706389cd829d4ca011422b00002590dc100b963505306e0702f1016c1bbe592d0ec1390ec1d904201062063016b41b8029d5101f654219044fc036d450100b51030429d4420136c00b961306586c42c1476542610b0468c29d082010ed87480548c0964db3b06592cc6c14aa010dc7b54990c281943b10b04076576700feb95046c403ae608100fe98405da4032e59015e70fc0fa0b8a7cb65a0432d952010cb6528056c803fa1d01965421904b9c39579144336f46b61e9a5c864a0402e50d4100b9433053c8ff029d90a0147742776ed94a04500db414055b402d040c125499042812ab280942db1b0650f6c6c12a2526431a05bf8000b3103064cac42c1526310a04a8c29d4820101aa18f829d50a01b96543905ee8384072a52852413c0f242e00dcb5304bae932d4e8102d94c8241f653209054c9842c11640ec560a7db53a04b94072272e16a0b43741c0115a400dbfc032e618101bf5bf8032e60810b116700dcb6304db800619bb6bf66c1001864edafb9b0400618bb6be62c1001860edfba8a040060fbb7ee628101eb0183cedfa98a040060cf2b6e6281)) (cond (Nat.blt j 9) 0x57427530a061258ca8106e004f325b6c6c1873db1b042c41bc1ac0b65421906d950c64106e07207033f00021484c17f200a8524041d4de2a3ad8a81a8ed95a04ec8ec13c802d8c841a85db4b057a9ea65536cec1004ba5976c6c1dc965190598293258e810c96328058cac42c17b8001825060a0182c00feb97044981833061e418be2717226f66bc1350e000b9653043b65960107312a060f989d4a53f52ad1fc2ce90ad86c100b96230402e58cc107d42007936a3282b807a7ed77da54b63b041a88ee54ad86c1954b63b0418dcd0a009532004a7313f8212b079802e54c41a8b532a05ee437fd94c424100991abc18260dcf5a062f6543190400f70609061c94cd3204407f70f62fd0075322042a1cca013ef06c060843b436d4ca0142a12d8ec1843961b0402a109810a8420805eb60a58c681539154a7cb54a05cd4bd87427531a0509cc42813800eb00754200432550a010a874280725758ec12ef281d0c42012000e4728a8cb54a049543b61b04d842a550a0108431080402a1c9012b4531b60b05df20a54c6810018fe37f542b61b0431a44aa36d52816fe0018fb22466f5b40641ea2d952816fc00183c64029d4d0128de402a1cd816f90a832080612594e81282c05f001fd6680710720cb6538041caa32d968144a0a600a7542059542631b05900a854605bd658f6c6c11756f02b3 (cond (Nat.blt j 10) 0x5dc819b8061a8eaea5b6cec11a00a96548047efed950e41680065c418eb1eb06c13800b6533055e002d94d416e7009843305dac02619441066c01862060c019ae53963d5d40a3168625540372ccc10731ee40d77573572ca74cb3b069f2596811e30eda7480725b6cec10eda878043aa1d201a7d865a048843b615201078062c418ad0a2a4c532a042d5bc614f6c6c1c53db1b0442b300184ca0dca8db5b047ac2a14ca0162c01c91ce802ea59c1ba6531907ed94c64100fb965046ec3b699601653b31b057bdabd89c31d4ca01065e4182b5220639032a596017c32a1d20100da961076a7edac12281ea2032a552012e907d0ec8748040321d081c7ed95a07b3f6a2810fec748040062813dc7f4e005321105a898c17d829d30ca9328054429310a054a93db1b0418dad40062813c87e019697fb7e91a57e37e10085431042fc02a1d10100c874404214c42014ae22e2ea00b651305b872a76dac100b531104adc32a5d2015b65ea749653a04025d0cc1743961b059cea536cec1a96db1b05d254ca810ca942805a9421d08201429530a05101c8c3b6612012b71eb4bf0002590c413f17be0e9064e0af44b54ac19ac965b43b05dfc0439652b31b04ef018330018ef36d6650720730075324041d4c8201009653504025d8cc107631080402d8c4c157fa84db3b0482f80f2079159d194ec42c1 0x10c8740804321d0a01225060b16d5827f2fd6f9060f9952a4ac101ef89c5784182676f4402994d410a75fe0a8068e418eb062e5788b99fcd700a96500402a594810b900b963706d94c4241ba63109072a76d6c100da965051729492f41934ba65219041d5388193b064ac60c97428058b432a5ca01729631a05ca5946810a33da880749652a045d945f6001a2a062f02c0dd43699520106588361d0a01074654b93b04037298c100754220486fc0aa654932b05ef007a723a7bd0a5ba65439042943259520174014c408143d063b81da996cc6c167400ddcda5e982b479f236996817ed2620c85328071f6996815e873e0c7530804023077d77a7e77b307b5a22a60ba46417d0da97480421cc4201062fc5b98f19d1580325cca012ee99442412436994e01267008b4187357c2a82a20ab242d10f85dc2a594e010d96538042c419e200c984205ef02ed5c42b83b6a12017b76362647b52a22a0132a4c873a054ec18b4fb6510904c9d44281015d09e9e94a81c819119e01bd81a3070066fc2d88a802a5d08123f7e9f6596810018ff5ad1f700b96500402e54dc156f2750679818780753108050d4c42815b1421004310005ebc1d5042012d8dc02e4c4c165b310a042bd952cc6c10a965080612594a81061ec18250639d52cc4281425310a0448c28c4bdd0a4c6c173707adca96390403f55a5)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x69976cec16ae0649dff9ec1cd14e2996ccac10e0066f019aca62b31b06546cc2c11c29a9b65968156c00ed9650419b40ed9828042b60a5946810aa066b05daa325ca81060d00067b4bb41aa02f2c96db5b05aa08620542b31b048901e41a0df4e9419ae060c729f6d6c10a10ca742805caa54681a7db54a043b69ca01001a76066e019b4184e01b4dc658acc6c1a4c962a0418722f5ca8db6b05a802a194a010019e02e537233c0609880bbdca6539049c612a58a810ca620804dae58acc2c101ee41aa4064d81a7c069f98b41ec1a6c5419019818ccdd40732e34290eda64804ca803b6a1010fe8748043a1d02010e87428043b61920126700764020401d90881361333a64b20b06992cc2c1ba6421904a99f89ee019a34e6865db3b04197a4c3a195201067c8eda6a04490d9cc9f72bee6c1060f7a3f71a8184c652a071976cec101fd4aa1e981a01a3900da76505048f067c003eea5415c1a6f0648418ef5f82fc1402ea594166106d06c281b9b7c021d090166a0659c36a5ca010607c1b8389b8402a200dca91041a6a063f0cc4cec8cdfc8ab7236a5a8100ba86506ea194e410c865480419407e9060cc02994cc17fe06234399000a953705cf13b819654c29d8065b40083b032ad0b72a100197a7be0b627700a87420405e6774581a3f2a80e91bee594e41066e8cc4cb4c8c18320ed 0x4fa069018ed1610fe392e02a594a0100a9654045f06ec6a43c8a843c08802a54ca0117c12c7a5337488c05e4187b068d8ba08881af61681a9068c8e94ea72bb662811a90eca7480614b6c6c1ca7db6b0468018f21a2dc9fb6b04ea4c852a042a58ca01517d8a22f206a7abf72281c85d63b040068f4cf418a71340f2175063803c5abced428c183b066981a7e1b100dc96705517716e0b42bd1f70689c9063ac18ab062885e0cec5f49d49c01a2f068ae93194a811f334cacde7aa3edac1061b87b43fa9d201849532a069fb65681c95db3b04aa4c952a040060c8187e6a63ac16c062dc3a04ac3a4d1661ef067fc69459c1e86a01a750731bb1a70ef3b007c2e62402cc40410619c4067d83bdca54c681fb6310904436f1a6311bc51a81a91aa1ab1ac005887ac19fb1a15aa5b4fb6521906a576cec136c1a3251b254b6c6c11a41a51a61a71a8001b7400b3205058c6cc2c187db32a0439419ec001af10668d9e818307e27665681e000965200568419ea206b86c038832a54a010e50e36f65ee1b729ca550681429510a04015040c11b30874108057b8025d04c100c80c855e819e3217a99c8dd818af06198bfc68c8e42fc18bd972b31b069325ca81067b58c88c9946cc2c16b3427510a0418b122d12900becbf0186537300dba60041ae3065d432e1d20136f37700da6530509369950e41) (cond (Nat.blt j 14) 0x51950dc8941966001b750689c5084e11908904e81965171436065dc5bc5c8186c00eac1b3111bec19600f17651e306dd01a26067d1bf5084794192e13f1f9061ac7807e17fc6fc1801a7606f6f707d06ab76a7adac17320da87480588c6d88c045ad069b01a7c1ae16707916316576f16400ea03b878019f16fa3fe10ec1cc0f904a0193f00da9640402a58cc11f3061b9d896b18a18989a86ac1a71069a41a7907607816416216016176c00e983ac6f1ccc18a30ad6f70ab70a06dd8183f7e35e723d069b019ae0ca652804243a428063cc03a373f0b806db019fe379965b31b042fc19b3081931063a0380e841a712bb6b60019aa7c21f40e03b30e173f00ff21ea58a8117a0698a12994a8172a651a041a700b80b36b10b70b5008e41b65067dc19e506cf65976cec12c90e732d0ed4295373713c18671a02fc2360ca654804fb963109042c01a64ca6db3b047387ae1e994a813f3068e85c9ca98c68184a632a042c01a68a74db3b04aa02b0006cf019ee0bb3a13ef06ac1cc4798da72a365ac11c006cc81920062dcdc07d0aa819b4101a7b37fc84db3b041aad76a72600c8640043068e8a8c192e141a3e0e7540062d0db4a9c6bc18fd06cdc19e906cbc2e8c80380ff14a8d92e594c6412282a10a86548041a37068eceeae59486410e344006bc0da818b41a2061a01b33067941b316bc (cond (Nat.blt j 15) 0x4006c88197206c941e819fc07927006fa01a783d6621410b45b0900feb63041bfc063c09067f41a6d7382aa060b0ff1074cb53a050066f09871f6d4e814200ec732804fec7fb6b0729fadac10feca8804ff4ca97e0d42c3b000196a07206fd419f4071063a401d8c881267067d41a3106efc1a6f76e00fdb600403ed94c100fb6550403f595c1063a018e626992d4ec15f30da964804ff84f4672a27c7fea6db53a05d298ca812323f20ca7328042c419393f22ff5ed87db53a05080e90006bc4fc41bb406992592d4ec15ec34dd01a394663f53291aa16d4a2974b53b041ab2064d509c2b4d5449d74418f37f7067ba58ed46c138ab64c6d42c1001aec3ec06ebc1a3f068d5188fc5cf08ebee590e41b96fb5b06e5bf56c1fb9651907ee588641062dc18b56fd1bb009743105790f6fa2ff27716347806aa4192c0a40fe2019e51d78bee58c6413690ca964804a8f2a754ec1fb9310905caa4c68100f829d2d4ec1435179fb974390419bf74a963a045e5cd772a596413f226c0ed742805d36d8e8157c74db53a042a418797e123823767d001ab83b8065b4ef41aab06fa44432065a6132d8e8184c962a04187e249e8006ad41aa406aa0196a3ba0c873280440658cf9889ea1ed4ec1065983d9cad6bcefc9dcd94187b87db63a0403b106ee83be932d8e81a4c872a0725b54ec1061d98b80 0x1071f01b3f069bc3b02b4b8dc065a9d065b89069b41b2106b84182600b5323041967064c41fd4f52ec1b1eac19018ad242882d02ec014c404147e2b4590a06066f0ba44d372a546414f187a953a049bc99e12a54e8106c91b0669dc969cf6c6c12700a0011c41b6c070d01ae40065437041c6806a941a6906bccbb418fe071d01b370699c3902950422b96510905c06ae1ff4691d3258e8100b65300402590d41a8c964a041aae84c963a0419fb4e42e1111f3b3ee6281067e0b90cf0cff1fb65a8106bdc187240a065f00061dc187f1eb0a8653807b23edac1ca8eb6b043fb2920133633987d963a041af10af260011bd28c18790d865480406f14c8f42b00066ac1b3906cec1b3e43e7b00b3070d81a73068dc1ae12bb063b01c6206c941a350b20732a900ba65704192f00b9657041932068c41aa506ffc1928061076320805f611fd57e9532b30b04192a532b10b041961065b40372c4c134699db109d8c681742cb1b06e5908641009651304186a3280bc067b72576c6c1781c03b65920100ca953050e4183b2b1f654e8126e4031cc4201a7d953a04f710450b4ce8187687d953a050ecefc006cb01bef069fc1a754313651770724be74da53a05d3654e81065c13a13a83a0197447c162a96db5b04ef5d2a54e810651bf001f019fe07b068801aaa06ffdde435c036d4c01061d97801b73))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x7727ed6c118bfd5f88a8ed96a046941e05ff21b6d6c1012ec7c01bb04e946d87da53a042b95e15e81a240b22e58b6c6c10096213069fb65a81070a92db1b045101a25067f29d32cac14b417d2f6eafb98a0404e526a326060015b1d32a4a8132832c069001b7f06e8c7b87cc1a3f2ab4e252c323001baf0738034a784cb53a041a3f5280fb6a80bd4bc460012b41c7006c802f94ac1bfc066c418b5ed532090658ad46c1632b50b0446a60fd0b51ed1e84b22a5068e5498bf4ed92f1a90006ea419f62244ae0fa141a3806fc859c8c42de9f6d8e8100dac3658ca0133a7fc001ba54aa0f60ef068d01a361e44ff2f80f2a87b63b043cd2c10d8006e8d28c1b7e7f50f8071ec1ab8069f01b26320064c41ca706da81a7a0f70b806bb13e52a0198c11ee5edc9dcef08f4cd08802f94d42d41ce906d99a8419e906a912ec8fc5843a46ec3a99943ac39c19a7062ac3a24cad42c1631b50b04cc4bfcc81d94006dec1ba0241c6306bcc18d57f20f5071e01ab5069e41b232fd064b81ca406d9c1a770f40b506ba4c9818b64818a80ab0e44784a82be47e1034324ae062c19e89f8361cca01002b4510006cb81b2c84a963a051d49dc1a2b4f82ef4ae1bb062d17001b7b4a03a70a952d1390678407e0278965b10b05cac19ad0019e506dcc1c3b06badb35fa83b41c7006ab41a7106becbd41926 (cond (Nat.blt j 18) 0x45b41b2d06bbc5b0d8c2f019ea0bd067b81b7b375066981cfc06efc1af1073c01ce106dcc1b61061a84b41d81beb06f9c1d290748470be06790506ebc182e0700c732080421cc82017bc7e8063f9288197822b068a8954c963a042a01aba06ab8b0f406794006fbc1a6106fd05a41aeb168073b0186606ca42e419ea33f0b8067981c830ba067801be7074941aed06ddcdc419a2073e01bbb12937a064a0192a063f036a58e010784eb4fb0772ee0a756f066ecd9828c006fb41cea06c9c1aeb06dd4dbc19a0073d81bb906ba459849c2060a02901e4bc12901922520001bec4f106fc41be0073e81be2073f01be4074881ce906c981aea06dd0db8197f073d41bb806ba05944981cba06db002550d414f5068062061f81e819e07e40b8225066a81972068932536cec100dcb23040325500106ac8313a3f956757f069f81a3313800ca84204197407a5a62a3001be64eb22006ef81be00738c1b2006b901b6e368065e41cef06ec81ae213f120569441975286a43e49567078065dca8830718d6ad6b51f525a9068d4b9838f6a7ed6c122d5a448d84d8828cd90d94000dc95104036a54c10bb74c952a051e01a7f4f6c7da96a06a5bed6c100cd89b49ac5fc2d85f968c006ef53881bb1073ac1bb706d94cfc1970073981ba906aec1a71068c41a28a4c953a047fe93218a81312fc037254c1 0x1c8da64a0613694e8106df40070d8a06ab1d073e81bbe3b8067a41d3f0708819e37a5070c01b70075e8f6f32c197106fc81a7d842951b0419ac76606fb418b2341d7b064e81d2506eb402d50d411a77355654b10d2bf236d528106de40537062a56b595ccadcbcbc81a3b064fc47353e7942b51b05ab9ac81b774b484db63a05ed42b0053406dbdeeb276d928106fd8f400070c94c9406ed41b67075c466ea00a96550419a373d06f901d72064c41cfc06e9018fb1018a35a744c954da1f2d928187cb63a049289901a33064dc18bd0a62dcb5c9dcadebcba81bf2300070b94b81b63075bc192e073e41ba1401d6d006543505b94187f5a334c854c9d21cca810ae1794380087324041c206355b987db64a056f01bedb954219041a6f87a954a046063c85b61f25928187ca94a048ec192e062d190ed46c17236fd729431a04afc05bd87a964a04ae44cc18b0001d3806794021d0d4100187157d17406ea082f8101835091b01ab63b32f653d0aa2fc013f81a6b0c18341731cbd81b673a806bd45c8da4187057406ebc1b61a8c974a041a633a43a6064ad5d4bec1a672f22fa5392f3001bfc069a53f0186e57217106d9453a62b600c974404bcdcbc1af216f36606e91480bbc5a109d5d56b41aac06984032610013a14673a3074ad5ca5e994e8106fb0ba8182d0a42ee001bf3069953e01bf8)) (cond (Nat.blt j 20) 0x1068e432e19201075415ea1f2d4e8106bc9dec1bb60778819a1075b01bf407090ff81a2f076941c6806deaa76d468142cb51a05f862b51b0590aa46c106ea01b3ec4db53a041c29246b4d6326222c1aeb0c86538041b6e5ff5ad6a9f9532090432994e010ca8648043b618a01ba6f95b06a1ae56c15a10019ddb8a06ea41d81d3306cdc1cc4e41ae7069a837a06c1bbb240071b8906606ea01db4065cc1d3e06f981bf63f0075074c81ce9065ec1921069a402e544c1952b51b05daddfddf5ef41bb80719980d90a546c1401bc506b8c00c86428042a590a0117e6255f306af80071b01b818be57174506af41abb2d5f81bad20a001c6b071995ac1ba0076b0196b074d81bbe06fb8fa019f9075bc1c3206d076a9f72306fd018bd5e9570072b01935067cdb06685ed419bd070881c6077706ec86071fd5a8aa8baea5b2d6c106ae4588036a58c1069cc1aa9a7cb64a041a6c062f9d9002d90d410631c9e1289f8c39d2a11e41c24001c61068074941be93e3067d01d6a070b419ee7b0070ec1b7b07695a6fe58197c06ff41aa8341da7065981d3106ee41930062e01aac0ca8428046a9406ad8634b06ae032a1ca01a84b53b05efc1ba433236d9281065a990ad46c1001aad5606a4068c802a594c107680193f074a81bb2064a4aec18ed068bc9d04dc1f032590a0106aa15b8abc18b25fc4b6 (cond (Nat.blt j 21) 0x41d81f818c05ec078ac1ae459936c078b419ec076dc1c3f06b8818fa6f06f2241c7f06806906c9018e2181fc1a6a4549c3b6a1a015f3daeb95a048a593694e81864b93b04b634001a7d062070001bfb078942e9df81abe06ef41dfb874cb2b05fc41b3606aec66e966f74c853a041b7d001ce35e33630715bb0790b606fe01e240678c1dae070d83941e220b777b06ee81bbc076ec1935661073c5ef6a76d4e8164db53a043281cb6077d9fb46fc1ab706de802e5954166a001e20066fc1daa070c81dfe06adc9077e81cc1c43b590a011a41ef7ec864b53b06192a4ec167206306ccc1b2bcadb86a057b432990a011c792ea3e56c1621016e01cb806606fb41df70a00ab5b0601b290a106fe5ec8ce01b82e82b1dc01ab0008543504192962d0b73ab076a81d76069b5500b651704e06de42d45ec02e585c106ca01aab0737e1071a01bfc4e806c9179c32a15201743070428651a041e89007ac5916e8fcaa36d4e810ca8328060ca442c1328510a0402e440c1a85db1b041ae0001afe12a1b6d6c107184fa845b2001ca95a9068fc1bbe077a01c41c81bea3295a1077a819a9075d01bfc06e801ba21ba698fd8cd8bc1af806d88f62d5bb3601a7452070f18c4406df04dc1b3c3a4ba86519056c01c3ffb95109040068f01a7c354ca442c16b34772a442412f0216c01b653c0071f81ca35a4 0x45e1f3b50ec6428041abb3f69a81018f81d3e160071cc1e7d1327f60ec3730f4131079fc1a3e078a41cb106cd82a01ce7077f419b03be07c06cb8193226606b805c41e41d3306e22327506cd04d9998186c061a81cf1072948981b72227063d950b6c6c1063dce22906306213c137064b984219051f01bad06eacfcc20f80641ea067065071f5c801981a0006ea81c70079f01a3b078981cae061a5ae4deb2a3552c11f500a8422045f83b690a010ec86480446756f7cad964a0693654e81071b802ef2230feca780765bed6c1ecfd98a040630071dc183e079ac3902a190a012f0b9643190659354ec15682b5358b0db0032a1941a86c53b041b7aa64c53b069f2552810ea6428045a85adba05b03aa1ca010fea87805ca18c681eafdc6a041ce5c64d53b069f190a8100182f0086422041b660bc3b71ad64a953a050fc7066a8d954a072bb65a816bd017f018280718cdf1ed08cd890cc47a190b6c6c10fa0f5a7c964a050e81b6962c3b10670a30eca878041b81c3b2bee6c10fec878044070e81c38a8d654a0723b592816b9001ca71a20b00621a617f06752f065008431306a0f6c6c1017c57c81c2606ba432e14e0106b8003ee154117906aa418ab36f078c019ef076e81c6206f981be8074b01bb26a76a567906d801b3e06ea19d59cd884e9b2a76cec10740760c02e54c817fb17a0a0))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106ee1952c42c101a881eb7063e81b60874c93b041bf2062a5c9f21b6cec106db1d218ca81001e7806c8002e484c1001d77075f05f81cff4f912a674101d710b700cb524046b802d484c106bf00075e59e44bdc73306fa85ec1cae07ae05b418311273ae4c48432a58e012b567016b07ae41a780798c1ceb071bc1c71079c019ea6f6076988061c82e0aa5c89bf81c310fe276074ac212a0ba062981b3a3c0076ac1b2d128120081b6d06dac3cde9448cf8da8c4881bb1070e03ec0076a83fc1c695049402e545c106a841bb7074b03b9a84f861b6d4e81183218ca0106e9d8ca442c10e6019c849d472b06f881ca607ac01b690bb076942f8ab82881c68079a45cc1b61064b428ca076b9bedbdc1c2a0f71c1b271220fa10294187d3c03ee55410748c1bb267e2380749cef01ba4865db1b04006d981eaf06d91dc9df03e82acee81d2167a0ea00fba55041ba7070d150aa46c1019b1bc41eac069ac1e36072f81b6307c07a983f88c4187906ba439c1b61009532304197806e89db9dc01b2c0a70af5a506f8428002ea15c10a006cec2842b1acdad4aa02880668071f47c81b2206ce03f8b72206ee4a945a81ea713c060803d8df4032a598107aa01a67078c81cba22c27e233b964309041b3c0764208042b0010c8001061c832a54e01a64db3b048a83d41b763e300dc8650418f9669 0x1071a2a1b6cac172a3c06f76f81f9077b01d81f2c065bc1bb5077071a01f01bf5748532a072176cec106edc1b41c6806bc41dee06bd41f32077901ba307be41dbc481e3a3832e196014784b7654db3b041bb372172b583b5d520116ea18864106d201c25723862b10b041c3f0a7620805e9400ec865804a95cddd3218a8122d567071ef1fb596816fd53c0ca865805d76a4e817716f152901ba01baa07bf41b7806fd81d73073c41cef005320005df5dc41c3607281be5d3214a81062d1d32a4e81516c41ba56b646506fe5bb50525001de36e4076fc1de406dc81ee8076ac7981db9063064f0024c84c10661f607be01ba1063070d0032e4d8106e91a06af8192e064b01dbb07bfc1db1076e419ca9cbf1bc373ee62815e1936cac10086425043b61960100ed86404021884c106db01ab20ed6548041d66073901ce265da93a0654ac42c1a7ed86a071fb61a816bf06fad3dc196ba82db1b076bee62811db9c032a198164ca82a05d32a0a81339071c54b699764ec14290730ec6528040070f81c2406ff8dd69972cec11fac65d93b043a994a013740a901aac6b41da006a9c18f506ce41eaf075c8b95ae41ee0062cc1b7734a0648c1b6900c9635041b6c874a93b041da206aa41d7838fd4fee1b6a4e81748652a050adabccf539ea1b6cec112f6b8070d41bf51e74e3862db1b0429d50201) (cond (Nat.blt j 25) 0x126606fe01f31241e2b072dd69139ea16e4ec10ca8628047ac1a6c06fe03f95c41ca63a177076a5a585da93a040072b43953901bb8075c41f2d3c9881ea910e00ba9330425680728c1ba306df55b9dad2c43ed2ac1bf500982a1ed52c10e2063d41af923c301bf107ca801d909810788c02594cc1075b15c81ae90699550a4c6c1642931b048c87b01aeb86db54a05d907880181d6806fbc8e418ef074901beb0bc7eda7c854a053883a9d0a0176307e012806f52de196a4ec173f06ddc0234078ac1e27065f04654b92b0402e58941065a81cfb7ba073a4072f078b81e2a2310789019a706d0b2077a01f6406fc429c1ca206fb41b81dfe07ce01b2b0b4070b5a078a01b2f07db01bb300b92170402e4c84106f9c2b17077e81df85e8392c21976cac106c881cf9073dc511cf81cbb071ec18f8a75cb3b041beb0ea754805ce01cc05691c1cf4076c01d8ec10d05070f45d85f41a65001beadaeb98a071f6a1a81078f01cbf5418f4781be672e015971fb69a81a85db3b043b1d520116f75ca82a041a6506c001dfb0a506ff8a077ad6ec8881df507f065e1e0a3874db2b041f3406f841dc192706bec1df806bfc1f3c077b928d388d06efdcb403b61d0106135672653e0c1f01a66070c819b207a23f441cad06fa9cc02815a86d93b040077f08bc1e431d50201a75cb2b05d7218a81 (cond (Nat.blt j 26) 0x41cf9063921f2d528127f4bd87c954a041be4471004a8a9c193d06b075c01db60745bc06ccc1af70608dffcb07e840321c8810ec8728041da0060b4da14bc9ec506ccc03b6610172087db54a052dc1bbf4271b23b65a81524021f655281c7d954a05bec1de27ab06d94006ce93b9ea8898006a076b01c331204444ff5c1b39093b41e429c7a0195eb41cea003fd3f81b3827c069070b81f677c1e61076ac1f6b06ee168ce06a901aa27ac078ec1ce9a7c862a040778389e819c1c2c07d95d078fc3f41930dc96539041df81c1da85af06ba4415ff50b0633c42b52b42d26f252d81ce60c1bb55a04b4069fe9f258a81078dc07750fadc86539050a41ae628037218c100da867049d0192a7f84265aa526061077cc0150844142707688cd89a434b0073804c5762e070950f03c93a45a69f194a81721078c55fc5b0fe0006b85fac3d09c4192755e076801c271bc1770c1bad3f547a06d3ec428531a045c88a81afe17101c0f25a406bec9bc1f2c5764a3842931b05ac88a0026d681bff07ce10078c83c01923441b27075f00372a04109fc13accbd3d8989dc96a8fb098d29d0f41ba8009ad806ff41f36381e30075e83b93b41b27101eb229747ffb54219041ba64ba081a723c7c81d317760f9003b01bbf075e01f34581cab515d81bfd123003ac1bbe06c9002194cc1501d7606ff436a15201 0x1141ab606ad01f2d0ed7528041f284f71c398306dac02a50d41072e81da4580067c5967f0619c00a1b41d20073c019f067e06199db6a528164da93a041eaf00a0086522042ec8001eb406ef418676f006fe419ad7b70a007ac81eee0ff07ed41fb100d95350403655141481aab07c893b41ee207980015080013a00ea7528069d72d2c10768c18661c1d684f1060843b214a012897240c2d02e032194a01001aa307be01b3b075d7f64c424186a932a043bc1835265001ea707aa5ffa50ac42c1852b10b04150c42010ca8528041ca4fd9431905bea1ea50a8175da94a04182d66701fdc1aba074e8006095390006090187a001823063f40060881920001821c9db65a0407ffc96db4b0407fd63c01ff0cb807fb73501feb72590e4101fe37250864101fd81cb401fd77258424101fcf724c424101fc83f807f14f801fc032e1ce0101fb832e1ca0101fb032e0ca0101fa55a4007ba1fb407e700dc96304007b90032e5981001ee27a0001d2f62d001ee17b901f80c88007af8032e5501001d2a00ba95704007d857d4007ae92001eb800cb9460400749002ea5141001eb55f0001eff009863304007ac8b94007ab0024c8541001eaa0ed001ea9006321304007a9c018c8441001eaa0c4bc18627a0661078941b6a064b80372d0c1001ea87a807712d5bf06cd9e80aa81db9065801b84))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x106f8829c4f407a87780ae06d941bc1fa2001c3a063904bc694ee02875060b803b61081009842304ad45a403a1914107594d864db3b041df600ed866041a631fe1fb2f407890be01daea10824126f062e019ce6f0441e2f1fc409c89c4012806d062941f2a070cc18bd234766071bc1a230ed8708041bec2310fd17d76b763076b04941dff07c9c1b59f01a83d41f6307fb402e195c1068479965b94b06e5950241075ddb8d8ffae594e4146f0096543041bfb0710ed95280418819241a27791f4701b3606bf01b3206cd14e5da418790a3c86db4b061bb64e81076e803650d413418b700ca876047c5b36065ca84a041e302ea07880e07888507bd831d90a01c64db3b049810e898898c3fb1d601001c6ba76db4b071db612c107ba01e26c6ed94a07b3f69e810fec6580400749c1f620f2168077c81dee077a297210a81a65cb4b045fa10b6c6c16e50eda75804507880183b00ea874041c603e107b8c3fa99601a6ed94a0403bba76d84b043fa9d60107b88ef08b803aa1981267001f7f6fa06fc41f3852307be01e76079d06d4edd0981da1643b1d4a0165d72a5281076e8187d27306275ca84a049cdcac9d01eab528431a0723b65281060d400e00096545044d50c87adbf41c26965db4b0403b659012a7fb9654904183907af81be7061c419b7166077a9c81be02e81db407af32176d2c1 (cond (Nat.blt j 29) 0x42b81941cb50c29360789c1e290638c18e447b070b43a41b6707de03b5d42012e5075b01fbd07d942d16a0b7e307df41e610e7064903a401e02767ae16a0af0639c1f6c071d418ff7a60f613d7a8072c41a65061bc5a01e622311380ac4bd3f3381b8032a1c410bd064881e690799480e6578181f63062da9932cec12e80c28f50bb061b08e01fb0865d94b04ba82f49bc01d68c18e007ed81b77a5c642a05b06c2352e907e00287e063e41cb7101f3a07da81ef4079d91f56841e0187807ed10e01bfb07957ca6ed84a041cc1d4007594af01f3007cf29db252c107bc41e73b965209069fb61281062e610f6c6c106dcc013d0a2062e81f3f071a018f226977b072901a385c1c222671e7079ac6cde85de41f3d641e71078cc18f62c28a900d76430419897b422fa86db4b042e47e45a84db2b04b7a20a3d2e50c424106dc0cc41f6b2ef528310a040072a81f291371ad37a71db2a12810680799b1bb61281062063004d01e418b107cd81c3f063a4981dc81c7b068bc6f81e621aa778770132078b01f81b2f06cb41ec1fa207d101d350b1004cc1e018b007cd41c3e063a08fddc41c7a068b86f41e611a977776f07ccc1d52984c41e2b3bc075b81f2d17f27664ab41fa10b014194dd840c1b2e06d901f403619041001c3c06399dbc1c78068b06ec1c7407e8c1e15b81e81e5d941dfc639 0x41df407abdd36a4e81c7da94a041f750130a1b01e7e06584307af019bb3828741a81fe074940219514106e901bbe07f8c1fa90779018ff077b81e62065e01966064f0dc41eb50f127a7ef0e507107aac2b419b800a075bcc1a4079f91066cc698ac8293307ee01f3407cc83f019b7d7eb96a041b3e074881da40086543041ea80eb301fa60e2073ac1ab71c1abd079f8606cba8431907ee50c64172e0eb7fa120528430a041a818e0078f1d72a0e81336001fa10fc0705650e8003981d7f079a43ec00c5ec1e752019aa17d2a917406de01b7607fbc1feb652931b041c2d0f21e206cd59d5a9863ad064bc1ce7005e41e731819a80a0fc5eca9c28f3076f01d6000b932305ca9ee41b7307ca83c01fe8066dc1b33070ac1e7000b9431041932073806fe1976d2c16a2865a94b04ea01ce2064a80174079b8a881cb91767350a0f1ac42ec18f37b407107ec81f7807dd81cbd072841a710bc064ac187b2201c28ec076dc1d3b0f8965b32b05c941b7006db81fe9070902f01fe3852b31b041fbc638a7c852a0432a58a01079a32a76d2c1064a82e83bdfa401e627c7b41700b5063b41f72071ec19257ac7ae072dc1a6b061d41b1cbdaac3f0572000db3140650acc6c106ff52a7c942a041fb5007889e1ec05b02c418e907db81c7706485ea03e1ea81cb30699c7d81f6c07ea0283206772b6a7)) (cond (Nat.blt j 31) 0x106bb480be1c196f06eec197000196707f9c1d7007fcc1b260a2e71d76d2c106894292807c901efa00dc645071fb65281c74db3b041fbf0c2e710f6c6c1065a41bb3065a8286007894016c065916d4024c40c10a180283e0668c1eab0708c2c210b646c16250fd001dc3068a49887b0183c0659c1d6707fa87a81ee4067e428b8066b41eec064d81e29064e41d3f07df11d41e2707ee2971d0a81077b8283b0658000750a2b87a84b11cc9801e252f607b81aa419a306e141fa473406cec297e07fb01b41ef0064d41b2306bf41aef07b901eee07ef019fb06bac1d3d0f007ed81e27f964219041b32a74b93b04fe2ea3e5ac15b40669000710a2a81ebc065fc1a87901ebe067cc1f700a2c91bc8f01e2106106fd5f2a4067d4206958023b1e5060d478c1ebd070067c8032195010c854280419f206907db428a700b654504bb81d3d00654310418322760c75428041d5082010a3c419f007bfc8066c0197400ed65404aa03b550a010b33f7201e78101ea81d536a4e810eda85804196a00187c25d3218e811400a694957e28bb4507aea152a4ec107688196a2a10ad3f1642b10b045079c618f6c6c102ea190e4118fb5098c4281001d7a07fb41fb306ba81eab1fee4c824157606eac0258c84112c2e43aea18c64175eb94a0419260e7520804006b91dc8196a0f4064e95e03c85a81ba60e8 (cond (Nat.blt j 32) 0x106ae4ef3abf7168101b22507d888bc1c330a2a9ac4182d067b4c88d91fdddcc1877077f41c655019ad12e2ae238062a01c3d07af41c25075fd384297e274612060c01ceb4c293f074c41f2e067c51ec6d91076bc307cc01afd00ca87004186506cb002ac236062994074070ec18af076b5907d80182b074bc1a3700dc8570723659681c8da95a071536cec1067dc19e10ec54280723b656813e114efdfdf2bb6568100da8550432950a011003ca888b0187c06c861e950a810609e9536cec1ecfda5a0401b40a0a8282806d941b351c3e41d7907c81cc05c4183c007f81c220a1e41cba066f03b614a010a4b47e429a306ef41b6906dcca8c0250c4c1064a81efd07bec197a072d0ae019be0fb0a1ac18d1a0031d4901854db3b043d0282506d805b1d7219281075cc183672a007e01bfc064a4192506d902869064981cb0007dc1bf90a4d8029d89010649c2867074f01b62072b819b40649000a9541a3b07eb821f50a306fe428700120a8501a3a07eb41bea0a3a419be07bf49cc7f4186d065e01d7807fec1b2e00b943704183b0a0e029321fa07bd01a29065981e390a6f829d8ca01077c0197107ad81968075b81ff1075881c2a07cb429330a10a2fd290707bfc507fa4021d0cc107ac41dfd632064e05dc19745e075c842a0419aeeafb97a044a84b42d80065a41ff506ca29fb65281 0x107da99068e418e36c18ea7b03f6728531a05b0a2ec189600df8183107507df1eb418b1078dc9948e0ba09c818e207bdd3ec9a41c6d0a391badec81867073201d7d0778428740638cc9c1deb064d180b00d8542805eb403619581068e45071d41cff063a428b81019f6372a3596c100ca855048bc7c41f644c1a3345506391d58fc002e326d062f41c72077901c01d6607ce986b207d941b325c187b06d88026c062f41c670a2f81bcb8818bc4f5075941a710a2d8197106ca41b27068c41a2f72407cf41a6b201f394b006d841868061e9eb818714f06e21018a0153b818060631c006e07dd49881c660a2f5b9018602317ab073f8ddc182a7a6062a81e30070e01db22e126b062ed3d01d6407fb41a200663028b5065c01b6606ca21d36cec106c94286c068bc1a2d062ec1a01f3b064b100a8069a5e98607cdd2b81b3f0619818787ac061bd3b9b8002a54c41061f72976cec14ea703f21ca017b23f6968100994be81a0aec18b53710769828f8067aea32596810da872804f907b818b9a8ed65a0418b4063ec18bb078cc192c064a2a5758ec100db01ee57ff06307da9dec187f078948dc1c3b0a2c9ae41835067d41801841cf3233070b41da722e2b6260062c01d39073bc28a82418246a51b40ee00ca755069f150a811e107cac2860854cb3b069532cec12c19e20a85428043a950a01)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x14e90a484edd743222d0a3dc1a6813d07e9403ba061b42c41fb87e9063b41e73071ec1df527b3240a2981a231741429200a3f8db07801ce30699db981fae1be0028af704c01be60b006fa802a59141341a3b061cc1db7069841c79077cc1ba733607ee81fb6066d81eff2793763b8061adf9c18eb079c48e01bb907e90032591410a39c9e4c854d08a01eae4250a1e428a50a28c5c4036191413680ea8658041a6257d07ea41f7f061b69db2d2c11e1066c42b81f63079f45ac2c81a21072f431d48201002a41fb0061ed53b206195f8418e5079acbf0a9818f6078843981a220e80a6f0f0da581c37ba85439043bc1f7f07dc01b7a2400a727136252d2fa07afc1dff0a7d8bc028f23c28f62a4063d039818f53b00e44c186307eb9efc18e3079a41c71077ac38c8ec02e191c10a6b01fa506922133a077f01c340a1068e01ef600ed854040218c8010e54791c1924079a061436a59601068bc18671714e3842b10b050a0c428107ce50d00077b81e70072803b0007d9daac3844068acc9c18630019b600d9635041c7d0e507cd41975528631a043a0dec1f641f10bf0be0689802ee278063a01df3067d01ec2781df1070a41a3122307db8183c0019fd07a07e84186c0a4c88d81a26060f9480bb41eb2077c801d50981276063981c7b063bccac9a4e89322a172cec122a36596811ff1f7 (cond (Nat.blt j 35) 0x5dec18ef07eb800e3181ce127b10fb0306ff49a41ea10789d94ed06c1071a0186b0038440c9652804af559828bf064b8197f0043102041c6b061ac99c186e07a8403e7061e82f81fe57f62bb564072a018fa078881ea0282a630a4b5cd018b00c2069c019e006ed81c828bd065f4192c00ae958c1de5078a428bc065f0192b002f01fe327f202a610a4adfe5cc81a0f9418787f4063e01e7e32f2b9064a41db223d562560060d02a337f5068c09b81fa4141f74187652db1b0419770c1de30a2e81931078c41f83d81a01a41aa1066f41b41b7506dbc0260c9c1069f01cc2a01fa44fb2bc06eb01b7c06394032c2b606498194f89fc80254c48126a00c953504197307dfc02a54d410b607ef420a8ec292572c062a02a39061c9fb818f2079e01ca0077e81dac0a0d41a68066e02b81bae06dc01b6a0a2d41a78064b02c41e43c41bc2901fa04f72b806ea01b780638400613be061c42d41fbc7ed063c41e772b20f1109fcca01cbf23e0c186e72bfb642190428ed0a2cc4d02923072d01dbc06ef81bea072b01ce2181fa907be01a29485069981f6c069805e4dec18781a71003bc061bc2cc1fba7eb063bc1e75072f48f1f071f41df72b00ef00b9647049f0c9418a42828b10a2bc4c81dba06fb01bbc06fa01a64066e4462207e9cde501f5068f818760649c3068985ddaf81f6a086941ce0 0x114037214c106dd81bae066b3ee54864132806aec28380a9801ff806aa029b5072bc1fa3066d019b50768c2066981a20066cc19b00a7f41e37066bc1e39066b819ec0a598038297b0a5dddc5dd01e382e901348d06ae41ff60a0d81aa60a6ec2878066881cad0a8844faa32152813717666760a3a428ed0a5d419f3072b819fd542961b0419be066d8286e281968fb9530904286173e06dd01f7e00f381ca92bc06ed436d94e01069801be20688c029d4c8107fc82ae007de41f7b00a543507236d968100a75460693214e810a3902aa60a4b01ca50a5b01a7a066d81a2f2a906aadd0a586c106db028370060a0c001428690040a1d000c29a800306ef40081be0001de706bccbb83c540d965280420a1bde941df806ac828ef062a400ef481ced0a4d9cad007fd8ac8bb04ac1de52702c2a3e0a3b828e6062a0183b27a181aaf07ef41aeb149dc1f7b07ac4187e061ed906cc2c1729641a060a590681060ac292d063dde8c1fb6001de12e81c28ea06290e0eb07fc8ab818370da6528041aaa07ee01ae62b40d86528041aaf3f21c18220739c293007dac0194c8010096524040258c801722339064cc18a2267071d02a44841e01f72761065f018260a49c182577d063c41fb00030e5201ce30a4b1c8463ee062841dbb266077a41bff26b07dbc1e29631b40b041c68065e818240a4941823)) (cond (Nat.blt j 37) 0x15bd296429531a041a6b070ee94ed86c106ea01baa0a2f41aec33d068e05068d81da2001a56e01cb30a48060a8b81e6d06e9c1ead00ba533041fb806798035950c187a532a0419fcca9d65b04297e0678418767aa001901871061d43067fc19f80095420041d37065a4297c072bd6d802f83325a10a0a40063741bff064a8032a1c81573071b81d200a09c1d3c0a6ac1cac068b55c819e40a3dc03215101c8da94a041bb8077f819b6063d01d32067e41a3e067e81b7c01f7990a29019ae0a79c29bf06ac81ae500ca9630428610a08500a7ac1fb407ad81eaa078e01e2c066c028ff071801cfa071a0297d0a4b472020a69c29a50a6841cfc065d82abb069901f7806aa41bbc77b066ccae1df8061c7576429bd1019bf1c1ae30a0a82a23066c428a2068fc1daf0a1802a6806ac029b3063c428200a7e01dff066b01cb7066b81a28067841a2906788296e84db73a041c70067e419f40abd9ccad82c106fa419bb066c41da9066e419b8078f41b77066d419b3067c8065469606b8028270a88019ae0a1fc1a3c0a0f42a6506ab429b0063b81ffd0a6e819a90aafc28f10a3b429a1064c41c360688419ab067c96ba50ad86c106f9419b90aaf019af0769c28e0066dc1e3b06dd419b2066c419b40a5a819b3067c00498067e58f428ef067d005164574c29b50a1f01a390a5d81da7072d41ab9 (cond (Nat.blt j 38) 0x107ae0a0819a9062edfec29419ac073d01a607ef069881a2606fa01bee768766001eb72fe0a3c01aad077dc1b42865337065079a424521c07b86f707fe01de0064f00329d10106f941af70a4d9cae936d4e81063e9396546d82c142a951a040073fc1a2d063f818b3060c4d38f0a3e828f8062d5ce41f6340007e07f0a3a41aa6069bc70a6ec2961365077d880a6f41fa00758029e3067e428ab0660a0f94073b8507fc819fb0a4ac3065fc2a3107ac0bdf29f596c10c00a007fc019f9065fdfc419a6065d01ec1cea581db60669c19fc065d400630a0ec1cfb065f1b0a8b81ff76a3201a29063e818af060b4928b0a3d828f4062c5cd41f3f30007a07b0a00620a3941aa2077c959402a10c41069a8021d09810a6d4293b33f00863260429b607de41d390a6f019f20a29028370a8c81cf706ee4bbc036d94010609c8065dd60a8a41ff267e00b95350654ed86c10688818f3062a01826931b60b065d2d8ec1a74b63b0428ec0a3a818a772b07cd72a758ec1001bc1c01cc1bb10a1f212a5ce81077a04072f81a3f065c5f8c197806d072f01bb2201876065e59901af406f901fea069802879068fa132a4e81068a41da706598007206c06d0a2dc1a74068f4283907790bf01eba0aac429395a0067841cee071f96fc292b072e8800984310402e10c41072e81ea400db6400403595141201972 0x10678019e2372071e41c6b0639ce749632a041b780a08000bf0bd0e20e307af4dc01c770a2a02e41d7f0a8881e3300c85240429f1069a01a650a49cdd41d3e076801a710a8ac1826063b01aad0b20669019ac06d92a76d968106ab4287f84da63a041b70002fc1f270abf829a60a1074f56802879074e57b4e07cdc02d8c50136b1019b9cadb64a04e981c710a5a81fb90a2882cd7c07a029721c19a7068cc20ad382a26075ec00bc369071c028a10b207e57da8db65a041c6107cd4286d101d370a7881b2c063f6a16d8ec185db63a041b39065c000b87a406af81c7406ce000b50b75f70790a1c419b20ca973804ca81c3c0a9ac1cfe0c9532804282306fcc308286706c9829bc074c5e841abb071c41b35002b81e28069fda9029fd075c805e3069fc1a3506ccc00b20ad0b00ac074c01d028f7068841d2c37306ad01e245829eb07eb81d6e0a7c41c028b91029fb0a7e41d700acddf0789830689e12a54a81073e5fb8282107ffc1de706fb41bef36506cc59e01ab70a2d9cd01c257720028f7071801e26065f019750a2f41c2c0028f406ac41d2d0828ec070fc1fc28741ba0709c00a90a80ae0ac0a3cc1ab0069e419fd070074b0dbc1e204829e707ea81b01d6a0a7b55bc2aa60a1a0d981a2306891d0a5ad10a794b0a6cc29630a58419a600d8544040361d1010aa801c320a8e42822))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x1542b60b041c3a63b003f43f029622418323e40c1f75962b61b041db80a8ec1afe0aaa4283607bd828720aea5c941d260a7ac1a6b065a01829072f81d760678c1b41ba20e00e6069c428ff0a8fc1b220ade4183c06d9cdd8182a003ec3e87060c0f882960069a81967072f41d753a8072841caf101d7706aa019e20679c1b2106e84292806df42a710a3f828bec7db65a05ea03b019bfa4c753a05af828670a7f01c3d06da8292a103c800f70f80f210182d0ae95c841d220a79c1d763a5072b028bd0ee0b80a6b5bc4293d0699c5981964072e82ba10a7fc29b30a9850dc28bb06df96e58a1e85a963a041ae2066ac193906dcc1b68fb961090400f53b60c29e4073fc1f67073dc1f3306bb02ba407b8c29ba077bc3618ca01071e81ee406b9800ed0f30f10b50a2b42938069881f3b0acc829ba2039802594c01075e81ab36f70a9fc286807da829393780addc29f7073d81cfe078902a390a68c29af94b653a0419ef0a5d01cbb0a48819ee429651a04297d97b653a041f75a4b653a042a5cca010a70a5b8193f068067003b03982b81d6a5ad0a2981d66381ee63790db6548051067981c7f0a2c03847d8321502010aa07a98297f07f9860759880a7c41f64009631404287b0063103041aec06ce419610c84208041929067feea14c641068c81b660a1b8197d065fc00e50e30a70a1fc1ebf (cond (Nat.blt j 41) 0x106ed8e9019ee2f80a00a2d8e964c6cc2c107ae40078801e360a1b0bac1bb4067b00137501e31073dca07dd45e41e250a1b42825077fc1b790a9d801364c1cf2102a25075801d3c074f8fd0283c00ba641041df707c8c2a74072ed1081cf707cd41f7306ed41b7706c9c2823078bc0078c0a98a900133073bc2b290a0ec1f7b2601ab0a9c85073d5a9802e5944106a841ce23e40ab8428f706d941b66128070b01f7c06da25950c6412a323c23f260268601e7307fa428e90a4f81fe306ec53a0bd18e190a4c2c126407af028b800c12f073bc1d7500a9635041fee07cb828e007db01d3a07ca01bae0096414041af33ba072cc1aff0064103048ec1ce017d066a028f10a3901ea6122237004ac80a7f00258c5410096317041a7c069e0fb41f23074d41df13b6072bc506bbc2a68072f41e790a3b8dd03fc8d04073941ceb07ca41ba906bec7c41e2385db64a047c41b6a07d981d32077e029f7642b31b047c81fb9004983069e41f2006c3ea077b82a650db6528041a740a3b18d819b916e077fc29f41ee074bc1b677af07d8c1ba1173004903f82969069cd0073981831065c0183900a96320419ab0aec0fa802990d4172b00a9646041d2b0a7c01d7f1c2aae0a1dc1f7907bec1b23181dbd141dbf0a9a81aec0e50e06310a399be829b60e1073b41c790e9069dc2a50820106acfd9508241 0x1005d01c85d41fbd06fec4d0293a0a4f01901ae4073ad09c1c6f06ea01ba907efc1babf96543904b98fe13fc8d4a8c9ec02ea19c1071bc1a27070b4500b96310422a3072e81cbc0609428ae2ac5740153698e810a2b95c8aa818230a4a01bec2a2001da7a54b93b049fc1cb4005b4032a1d01063e0296d67d079984ac29310a4cc2a3b075d906c1abb0acf8ff829e3071b01c6606e80f1428764a827166923800c8644049c81c672a80a4f02a20a84b93b071f6a12810a8889bc1d7f06fcc1823005a01ab73fa06df170ace82a3107ce8ff070a4ec2a3707cf82a710afec6071901be64f300eda74041e2b0a1ac18213e40aa9908c1a762029f2081da3239075f42938074d42a20005985941be83f806de81c624f1079a81e303b506eaea1364ec10a3b4dc19d4d9029360718c2962338ecfb97a041fa433f0a88cbf401630afc9594606ac8fd41b770a6e920acd42a2c07cd4fdc032d94010a4d42a310afd4a9430aa8428662b44eda86b93b049f80078a01e22069bc2874fb94219041d7b074c429300a7f81c3d07dfccc8013e06ab4fc01b720a190b078802a7d01a66e0a8b01d671c1e370a490fdc2934078ac6ad3a01b3577d00b964504ac41f70142bb40a9ec2a774e00086420059ac20a8801b7d2ee2a7067bc1bb701713a66b078d01b322af07db81aad07cd02a29075902a277e45a1)) (cond (Nat.blt j 43) 0x10aae82a7c06fa01daf0a2ec1be90b1801beb2a407fc428730a9d080abc02aee07acc1e79420c84d93b042071006bc6b82b7500ba651041c302a43b03390e9bb212810028bc06fc429343ab3a9c84e93b0400a2b01bec06fc4cfc1bf0006a46a01af843b0cb6508041f3c077074e0296d072881bbb0abd42aeb07ff019e207ff82c2573d078d15e41de800b9215041f63654910b0428ba66e070a0292e53d576006902886941c2b242af20abb82ae80b0d81ff90b0b81e7146b0a2ed0915f15c55c15e4296c690d4296a0ca7548041bb707fb99536cac152e181c81af20a3dfe5950a410acc41c7c2a90c28b60779029af0a90699c1db4a75b93b054901c2b005fc1c7c068d02b7207fa8296706ff01ce8070b0ac948c3b55020152607ced48c007b0b09c1e6a0a2d15a81c429751ec06dd828be0a2c8bc95d01bfa0a2b15b41a32005f05f41e81c230a2941cc1a0296413c0a589107f94aa82bbc1f54b60aaf02ab8250dc2974076a54a01af006dd428bd2b852107ddc02d90c411e917207ec198462ab2a70a1c0794f9c1efc067e4282e0c1a30087c55c4ad9a8c182f0a4d1ef01bf806f7fb001e02972060ac283b06fdc7a4007706dc81efa067dc282c5693381ef6aa061d90a18c2811e9963b10b057ec2920001d05dc1aea07dc4019508c10a2881b3c7b66370609828360bc7f5068a81bf2 (cond (Nat.blt j 44) 0x10021000e31e696b653a041ba8072ec01e41e30e10600ace829e70a6c429a70a5f81c37069e140a6ec1df006cdc1bbc0a4901fbe0065323051c01d690bf06fd41bb83e30a2b41e6733807fdcd0a39508c1bb4070a82af81c28eb141c2c077b418230a8101c29682823061b41bfd071956801bb506e941f3f63306ccd196a1b24ec10a1d98a219364ec1002f429200a28818bc2b30cedc2aa7002f0283306e941bbc062ec1be40698800a0981de8428625002e86f46f190a78029aa0a68029770accc1c30069c4d0a6d01b3007edc2e428fd46a06fbc70a2fc1c24526320a04019480c10065213041d6e0a5fc1bb24740ac8c2afd079e01ea65b0061a258ac42c1428070ec2961c86d93b055bd6a1db400b41b71b64c29ba0a690297a0a5c42b2d070a81a6b1c29ae06ca81fb1464075ac297c06fa428f706ebc1de34710abd82af4079fc1eb70a3accac1c390a3955b96b297218a810c2b230a0a969c1f72546320a056941bfa0a4f401b30b11b44029b70a68429770a5b82b2a0709c1a68111b829ab0a3d02af307ad01b2707eb91841d680a5e41bac079f0ca028e25a953c0a3a01c3656b07ad82af10a2f01b210054213048ac0295090107fe81be90aaec7d87006c42801b200a4942ba3467075841d3f463072ec1c0297606e981be406f9429b00a6901cab078d4906bf81be706fe81ff9 0x10020c4c82835003062072d000c19c1df5002232077b800c276200322f072d800c607eac00c2a310030ad80010a1419be00528bd401527c18bd0060adb0021f4018b600807bbc020c59518c428100625406fa80192c40195222129007441fbd0085429340070fc5818af0070fb07ff001c2a2a007541a350075001d500810071f8071ec0187d53ac019106b8c01d0068b0018f0d8740804010d06fe40107c81da60041f11270031f0075d80091f00101fe80041ed06cf000c3a41be40020e806cf801ea1440c7a4247c0a7841cf6073b018b206ff4293e067b01bf00afa41a23071b01aaf068901e2e0a3f800d1b80082c25))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 45 700 46 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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


namespace OMACombCase3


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,false)],[(291,true)]]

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
  (cond (Nat.blt j 17) (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013c094210804013a08421080401380742108040136064210804013405421080401321330c321080401301310b3210804012e12f0a3210804012c12d093210804012a12b083210804012812907321080401261270632108040124125053210804006000fedc404006500fedb504008800189b00edcb40406403b729010018c03f6e501001840372e4c101f00dba950404403b7218100f00edc8404064036e610101700db98204018036a610100400ca984040000003f0402ea600100000013c100edc740400a700b98710401003b6d9410000001fc100edb6304010036e598100000023c100db964040440326184100f00b98650403402e6184100b00a98610406c02e5d941001d00361d941001c80361d841001c002a1d841001b81ac0261d94100f00b98550403402a6144100e00c975104006900d875504006700c875504006500c875304006300c87510400616c0261d541002380798009875304006300c765404006100c76500407c02dd948101d00b76500406c029d95010190097654040280261d14100e008754704030021d51410110076546040000001f040261ccc100000003c1008763704000000af04021d4dc100600765360401001d949810000000bc10076524040300148410100a00521020402001484001006004210204010010840010000002fc100000ef0400c84081 0x1006cc3fb71e01006c43b729e01006ec3f6e5e01006b43b721e01002c032ea1e01006a43b729a01006cc3f6e5a01006943b729601006bc3f6e5601006843b7216010029032ea1601005f43b7196010058032e59601008b83b5d9601005dc3b721201001e832ea1201005fc36e61201004d832e61201005b036a61201005a832a61201005ac3b71d201004b832e5d201004b032e59201001a832e95201004a032e55201007d831d95201007d029d95201004f43fb70e01004ec3b728e01004e43b720e0101c0cba8380400fa0cb98380401300da983804012e0ca983804012f0edc73804012d0edc6380400f00cb96380401290edc5380401bc0c765380401ba0a765380401230edc4380401b607654380400ff0edc828040000005f0432ea0a01003e83b71ca01002f432e58a01006ac31d94a01006a429d94a010069c1d950a01003c03b71c2010068c1d950201003b03b70c201005fc1d94c201005f41d948201005ec1d9442010069431cc42010068c1d8c4201006841d4c4201005fc350c4201005f4210c4201005ec1d0c4201005e836c84201005e032c84201005d832484201005d032084201005c831c84201005c021c84201005b82d884201005b025884201005a821884201005a01d88420100598254842010059021484201005881d4842010058019484201004f831084201) (cond (Nat.blt j 3) 0x101832998643290405bf950ca41014fb543290404bad50ca41010db543290403ae950ca4100cb95432904028cae6150ca41008f6543290401b9950ca41004b65432904000000df065950ca4100ae7fb6d8641003f3eea5864100ad7fb6d464100acfb6d94641003daea59464100b9ae619464100ab7fb6d064100aafb6d90641003baea590641003b2ea55064100cb0c9a61d5064100aea6195064100a87b6d8c64100392ea58c64100ad2e618c641009efb6d4c641002faea54c64100afae614c64100ab26194c641009cffb6c8641002dbeea48641002d2ea5c8641009b7b6d88641002c2ea58864100a82e618864100bacba261d8864100997b6d48641002a2ea54864100aa2e614864100b98b8261d48641009d261948641008efb6d08641001faea50864100ae261d08641009f261508641008cffb6d8241008c7fb6d424100ad8ac2e61d4241008b7fb6d0241008afb6d5024100ac0aaa61d50241008fa6194c24100897fb6c8241001a2ea54824100aa0a8a61d48241008da61948241007f7fb6c424100183eea44241007e7b6d8424101cba951090401f5edb41090401ec0fedca80401ea0fedc980401e80fedc880401e60edca880403c3f6ea201007883b726201007b03f6e6201006ec3faa6201006e43f6a6201006dc3b6a6201006d43f2a62010021a4006c82e832ea6201 0x404be438210a0404bc437210a0404ba546210a0404b8536210a0404b6436210a0404b4435210a0403f7fedb75904043fdca975904043d238eba97590404783f1edb8759040476dca875904047446edc9875904047246cfb9875904047046aeb987590403e7fedb65904022afba9659040228eba9659040462fb987490403bffedb649040222fba9649040220eba96490403b9fedb5490401fceba954904043c436b9875490403b3edb65490401f6ba965490403e6b9865490403adfedb6290401f0eba96290403f21eeba9762904042bdc87629040429ba87629040427424b9876290403a1fedb5290403e91e4ba97529040424dc87529040422da87529040420ba875290403fe3f8b987529040375edb6529040332dcb65290401b6ba965290403a6b98652904036dfedb4290403ecb987429040369edb64290401acba964290403e93e698764290401a8ba954290403e83e2987542904037698654290402e933dfedb3290402e9feda3290402e9feb93290402e9dca83290402e917aba973290402e7dc873290402e53b2d9873290402e33b0b9873290400c99400c998008ed002e23b13ab98753290402e0fb653290402bef9653290402bcb9653290402ba3399865329040066b984329040064b97432904006237d9874329040060fb643290407bad90ca4101cba643290406ae590ca41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1013b618ea4ac1013b614ea4ac1013960ea5ca810138e0ea58a810138dcea58a81012fe0ea54a81012fdcea54a81012ee0e994a81012edce994a81012de0ea50a81012d60e950a81016a168a1d658ac1016821d258ac1012c55fa1ce58ac10098610e58ac1008fdd0e58ac1008f550e58ac1015da1d254ac10129d5d21ce54ac1008de10e54ac1008d5d0e54ac1015c55ba1da50ac1015c95b21d650ac10148219650ac1011ed5a21ce50ac1011ed3f218e50ac1011ed94e50ac10158a1e594a81011c60e594a81011be0e5d0a81014f21e590a81011ae0e590a81014e21e550a810119e0e550a810119dce194a81014e1d6190a810118dce190a8101185ce150a81014e47c50dd94a8100bbaa52e46c1005f194ee46c100baaa56d86c1005e294ed86c100b9aa4ad86c1005ce58ed46c100b8aa4ad46c1005be58ed06c1005ba94ed06c100af2a4ad06c100aeaa56c86c100ae2a52c86c10059a54ec86c10059194ec86c1013d13ba1d6586c1013b21ce586c1013aa1ca586c1013a21ca546c1004e994e506c1013921ce486c1004d92a214e486c1013b509d9468100a8aa56d82c100a82a4ac42c1013d196c84281012e21ce442c1011f214e442c1011ea14a442c1012ca1e54c281013a92c21e484281013a1ce484281013998e484281013914e484281013890e484281013814e084281 0x1017e70f6a0a81017df0f65ca81017d70f61ca81017cf0f6d8a8100eb50f6d8a81017bf0f658a81017b70f618a81017af0f5d8a81017a70f694a810179f0f654a81017b60f654a810178f0f614a81017870f5d4a81016ff0f594a81016f70f6d0a810178e0f6d0a810178e9cf2cac1017861cf2cac100dc5d0f2cac10179ddb2e4a81017956d68f2e4a810178d6e5cf2e4a81016d60f2a4a81016d5cf2a4a81016cdcf2a0a81016ae8f25ca81016b60f25ca810169e8f21ca81016968f2d8a81016a5cf2d8a8100ce50f2d8a810168e0f298a81015f68f258a81015fe0f258a81015e68f218a81015f5cf218a81015d68f1d8a81015e5cf294a81015c68f254a81015ce0f254a81015b68f214a81015c5cf214a81015a68f1d4a8100bfd0f1d4a81015968f194a810159e0f194a810159dcf194a810158e0f250a81014f68f210a81014ee8f1d0a81014fdcf190a81014de8f150a8100fb2a5ed8ac1018b21d6d8ac100fa2a52d8ac1014e654ed8ac100b9610ed8ac100b8dd0ed8ac100f82a5ed4ac1017f61dad4ac100ef2a52d4ac101494eeaa4ed4ac101496a0ed4ac10148e60ed4ac10148e5ced4ac100ecaa5ed0ac1017b261ed0ac1017c21d6d0ac1013e660ed0ac1013e61ced0ac1013ee54ed0ac1013e594ed0ac1013c60ed94a81013be0ed90a810178a1d6a4ac1013b61cea4ac1) (cond (Nat.blt j 7) 0x1ba9f65b0407edb97f65b0407a1db6eb5b0405e4ba9e65b0407e7b97e65b0400608a1fb6968101f8ea5f6d6c101ffb21f6d6c101ff1fda61f6d6c101ef725f596c101fe321f596c101fdaa1f596c1016c71f6e9681016bdfca1f6e968101dbb236e568101db31f6e568101da9fb21f6e568101faa1f6a568101fa21f6d968101f9a1f69968101f921f65968101f8aa1f196c1018ddf821f2e968101bd69f2e568101bcdef21f2e568101eea1f2a568101ee21f2d968101eda1f25968101ddd5caa5ed96c101ecaa1ed96c101ec1eaa61ed96c101eba1ea5968101c976db952c101eaa1d76d2c101ea21d7652c101c921f6e528101c8b176e528101c81d76e528101bf9976e528101ad61f2e528101acddb2e528101ac5d72e528101abd972e5281014d2a5ae52c101dd21d6e52c1014c2a5ed92c1014baa56d92c101dba1d6d92c101d9a61ed52c1014a2a5ad52c10149aa6d9528101d8e1daa52c101d921d6a52c101d89cf21d6592c101bc2196552c101ce21e59528101aeb1f6e4e8101cd21e594e8101cca1e590e8101cc21e550e8101cc61db6cac101cca1d76cac1018e724f6cac1018dea4f6cac1018e71cf6cac1018de1cf6cac1018de98f6cac1018d658f6cac1018d694f6cac1018ce54f6cac1018c594f6cac100ef550f6cac1018a71cf58ac1019e17f70f6e4a81017ef0f6a4a81 0x590ca96280432a14e01da9eb6b06a176d2c16806b05606a6060bc185d0f80fd984805485fbee610864153c0fc873805c32362fc8fdb4a043210820113f00db6550723f6da810fed988043f6d52014ed7bd6ae060f91cd79c03f6e9016a06b56b967076a6fd1acb95420907ad508241ca7db6b043f655201d96eb5b07b65486410fd9648055a032190e01212cafdb8a0432a54a010ca8638076a7ad6c1a86db4b043fb6a201019d43f29ce01ca9db5b04c9c04ba7aa1285ec00b652304afce943f660e010c874380419c5a51ed88dce406664b67a612466263a63e0b60625e84b847a2bc2ba3a27386f5622105a03f2a0e010a87438050f00060bb2bf6e68101ff7b7ea628100182acadb98a0407fcc8edc7a0400609b2b6e5e81001824c8db97a0400608aa36e5e8100187f87fed6a0407f9db7eb6b0400618365fadac1001879d87eb6b0407eca8edc6a040061d61fb69a81001838c97db6b040060daa5f6dac100186fc87db6b040061b6a1f6dac100186b061a261f6dac1018a71f6e9a810189c186787dba6a0407e6c8db96a0407e4a8db96a0407e2c7db96a0407e0060fe1f6e5a8100183d87da96a040060eea1f2dac1001839060da61f2dac1001837a87c96b04076fa8cb96a04076da7cb96a04076b060c61f2e5a8100182f87ca96a040060b4182a987ba6b0407a7edbf65b0405ea))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x160ef94b000676fb6ff3d6ed5c559c6e45f45dc58448c3bc186706185aa418ea6a1ed6521905188021d0c010e24fd0ca84380437af063150b1f8fae5952410018bd5203783767b10becafeb9a04043c06099eadf42800b965105adb6fe5b07f950c641b97e54b042a5d0e014254ef4a32c1863a84b62b0405b6061f4193b6ed6ef7260c8740805a0b20fc87480401d50081250c882c032e5981569dc96529046c86b82a5952017620b54832a1d2011ae77b0feba8804e954b4efcef5da15eb97219052d805ac0075430057dd7d52d97e46b1cccd138eb9621905d90eec05a776b0cb6548043d47c8feb6a07ad94c641eb65219041960060a12d9f894e0c7371e12594e81eb96519040062c8b0c96548054f3ae594a410feb988040061a9b855e54c45fc182166707c7c1e04cd606274321482010625a71c192000c8744041e432150e010c8430804fe6d950c2416a40c865480406ba0618c1d41c44b01ccce95c981786dc7566722094fe7f44ec6f36ae6e753606091766665a553c862829d50a0118aca7db5b04a2c36e006dca9db6b04dbc06e0571060fdad81c41b44a194fa7f06e34e8174494c818204d5b9406f33666255646d95082410c7542805bb59b0321cc2010075300053513a832194e01b965309071f659681ed9621907ad94c241c8fdb5a0432150a016bc061b12857ed06af069 0x41f818019a36ee63c5f45aa5a22622a60639003eea54172900feba604cc1e90c6a36ab67f67d0608c18212b21f41f212300eb65506a5bad6c1d8feb5a044883f449c2d910fd8738043921f6552816b5128d9feb5a041876130ed95109041ef2bf662810ca9518044a44aaa1b6d6c112b0132355755a962f76b060d829d50e015aa066c03f83064bd8981d802a1cc0112a01062c76c232060cd6a05c03c9699b066996b179018b41b25720658dda9e841b003f2a10117107312606088a47b0c8652807725952415a700ca966071f6a5a810ca6528076bfae681eda65490723f69a8102e9948641b965219042871f699681227dafeb6a042fdda806226207dce5dc9fc049c291b5095828c40ca870805c42e27807852e293e8793ae54c6410088820026bd57d061ec1c568c07ff4264280628018aa0791fc7e907056c26c1c783ae5486413f956f1a7471e6542190405fa76a5dcc43fc1f1fa1331cd5f8019327a2167163123065bdfd8329d4e010c753080431d50e016fa52443e5e00ca865805ae418a716100c762205b9bae5086412af00c8626049829d6e52c10618dda83fae9e01eba821904009ddc4f18f5ec405fc060dc03ae594106e26063700654330550d886c15fd0623f83fe1aa1ed92c187a954a05c17400197e7f5433061944d49b96eb5b05e7e93f46250ca873806a1ed52c17b1) (cond (Nat.blt j 11) 0x418a30638948088802e594c101ac03b81cc4d9fb81823061e5bfc18752204819bb73c17723c0f966872a00b963305bb01a68064dd4c418ef2b7064bdddc1c402e590c10694667470628c1b53f0243406b46c1bc1be1621a75ae06853e36a00196d06288025cc9410ca972804025d0c012ec0ca9438053e50fd5dc1935014a9f8818715e00f41772a596414f54f300a98300418fe1a8729651a0443651807be5bc0f07e2061b4d87a962a051fc68c18fb1a51b1cafed9a065cad46c1d97e54b04d8006a27f26ee061907bd26e60bd065943fb2a2017b87ba7bc0619c790d8878078859c4c85885dd0072380372a44112d141923063fd6c58c51bfb6a54a41060b772a486410b657f12384a953a0449006e80ed7ec060f87a4c6e071ecc1862767078068c13ec18f91790b487a964a0772a54641ca9eb5b072a7f96c1009651305ac418b4d96e54b05533b962b51b04067467300763020401d4c0817e26be060d06fc02e595c16b545ea818370618c18270ca954804b192ecb8c3c3fad94a410f416c1a232c0dcd92a12a83d832a5d2015777290018f057e4760f4dc96219043a55e402c18316e4624eda96590418a70688018a53230639ffad8864172817c32e32613623fad482414f53f75650ca97380407b61b319b0ca963807b6a546411384ef639510a07fad44241018f9ebdde1df1ec41827 0x418a37241f1771643ac18f1ed953090402e54cc10f0a7d954a071f655281feb53190560feda78056da8eb5b058d71f6a1a817ee0ff06add5e819a0d86eb5b06ea1886413e8014df72a54a414f087a953a042857fc06fd0075435041aa30ad7e3066858b5ad41d90c2010ca964805cc006f706a89bb949818346f0060c0183237036c17916a1650ae418982b02a837aa01be1bd8c06a85bb549418336ef060bc186850dbc37b73d8942ac484aedcf02a5ea5d254c28116372536a065804b40061992061f8a36d006543105cac18bb3ac52200b962105bb46e9ce832a152010b31642f6165061adc84193c1291a90ab2e0c7d964a043fb61e010c743080763ad96816203e0ba85219040068fc19b006d060901828060f44a1b2ee2ec061fc18b96492f02b72a58641179ca9ed6b0772a58a410097613053c93e13f0196c062a449ca8b2a7596c11204e51e516d952b61b045b9fe10dd842810127332320629c0066adb90b841ddff58845197f4b8c036ea0011b97fe2e60d3d1bbdd2594e817a11ed5ef1730710019a82be7fa5fe00cb9860432e1ce017fa064a0577eeda9629043d3236a5e8187b654a046e402b8075060ac72bc066cc6841edfd818a1064d1390e813b8193e00ed965041ac3e1e849cce9c5ac6df67ad96810074302056d4cac1c150d842c17213787e8da9e65b054fcdbc02b6)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x1001fcaf866019716e62b02652b2235062a8ab84bca062fc193530183e38dd90f85e41836009521304e22aeda921904dc14f9dcc5a48b888118862c054196e6e32af2320629caac4b073418bc064c81a7e7676ff6e172b1a722d067bc5d819f92adc7d865a04d261143fb60e0100d9832056f94b06210e0183024894db1dbc5947f10fb23fb5a811804019696be21d88688aa08f496bc1716fa067a81a792aa22d127feb65490418b6064b09ec03b619414245245b8feb421907597ad2c1d95eb4b050dd0bc4f81829365c7da95a047f407602419621b6120061dc192673367b26526073b6f36b53616bb6ff12f0678c4b9adc19ed060a41abd22b2ed950864143023700a8654042a194e0107542080490a8542805493fad08241d85eb4b040061bc667323d6eb339066ede90237d2385b76ed060943100063f4186e148f1af819b47f83fe3387a3063edca9cc8499ddddd47ec88b2a36dac122e0a86548072bfb62814c0733601aba779061a8186e0628c18419dcb1ca95a87e4871dfc18f52a00e37776dce4196c5d41a5062add8491c3066e1993b6594a416018dda01840062849f818f73e856800b952105ca47d83c1fec4b07fbfad4864106b8d69a1f654e811c19ab78a34b3f530e01cac186806172400ca876041863061f15778063b89e42f1dc147320659558d0345f9ce8329d0e01 0x57ad8d42f8a2744a5080083b4cb0ea86e40066891cd7fc19018a70a517c064b363ae5a811b72701e50c7520805e8d0a4c0a1b9642090761bad2c163300197d062881b6b4a0068d01b019a50a0066e5cb85dc1c91b819272f82ad60bb11d8f730304c8025884c1feb921904b87a952a048068874a92b056901a60341d4035d8dc1343fb58e01d7eb96a046b018019eb4a50054202041b41d8b5c1821ea50a81740076066bc025950c1725063f0684c06c066a0e1b65f33f9061f407a9060f190096533045fc19a6001c819ab7202ea27f061d01b3d06898196f47c1690642ec26f2bc46606390ba11a818e05f400b965004ead10619c8d49916d51b56cc8e40361cc81068d03fb5ce010685fb10186d473065063feb410904c5625f613fed964190503c006c163063cc18cd1ad56ad75eb4b05f001a818f10609818241ab06100186b06cd019fd54196e06906689bdcb8c9982c0bbc40054210041a2cb965419056a4dac8d000ad2ec36206bd84f4198197f60ab8036e1c016f32bd4c036a0c81271061981b2f067e019612be2612ae438062d8ae90f10c818b2757c0d00b64210402e5084156253647256053e5ea57e065d48a86175652b41b04dec18ad2257f91320ca95380549904281060f5ce54828101d065d818e4066bd6fdbb45a55b7b6a55241eda94190658ad06c156e529410a0418a5) (cond (Nat.blt j 15) 0x432d50e0100b954705f9c18e300b964105cd11f801e4067a92ec19747f50704796eb0698c00e40ec0689478c193e065cc2f9de8d98ba4d060addfb721952417ed067f8032a198106ac8db832994e012341598c18818f1a65d94b0470feda68043f36bae6281001b6c0e5067f802619441774065ac1823067dc7c0da1f981aac776067a51b02f06ec19e106e9c8d8bb8cf2ea195241865a94b04bbc19e5063ab6a7ad2c16396350b5069d53bc2940064c838019f976e3361b70b20b8064b9a069e9e898d988072322a87a65e62ed105e82ac6c42601aa8464063a007f51a40bf067e019667bf22006dac2d86c5ef418b5739540a05c8007f31a2009421305bc1bc81aa40da97380419ea2ae48fd401b1066dd2a0196109f89d4666b8068c007f062f1d7e42e419f27673332b606580b2519ca99bf47e457b90065423041d50c201ed9642905bf1198062b341a7dc75d94b04d01fa82ac7d42cc193a066c12c428036194e011f21f36f67b20e9069e81961062e90d80066b91fd89c1c02c419ea73f32b2ae1a8064e0300b965204ed09f03dc7c5ec10d81a780a4110662018942bc19e80648402595141103d4b7eb149e01a761ee5908641c86d94b058f80621331b9654290401d50901069c4fa7b6508641001fc7a429c19e07353212a417e066911d418a906dc81a3b206f87e419366b9 (cond (Nat.blt j 16) 0x44d41a6e22c0668c19a7066f01a32510bc1941b7406dc8923b5950a41fe6542905f4230a954380402550c812f91a11b32221bd521765064e5bc5ce508281065e1509842c10089419b535e06db403fad9411254c9fd09caa519c1b6a06ee4ec51941b3a4631a233a068c01b3c32a068c86c11841b271e4065fc1a2a6b9079597b41ae72a23fd2f5325235241beb1291dad402d90941fe642190528d8fc3b05f3f2a58641ca9e64b041971665429610a04006da46b82ec52890764108047dd3d8197273a6f0003f4b065dc19ac1a843d06cd0c881c41abf541b6227a3f52fd22d2ed38ffd7949dca850fc1b6706cc90ec5e8cc90e41a224abc75db4b042e3f2a59241187d03913cdcdc19216ed0e6065bc394006c810e81b2f0fa209d10e05dccbc197277617a17b066a469448819ff06dfc98d2a12991f0192a67800c7522041fc0325498106a98406d90036d9141062d468c3850e4196beda964905ba13b8067106ac419fa6735270c7d13d4ff47b02bb5fad96810ae00183243306ca8be03ec7c819f84e9066899d58fd2b42e84fcf201d03bc6108ec8f12850ef65bad2c116106cf036d94e01064cc19c1d81e41b5aac017b2019018ec06ac8019484c1003d8197d7f6b954219048d8fbc006bc819f14e26381380f44a606590197b06af01aba7f4dc9542905d23400cb95604fb31f6d9681 0x40372dd41069ec032dd0814e3281a2300dc975041aea00c9722041ab406ea818af00dca3304f901aad20884be80321cc814b34af3e54b732306ec00372d8c14e0069064b8183a060a1176466a66223e4a400ca530041b3f5e54fd0668c1ab63dd95cc5885600dca510545c1b6806d91bc198962307be001ba106b4bb06e90efc1c2f00cb9820419fa06a9c1baf00cb984052d48911ed1d71f6e16810b04242fc00b8651041bbc066b41927060cc18212e1fed65290402e584c100b9623041b2a06fc7fb6a1a416bf6bbfed621907fb69da410da8738047c41b325644ae4b21e9a52b61b041a7afeda96905aa9a908b836a5d2010bb4ed6bd7210da743804031d0c0106aa8a00c7302041ae0574562edaf65b05cc4025c84c10c1b3406cc1af18b821d0c2011fb7a9001afa007421307d950864100874240479c049c99df9ce544281729a51b60b07136a4a81c7da92a056901b2406bc01a67742a51b0550ad86c173c4340c8720804ddc01d080814ecf65420904fecff61f6d5281edfba8a043b61ce0100306cf00372ccc1003060fc0081b360018700678019ab1392e6069c8336d0f8743805ff10a0eb8df81af27e62ad1bb004bc4dc19a5066a419be06c46f46b06d91d2a946d1ac3640c1aff06bec1837dc87429059e09dcbf90c0ac91c06906c089c1e0046d06d884b5b2a746b1aa362469))))) (cond (Nat.blt j 26) (cond (Nat.blt j 21) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x106a84bd4ebd9d418bd06ae05260192aea136cac126d37f066945c90e188281061948241a6b001c240ee53e0a5069f9da8bc8eb0ed86a019fc7a0381aa6068c0972e0eda87806a36d96814a64302697b6068c05e16a801d509811ff06ef4019080c100852130658ac42c1a82db1b041a6300398ae2a4b6c6c175ca94a041881a6096542190418211f7009420304006fdc193006fe0192e0e1072954c41e01a7106fe90d41dc1c3106d8c1b2406ba01aba0ed7538058d01b1dc9d99cf08808f018b8062b00372d4c10720ff0db654804032d9401525067841ab206a880321d08100c870204cd41938060941b730ed74380492819e02019fa067f052aa76da94a05d76a5281631b6a528162f1199da9419bf06e8c19e5515741974139002d9cc9da0825bdbee508641069f14e4d0076426041ba0002cd89c02e484c1066e002e4854172d072fc1bb106ebc18e906394390bfeda91907fb6a4a41edafb9b0403b6a541864a91b05bb3fb648641069c8306dd4ac86d92b04fa401f8fb96219058e1180006e9c18bf06e8c1ba572327774da92a0419ae28819d3218a811019b30da96480432a5960124196012500c9c18201240321b6cac10c1b6a066b805673be062c7236a5a81001f6ea190a41101d83001ec7a81d43b619601864db2b0618b6c6c13b7067d190e442c100b910304006eac1bac075 0x41bf04ac068f8ec81942e6a1b6cac10eda858041a9de97c97c01a3e0b50076424051d02e40071a819a10668c4d0197a7b07e65a40eb06b90ce0025885411ed3f10613fb068dcd06dd81b3a39a9dadc1e0eb428c18ff4a77c1af46ef5040c1b2a4eb067c194e442c16e236f0bd065a96e01aae070c81f82ed20b9001c67065f81c68066804c429d4c2017ac1ea6a407f068d8c068d0ea92901af17e2227064f019ad0e80a9402dd5069c865ee5b61bc0a86428054d908281c86db4b0650ac42c16bc06aa02d4012b368061067801bfd0a752080432e152014a14ac42c1481aa40049c1ceb16f4e30679c38c0070f01c3d1265760bd06ad9e88ca8f90fb8780196c7b80be06da41b2d67a6aa06b075063c819a3068b1200dcb23072536cac16e03c032ea001477a86c94b053a81e81ae37ecedfb98a069f2d9681141a621ac5bea7c964a04cf153f90a742080419b306fc1509882c11961c1a79003f01bfc06fe01934a74cb2b04ce029d0c201066bc187a543620b043b6152014614b6c6c1069cc00658c1c2c0f606ce55982b41aa67722fa3b467a0638b236d96816b1541aad7a71af669064067eea536cac11eb06480190193a06bed90cb65380419f73bb068840372a10166c141bf206fc01bee06fb0192a09cc8b9d59019fa2ae066bd2a85d01b81e000709c3c59ac6ad99418019f75610a8) (cond (Nat.blt j 20) 0x5dc81c2e00dcb6504037194c15621335e232a62e116d2a31952814e40a8430805fd018ec06df4b001aff00ca83205ef8be818663746e8336743951b04186913b0638c01705e006dc41bad5bc60b0c1cec073941a30064f0432c12c12d060a9fb84ad5e3235952814bb4657ef0639c1b78061fc66ef7b506e981baa4e35bd3f90161b64fc06ec4480016d066f05b08556f41b6e5b9073a41ce2068b41939284a44a95d5fac3b21ce010fe4b846006ebd0c5fb11895f81a2306dd418e4eb9f65b05584187b972b61b07b3ee62816e97af0feca38041ba3caeb98a056d4fc40071f05996d83f8e2f70a60fd06bd81ba32fa00b8745048071575073841cba068941931063fffb595241120070a9ce0932356c123070d81c6006090035909412ec842b61b0443ec4b606de5be1b89cb3257592c1061c4182512c136533c8db54a040071d44fd6bc3dcbc0bcc1b7c5ad56906de867ab13a5ef0608c4d04b04e14c40071d04f96b83d8bbcbc81d3c0cb8538041f41b7a073d83bc1ba02f856f1a5072c819fd064a418f70f8731874b62b041c2e070e214ad86c12e46f506dc92bcf956a55941b7600eda8405e984d57a9ff84bc49c4cd4b00071c019a6066a04e41e41af1073f56a5fac197f181c250708c1bff6a9064943b05e46841f01941a3d062d41b60283214c20107d641870066d41af90a7 0x14380cdf45f658ad86c1063b8746a52c632061812f0f880068b86fc1bb600b9616041a7b063c81a31061d250ae46c1062b50d99e58ed0ec1ba40feba8f96b07b7ee9e81001a29073c46e98a8416d581ad0c87e8193600b621505cec1bf052d6eb071b43f17c453740096525041c32060d05d06cd1898998a86c81974676431301a6f43f5ac001ced068981b731b74c1a0031d4d0107190371d4e01370075c01d7262506ed85b58841d3100dba64041d2906be819a0065b8dc05c002e984c116e170372062fc18e1060ac18316710c7510804d8d2c81ca41ea00c752405dc5dbc1c6742a4b000c75420403214981071c41bfe06f9950e986c1543961b0403215181071b14801bb906eed288bc10da546d82c13345f9070820aa5468133206398eb0ecdd0e542c14f52ee874b61b045dc01d08401feda959041a00072ec6841cbc1a55f513c06cd41be213d5f106ef81ba006da8d38c5e95715ed7bf1383c1cfa069941971064fc5805881c6b77977f7e1416ac5901c77fed642905c88037188c132c73b0630619c915de44625874c62b0650ad86c1071f40070d84396f8017f071ddd9c5b05d3276d5281570013b002a1d1017fc241ba5063d13005dc1cb1072c85ec1b605bf5e312e068ed7ac4cc032e1c8106599db81c6c32306ecc4c41b2a00cb83005ecc1cee13457f6f706dd0032e1081)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x61976cac1001a6c076f0e1fd07689aec19e1076e81bee4752722a60a96538051d868c1aa1060d194ec42c1065dd5bc2a190e01068981b76070c43b868dea000885a300306ea00081d2d3a70035ba0045a7003074ac69c00c7cc19750031f2066900081dbb001a3d0749c1a3f1f066006c0a1076b5c4683c1ab062823013306bd0196c06c8802d8844106bd43acd1d58c1c2606ef01bb07617ad7a17a900ca751041b28061f16a8b9459c19fa0ee1e900ed874043b61d20117312d069a43c4015084410a7541805aa19a09d818b40bd0be0bf77806d985cc0068d81a381e9181941e9184806aa48a419651c1af706bb518d1cc306f8036a596012e716106ad04ec3f03f54b0d9418b2069f51841a206a6073a09d00068d079c1a36111c4187906307807688cad0f8606a9c89c1aeb46106eb84a8e8c1aa4068e81d6e5a1460303ec19ff0739c1b270c4cc4ebb7ee5e8112f127001a341e56634631262c01e4068cc1801d50f0306a908901960081af212763606a84187a43d067f1a801ce406c900068c878c206a8c4997edf0743cdf81d7e63306f918bcc060fc183b061846f9e841c7906fe94dd1b58c58d46f52fc197f06a94f95a84186343c52f5c1a7a46a5b7001cf9068bc1a31781ccd071c10e81d7d62e632305d48884941ae6064f8a76476806fe41c31536c4db62a04c950ec1cb7 0x1063901bfc060899901c7b466560001ab007406ac898c2bc1cb44bc069ec1a277210758d64058c306d9c187b06ad07a81a6f077b9ae7b5fedac123d1a3063d01ba26fe1ab1b51765fc5a62ee064b0006a2610724ba068941c7e069e41d616ff1418fb0660c965380402a59141c96db4b041b7e06ca818ec336074c0006e06ab08f41b12d9bec1a75074f42a41ca85f92e9072b802d9514100b9647059067fc813b501bab077e01c2c078841a2347f1ae181e6007395ff41d270054200041c715ae101ba606c9a50ad02c1338063ac18a14e30eda838057a006ad448c818fd008d9286596d0ac10749c1a61063f4f1295370019419f8071c41a6c074d1bc83071fc95f0067f1af88063b8683ed948641063841d25001a7f063708c81aa1069a81d3206cd81aa30cb86580403ee1941101c27063985f1af1abbb7ee1e81170001a7d069edf4a7067c81c7f4a607a076cc50c1b32069fc19aa4a800fb965041b3f5a15e907191efc0071dd15e8fb9654904006f9c1a7922a4a3069881d2a067b81c7b201de543a12a14db92915b12841aa1062f81981c75942b41b071fb61a8106bd21976d2c1001a75225226067a8498a00feb93041a3d07494031d4c81071b51f03b1d4e0106f077a55dc2f41c3a00eca7605f81f91fc818b067e942b21b041b2708197d52406ccd6f5ecc0071b4cce9fb61a81) (cond (Nat.blt j 24) 0x57d90844a01ced67852707ab08009864104556500a873204d43fb659641a7d964a04006c84197d62b4f20ca864804006c90398390ad41b3207306dc01ce8429690d41a3506fbc1873073b17bcfe81d6d0b30739981216714b406da01b3a24476996db54a04ab46d112affed952904193900ac82f81a32fb543190550ec42c1070b0f952db1b072bb66281064d14e003f5a6d954a043b69ce012418fdca6db5b04006be02e82e4aa4032dd4412e000cb526041d6306eb41eaa075cc1943cc1b62072e198d2981b3a0a55b04b23fd00ca96405299285e801b2b00da953041b69c7ed96a0432990e01ed9fb5b069b6d528106cb000b106bbca802bc1e6662c40032594c107d741b3a072c03ad8ec1cc7cb1fb69a8147d06cc58c802e995c13f100c7544041e31078dc1e21a96c95b06a5b6d6c106a88036a184107790fb01be1068e41d230659fb63edac1063fa94ad42c172d5e3272521874a52b0432590a0187db64a0431d08201642b50b0402700a206b809c41f41e81bcf06cb01ca2ec7fb6b0403fad8c11c1e2c06c90032151014e6078a41ccf0d9653805cbfb67edac15b80ed984804fe51b91b41ba5ca9eb6b041828123001ab807a06ad81c89a41e02d4706c901c7a5fd6250789002d94cc106ae4197206af6e994c64106d941b6d7295275360da65480725b6cac15b1edafb6b0418bc (cond (Nat.blt j 25) 0x1074a418b8074b58c00329d5811c03ed954106dfc1eaf06789981ea19a0507616007495ac13cc1ba70a17ea2ed06dcd5f81bb84d5ec19ee7aa00ca955053f8006d8448cbc83104f82c01bad0748dab91981dc383ee594a4107bec1de3069c41d7d06bcd1c521f106db81bf71267bf001b3f1210f9082a01ead0ae06e9428c1bab56807aac2c5ec98f019be0be077893cc1af2073bc012006cf8bbc3e029c4ec2b41baa07481a8c1eac06e9028959cf074b81cf20729c2b036994e01082bc19a84f1538003d81b3c0fe07abcbb42ac4e41ba8073f9aa53b01ba03436a552015304bcdc7fb6b042fc1ea643e06bcc1bb30097523041970066e01d7613a636071b01dac067f052e57f863c1ea00fdc3206a5bed6c177cb54fc3b04006cd43dcb981ea10a406e841cf7132194a81aee066d18c81eac068071f828d9e81a81b7787da54a061f699281edafb5b041b6606db832590e01778003c81b300f02e112d07f06df01cf267d0b5079f19b41c4362d066bd4b01eeb076cc1d6d06b8e596c86c11e006f983d5eb800f006cb83b8afc1819ac1bc2f41f41b7a073c04ad9ec2cc8c81881c12f81b72433064079d01b3c43f068fc1bf9375061f41cf61785c032a54c15650c1c26069fa54ad42c17710658d8c559c006cac3b43ac3a0af07c01b3907a06ddc1cef43006143c068f01bf6061e81cf3 0x13356a946f06bfd1a10e81ba60be018334766063a83234fb9542904481a3e307894016158cc858c1e756e0062c81b3406bf01960078910dc1b3e0bbc65db4b043fc18f3004f13505844e4cc1bb0f06eb41de8210fd6dccdd6e81dc1beb06ac1fc81c6ac96db5b041f32077ec20759818b92a822f7e306cf41fc18fb0ae478004fc4f4cb81be9075841bab077999a1a891cc3b29ce0106aedf84a801f028d1d4013613813d32c2d2f41bf006c901aec064b002d950c17bf077ddfb54981cc03725841062d01d6167e5b45b5301d65065c8013513832907af01e6c6b72072ea5b3079c8036a14c1ca8db5b0428fb63ed6c1074f41d018a6066a819e80788818f2fb54219071f6d5281004bc4c861cc8c4d01e666b100ed98404032a1cc16b12301e866917c0758959419e50d895f8c2dbed950a4100bfd9c41ae706acd8075c0be41baa5aa00207b88006db04b84b0bf41ee307ae05a42ec1bb8074c01d2e6b94fc06ec0f281ba838c07c881df1067ac18bf077a59a41d347b16376712421fd109d819a35a75a45a82cbdd8981ab1004b44ac1b6b2fc183e82e81bb7074bc1ee22c18be074cd8d803b29d0107ad819e9667077bcc167074b1add3e81bae0f42f60668419e1fb952190402e548c1070bc1af15a086da95a05d26b001b661281271262f707007af4600c6522041c01db206ff02d01bb1)))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x1071dc1bbb0754108041ea006098bb0006fb86c0dfc1fab078ac1e294f3070e81f75076c99ddda46881cbb075801aff6f34f4070983a83b619201ba8651906196a4ac137607290037b073bc1ca10cba81fa706b941e272e10bc767001f81f468cde9b06881eb0a7360a2241deb060f01c2d4ed56a0c1cee0728002d480c10ba07e941e25001f0de01ec19fe7aa0a006dc1cd01be206fd4b4aa576cac1079a41e635fe07e5e22772ea078841a3d2ab952b10b0721b6d6c1073c439d2f83b1d0e0116d2fd86d954a0419210bd076a8037207606efc1d41a24067e1e90b46906df9cb803721d8100dc765041bba0603c3b61c20106ae4af81c75c75db2b041862079801d46b965319056e03b194e01068c8ee859803b219011642230fec73804006c36906d067bddec02e549412b7071bb1db6cac1078cc183b2b70678d9ac182d962db1b04036588c1061941ce13242f0c7ed65a041aa60ec730804006516e3620666fe066f81bac061262fed9629044dd994016c06406336017106ef41f3e07cec361cc20133a00d8734053d9d07a8403720cc100c87300403218c0100c8530041d7d075fc1da376c6f63cbb95430907fb655241076a403725441101d6e0d7842075d08dc512412d12b3e7067c41e2912500595a64cd859db987f41b3806b901b20078a0aa50ec1d7557a0bf6049019f0005919166 0x41e30072d418674b032b00ef8cc7b6a44241852a91b054e41c71078b41cb2061912b4ca000663667eb06c8419770078cee96ab236a5681064c4197506bdc1d352e32e2071b81e2a072bd976a52814a9073e003b7075bcbac19f72f306bd41d33001c2507bb4ed82e9d077e41dc1e38064a81a3c4f670ac81922075eddb81966069a0bf01b200094217041f252f606ffc1c32079b41e3f1055c1e2620ad4306fbc1cf1541ea7fb9410905190183a001eea07088ecc1c200b61bc07406ff41c30079ac1a65681df607c8cbd01e350649c1a394f364abc18ff075e1dac1e3d0658c02194841c85db2b04bdc1afb4c42b1078881dbc079ac52f8076e1acc0321948147617f07697ee54c64107e950c57b1fc41d70723629279389d81cf1073bcbe8bf0be55fc1e7b065f41927335072dc006ff4eb9a8c1dff064f81db9064881e6800b92170463346af149f89da9f219681075b5c818989d83093eccd41d7f074a019f006ba8bac8001fa1079dcca89ddba8ccc03aa06f885e41eaa073a818662f32be2fd006e8ea46bc1b2507494cc803a8063f11fc1bb406ffc1be21a2073901e30077d41ea800ed864041e797710739c3b594e014360759c18622ef06099be8bc819202f92ba6b26b006ba81afa3312e007488007ded09c1d908201643920b04cadb88007ae46ac9f818ee0759c9b0bc09a400a5) (cond (Nat.blt j 29) 0x44d41ef707bd41d4e727008653204e9cbe03b214e0137606bb723b65a81c8eda6a04dde9976cac100dc923061e994e81332a85db2b05c9ddc41dbea75c92b043070d18e4029d510106decc8800065424041ef94a44a5001f2f0719cfe01c622f807ba8bd01aaa065b13bc1c241fb1fa07b0ea7538041c7ea75cb2b041db776a065c0306b88472272006daa14ec42c132f075c40070b01c2e07fa81e6556906dd003f307bcd28c1d33062bccf0c9cd98007ca488c1c3f3f20a6078fd7c4193e076dc1aa4065993a41bfe00dcb43041a7753106fa41c3b07fe41d69b965209041d66456301ff306ad81d6c2f007af01f019a03793c7c81a83b618e010ea7438041a5536132a601a30328065a1d881db7076bc1938a7c954a043fa9ce01071ffabee6281078f003aa1901a65cb4b043a994e01001efe1f83e706e079a42a01e2a064ec1a6d52706d2e3064cccb41b31076b01ea16c1c3177f065dd2074fc1fea07accd0758cdc0506ab5afcdb9ba594a442c107284b986d7ee5482416220609c1da673963f534862a91b04ef81d6200f8c1d3b07f981eaf77b065ccdb0021884c1069a03074e01fea070b01c39078bdeb01da3736064f0bf0c08197e7f2283a4cd401ea07fa41cfd0669c1c380699c025480c1074d81a7206c9835b0064e01ce809a1db00efc1a71070a4afcee55854f01c74 0x12ffa95d64b05dfc19f473a079d4026826c141afb101e7e079d9ce5fac1e74066f4026d26726b00b6423041a732601fc0c03260c81079ec1e77079cdcd81a687e8079c419ba009a89890e41af306be54c47f01d25010e0036d4901074f402d084c100b5213041a6507c9c04340818ae06b98192a234074e80072881ff226407da88f10cc1cb007bac3d01c7d06b941aaf0ba07e8c1e76078e8dd0de819a752a070fcc4a84bc063e418f5072901b3d073b87e089c1d3933332f1ef0e5065fc1b7d077e0607ccc1affc85db4b0419ee09e9830a90605660a0d4dc41efe07c07580e949ac023a07fc09890c41f680728018f706cec1d3732d065f41df64a6071ed2e81ca22253313b806ab47b41e68077c8732266e0a9063bc19bf4bd32506bec043007cc01ae20669149c1c3c6aa066a9dd01afa4bc063b85bd3812c990ec42c107c841dab367369001fed07d948fc8dd0b818f406ce01d3432a065e81df306aa87a928c02e1940112300b8547041ce706bf81c76071914f59a52b81f26a7c965a041dec77f6a506694e94de6a5b6cac1061f0cf8cedae41ba0843b10b04d8c1da5001c7707cfc1c752394282310e906ae82bc1e6b065f13fc1c3406ab95a01f7836907aa81c72072942b8c901ee2c95db2b04197307b077b0db41b7106107ea82ec02e195c107ab81e73541eb0070b99c65976cac1)) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x5cb99f1fbe592d46c1075a802b44a50730c707e846232060ec1d75231642b51b041801d681e122b261078f002b24a3101c4186100db624041da800b6213047881f6d07cb428a60a2adbb002b14a006e065884072e16c428ae07df04861d36cac1654b21b041da400aac1cec2ae47d2ac1a1064fc5cc1c3d074e01ac18b922a060cd5c41f7d06a066065a4196b07da41f6f062072a418f36ba2018e700c96540432594a0123c07142d33077b00dc8700432550e012676e300dca74059d9b908b49f88d41df4078c04cc72c1ffd00ca9630475b1570721065d4182720912e001fad2a42a70738ca889fd1d8a945e81938074c419088d5a85b01c3607dd9f065901f686c1ca2063b1acc28625aa062c8037259c1165371062060ac282c231238381ce622f22adc9fb6b0418ae508c41b3806cd01e2cc95db4b06a576d2c1401dee37c19eb0507fdf6a7edac176d5ab56a062ddbec196f423326060871fb65681ecfda8a04498027a06ae018e01626f81e1001ea4078b81df90688c1a27066dc18ab1bfc8ed95a043aa1ce01a7ed95a04bfc1fc186ceafdc8a040279276468274271277587d54f0192a13e070a01f6844193607ce8d071d08ac18be57c06291ff89b402594c81006543704aba6421907ed908641642b10b0436990e011f7076f87fc3b660e010ed95380590b6c6c1077dc1b231b1 0x1066c01fb0066e8f8018a206517807cc4286d075841f7c2610a40ed9638043b658a01a7ed96a048076ec1bbf57b4ba0628402d040c1230078f11a48c8ff0307bdc1ea1079b01a76069b81a2a0629b727ed6c10be0f40753740770638402ed074ec1f760ac4b722e061f9c066d03061b9d941826da9fb5b0418ab068d4dc85d01bc00aa6819b27662231af001d282e74bb2ea0a96f16419a707e9c1879705bc1f28074e01f73223066d41ec24b422c22b078dc7e45d81e73069949881ef26e606c95fd418231af76222a012e82a18066981fa6066c01878075f81cb2071e9ad41ae2065c01a6406c881ef107bd4182e76576400b892e4b945c96d54b048801b7807800b98b812dcb8c2955641fb36099002d904c107688300dc9630469c9e07f41d79075481b75012d028818e849607ec13e1ba818725419a207e99bfc0195094107c90197f07dfc19a90a0f01d3007dac20c1eea078fc1a3d061e5ab81a41d77192b01e2f22316e208c84281d382ba00b842808fc1da2387c41d31012c41fc18e53d307eb53d5b9c1ce90a29c19a7061bc283a061c4a87d964a041d352d4f0025904c1075cc02d440c112b4a7078abed508241864db1b06a536c6c122a2b27ea0aaa8ed96a04cfc1821f2a52810c0073d4add2a0ad01d81866244f01ef57e218197e1f006689acc27321ef1fb17c0129c1d41865) (cond (Nat.blt j 33) 0x41fff76e301c559db07dd1ce41faf19bf3725946410779864fb101f3907ab81aac063a02e02a1cc2016b9272079f46f21976c6c107763300cc08893fc3b485c1fab00b6513041de24f7064c81f02801ffa56273407f6f7fed95190419e907fa4025945410096211041de3062ec1d330a3c419e907fb4015085c10054103054b018b776406707da81c81a89d81d7e66e26a701e75435001d653294f80e6062d81e41d819e607fa9d8c19ee1ac0649828a107de07b81ce02ee072e018b846b067a872002994c0100a9537041bf6067c819ee0778818f42f029fe03a194e010f53aa063dc193b07cbb72bee6c106ae3a3f71a811e3001d3f2fb4f20737340e0062c01c019e007f91cf419be07ef819e81a60a1ec1f29079f81ab4069f018b85f10a8076f8bb07898941878001d3e3204f10bf07207dc41cb9062c418af2e74645b506f066fc1fe373c066f41fbd0679c694287a21dec18a12ba06d841b3906d9d7c01dbd2eb0a0a65db4b072976d2c17f1061dc3bc3b294e010fe873804e8803fb2101064cbb2bee6c100be4183e624072d17f404e90b70629c1a819c19b707eedcd01ac1fe5063dc18fd075981fa107485752dba542190428be07ce5bf889019ea48019085410064315053e58ece0c9641804b0899078419794be07c88c001d3107fec79cbc01d304e42ed0b26fa062066c81fb6 (cond (Nat.blt j 34) 0x106fe42a594a0107dfc183a001dac6cd0a0bc1cbd068ac182210036507be5a34dad4f0db418a6074d179402ea59c12c1a2b6333297a50789ca0629c18aa0d8743804193c066b0197407dcc18362f700c9830041aaf065fc1ef1079bc3a01bfd19bf51982831099a81faa00da54e018a2074c2a76d5281077caa75952812a7652db1b041eb100d954d01ca6439520a051bce07abc007684d8c35323617f7077b5fc8bb4182e07980bbc1bb207ba9cd018be00286838f23523436208d814c50b56cd3ec1dec06ffc1a7f061ec1f38074a418ed063947907acd0a08c1ffd7f12ff77b078fc182d2ec06ec5cccbb8193107ba4033933d075fc28ef394c0d841ef107af07063c8187f7f506ff81deb07d8c18fa31695fc036195201081e35126101ba73640a084ae0bf40075f01d7d33b30cfc1eba063c0187d06ff01eef7f3077a41f61063e0a007643004ec81f6406abc2b41c3707fe41cab0748cee81f2e7f900cd4cd0ce4a075ecce0cf54b01eb8063b8187b7f10779c1bfa07bb41f3f063d887ec0d9654804ec01f6206a9c0372a581067e04841ffc06ea8be0afcb803b65d20106e9ced81ca1437520a065cb6c6c1652b10b041ea20035257702350a4bc1ff707ec41d27266425078acce819f30020a3e00075c0cd0cb148c1da00f10a2b01937063842906dc28419ef067c419f90a507fbc1ff5 0x4008539db801510d0e5442810040a55710046c1cac005681ca90053d673200510025d04c1005499e8010e7a200407d08741080400ceb01b818790050a6b0018e0a965080401429a30050cb429650a040156072004256dc0101c200030758c00829770050a0f4014f071e0010e801c7900337f072b800830ed00356c079c8008de83a8028de4dd4dc8dcd5a81a1a381ea42c296d0a0d81981c38062d818f807ef41fa300c9822041ae710193706afc1e7706bd48ec1e2d075841c65532072ec282d72d0087426041b6a009842104006436f375197155987062070d018b207f9018a000ca8770418f307df8fd01bb50e87438041fee201e7e0a59c2830734061801bac4bd73f4b7078a018ec2bb062b01aec06ec298b6c6c11ee07afc008dcdd8402647c192d063f52981f6800409688500db90))))))

theorem ok : empty (outer blk 35 700 36 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 35 700 36 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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

end OMACombCase3


namespace OMACombCase4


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,true)],[(564,false),(3567,false)],[(564,false)],[(291,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1002d403fb6c4100300fecb10400c60022400af000004f0403b72d01002b003b72c41002b403f6e501002ac0372e4c1002a4036ea5410029c036e618100294036e61010028c036e60810000000fc100ca9820400b100c98710400af00b98750400ad00b987104007500edb6504007300edb6304007400db96604007200db9640403c0326184100d00b98650402c02e6184101700b97650405402e5d841001f00321d941001e80321d841001e01d40261d94101d00edb550406c03b6d4c100700b98550402002a5d541001c402a1d4c1001bc1a40261d54100230006c066009875304006f00c765404006d00c765204006b00b765004006900a765404006700976540401003b6d1410000001fc100edb43040000008f04036e51010120098747040400261d141011008764504048021d51c101000875450404c01d951810110076544040100261cd4100000007c10098733040000000f04021d8d410000002bc100875350401001d94d810000000bc100765260400650094323040063007432304006100743210407c0190c8c101d00543230406c0150c84101100b43150403c0150c4c100d00543110403402d0854100c007321304028018c8541008005321304018014c844100424010c85410000003bc118010c84c1004004320504000000df04010c80c1004005210204000000bf0401484001 0x401620fedca80401600fedc9804013e0fedc8804013c0edca8804013a0edc9880401e80fdb9880401670fea9880401650fda9880401630eda9880401610dca988040084d8013e0620cba98804012b0fedc780401290edca780401b70fdb9780401250edc8780406032ea1e01004843fb71a01003fc3b729a01006b43f6e5a01003ec3b721a0100e0cba8680400f70fedc580400f50edca580402032ea1601003c43b71d601003bc3b71960100000017c10cba6580400e80cb96580401b60ed76580401b40ca76580401740fdb9480400e00cb98480400e00edc7480400bc0cb96480400ba0cb95480401a80c765480401a60a765480400b40cb98380400e50ca98380400b20edc7380400ae0cb97380400ac0cb96380400aa0cb95380401780d765380401760c765380401740b765380401720a765380400a00cb943804016e076543804007c0cb982804007a0cb97280401680c765280401660a7652804016407654280400a50a98328040160076532804013e0c7651804013c0a7651804013a076531804006a0edc70804013607654080401340765308040132076520804013007651080401790a821080401770c721080401750a7210804017308721080401710c6210804016f076210804016d0c5210804016b0a5210804016907521080403803fb7101002e403fb6d41002dc03fb6cc1) (cond (Nat.blt j 3) 0x100de8aee6190864100de0cc21d90864100ddbf950864100dd0b866150864100dcad950864100dc25950864100dbc4d2ea4c864100db6e60c864100daee9cc864100da4bf661cc864100d9ee58c864100d94a96618c864100d8fb54c864100d87ed4c864100cfee94c864100cf6e54c864100ceca9e614c864100ce7d94c864100cdf594c864100cd7194c864100cced94c864100cc6594c864100cbccd3f90c864100cb4ccbf50c864100caccc3b50c864100ca4cbb710c864100c9ccb3ed0c864100c94cabad0c864100c8cca36d0c864100c84c9ae90c864100bfcc93e50c864100bf4c8ba50c864100becc82e50c864100be4bfaa50c864100bdcbf2610c864100bd4beb1d0c864100bccbe25d0c864100bc4bdbd90c864100bbcbd3990c864100bb4bcad90c864100bacbc2590c864100ba4bba190c864100b9cbb3d50c864100b94bab950c864100b8cba3550c864100b84b9ad50c864100afcb92550c864100af4b89950c8641008e7fb6d8241008dffb6d4241009c49aee61d4241008cffb6d0241008c7b6d902410068772d90241001d2ea590241008afb6d0c241009948fe61d4824100abbad0c824100897fb6c4241001abeea4424100887b6d84241005c772d8424100192ea584241007efb6d44241005af72d4424101eba951090401b798651090401f3edb410904062ea504241 0x100fe372a5d64100fd89b3aea5d641010fd08fb6e1d641010f4dcf72e1d641010ef72a1d641010e50cf7261d641010dd0c7ee61d641010d50bfae61d64100fdffb6d964100fd7fb6d9241008ebeea59241008e3aea5924100efc8daea5d92410109908f261d924101091086e61d924100fa7fb6d5241008bbeea55241008b3aea5524100ed3ae5d524100ec88a2ea5d524100fef721d524100fe72a1d524100fdeea1d524100fd4fbee61d524100edfb6d95241007f2ea59524100dd6e619524100fb4f9ee61d4e4100fa0f96e61d8a4100fa4f8ee61d4a4100eaffb6d8641007c3eea58641007bbaea5864100e97fb6d4641007abeea5464100dc87a2ea5d464100eef721d464100ee4ecee61d464100defb6d9464100782ea59464100ce6e619464100dd7fb6d0641006ebeea50641006e2ea5d064100dbfb6d90641006d2ea59064100cb6e619064100e88dfe61d90641006baea55064100e84dee61d5064100c966195064100ddee61cc6410069aea58c64100692ea54c64100ddcdc661d4c64100ce7fb6c8641005faea5c864100daee61c864100ccfb6d8864100bcee618864100da0d9661d88641005d2ea54864100be6e614864100d94cfe61d4864100ba66194864100e9bfad0864100e90c8fb6d0864100e8bb650864100e83ae50864100df8592ea50864100df0cc661d08641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61e590e81015be1e550e81013e61a550e81015c5d6190e81015a661ed8ac1015b61d6d0ac1015a15961da50ac1015a558e1d650ac1015861e594a81014fe1e58ca81014f61e54ca8101585d61cca81015916a90dd94a810168d6a10cb6c6c100d9aa52d86c100d92a4ed86c1015f150ad86c1015ed4cad86c1015e55f90cad86c100cf2a52d46c100ceaa4ed46c1015cd5e10cad46c100cdaa56d06c1014a61d6d06c100ccaa4ed06c1015ad8cad06c1015a54cad06c10159dccaa46c1013fd3e61d6586c1013de1d2586c1013d61ca586c1012ae14a586c1014f1d0a586c1014ee0ca586c1014e5cca586c1014dd4ca586c1014d54e90ca586c1011ce192546c1013961ca546c1011be18a546c1014b60ca546c1014ad8ca546c1014a54b90ca546c10119e196506c1011c614e506c1012de1ca506c10118618a506c1011ae14a506c1013f60ca506c1013edcca506c1013e58ca506c1013dd4ca506c1013d4ca594681013ccca194681013c4ca190681013bcca150681013b53c90c9d86c1013ad3c10c9d46c1012a13a4c9d946810139cc9d9068101394c9d506810138d3a10c9946c1013854c9906c1012fd3910c9486c1013890cad82c1013810cad42c1012f90cac42c1012f10ca442c1011a61e5842810119e1e544281012d90c9842c1012d10c9442c1010affb6e1a41010a7fb6dda41 0x40672c7db95a0406706a987db95a0406a787da95a0406a587db65a0406a387da65a0406a187d965a04067fa87cb5b04067da87c65b04067b675987c65b0405aea7cb95a04067787ca95a04067587cb65a04067387ca65a04067187c965a04067462198c765a040622478a97b65b04066ba87b65b040669663987b65b04066787a965a040629edbf64b04046eba9f64b040625edbf54b04046aba9f54b040621db6eb4b0405ffdb6e54b04057075edc4a040631987db4b040635875db4b0405fac8db94a0405f8a8db94a0405f6c6db94a0405f486db94a0405f276db94a0405f0c5db94a0405ee85db94a0405ec65db94a0405fd987cb4b040621875cb4b04046b76cba4a04053287cb94a04053076cb94a0405f3987b94b0405f7875b94b0405ef987b64b0403fea95b64b0405a3985b64b0405ef875b64b0403f8a97b54b0405e5987b54b0403f4a96b54b0403f2a9b654a0405e2876a94b0405e3875a94b0405e15bb875964b0405bc5b9876954b0405b7879654a04057fdb6e43b0405b3987d53b0405b1987d43b0405af987c43b0403bea97b53b0403bca97b43b0405a9987b43b0403b8a96b43b0403b6a95b43b0403b4a9b653a0403b2a9b643a0403b0a9b543a0405a357d875963b04057e57b876943b04057f579875943b040523865943b040575879653a040573879743a040571) (cond (Nat.blt j 7) 0x120036a1c010fca878040369d941cafed6a069976d2c10ca65280405a757d1ef4bf00fdba4056817c13a03a21ea50e810feda88076a7ad2c1015e0f80bd15c81c0321d0e011ad4fd62f3710fdb648053c01d90c2013ad67d5e94e15b056d33d5ac00fc984043f250e01387947f54b52d403259041c65db4b0725b6d2c1c6feb4a043f194a010fc965806e594864100e859b4ffc3f218a013b22e61223765605643300a87438045fc5d53bd38c1d50c201620376060ca8db6b043f21ce010a86438046df21b6d2c14fe01aafb7ea628101ca32b6e628101a9f2b6a628101c932b6e5e8101c8b236e5e81019baa32e5e8101baf65fadac101ba725fadac1019a9cc21fb71a8101cba1fb69a8101cb21fb65a8101b8725f6dac101afea5f6dac101c9b21f6dac101c92a1f6dac101c89bfe61f6dac101c8321f65ac1014adbfa1f6e9a8101b9b2b6e5a8101b93236e5a8101b8aa36e5a8101b831f6e5a8101af9bd21f6e5a8101bca1f6a5a8101bc2a1f2dac101bb9bae61f2dac101bb2a1f25ac10188a9f2e5a8101881ba21f2e5a8101b9a1f2a5a8101b91b8661ee9ac101b8aa1ee5ac101a9fb6fd96c101b861fed9681019d2e5f996c101af61fb59681019c325f6d6c101ae721f6d6c101adf21f656c101ad6a1f656c1019a325f596c101ac721f596c1012e5abe1f6e9681019d3236e5681 (cond (Nat.blt j 8) 0x41897f1881dc91b90f90c90806f858002ea5dc13a17c3f42bc8ec8c56ad5fdaf41a329f6dac12001d4c8014ff3a55370fca73806e9950641eb65419072bfada810ca653804062862a4294653795f76570f50a72335a30c7543805ad10bb1f6196813f52275757de3e70feb9480559803fae5010fe9438043d1a00ed947054cc03aea54100feba4057dd0b5bf46b5dbde857ac321cca0126627e2a053600db43106a57ad2c106906ab65eb4b071f6a5681060c7feb6a042903f1cca010a86528071f590e81c7d953a042975bfad2814f40646b00650660670c1a01a41a81ae9976cec106c004d01b81bc1c003fd6e917f4313f5479db6fe5b04da8d91aa09e12d831ac6aa1005e53fb17d6e7110bcfcd1dcda4d8d9f49dd59c021cc8011aa6a898b643a0405e23fa6ea42a33e6fd63652e0fd9438045e4eecfd55c57f16ed7b803f6d90106b0bc0b853a0fed988041a41ac29d90e010c76438052847cf1ff6da815620fc7508059ccfb419327f6da810c9643804025908c12f23f6da810c864280432194a010c86538050b994ad06c10684e70764108056931f6596810753208043f6d0e011d5b405ae3f632a607914d1998025950413e36af4615be6fb36f00fdb84043f618a013e36b35e66e60610661fd5654edd95eb4b0765bad2c10fd965805d0fd652807597ad2c100ed865043fb61e01 0x58b81fdbe97d19e859036b106089fe9bf9bc86b05a01dd8816e83a1bd850a93265f25f05ee2e219ae47200458b5d07e6f95f36791630ca84380418d9e91a99f1abc84b05fc17a00ca876042b9bcccacd5b5186a418380e50c7532804294c897b97b17a8afa9dae52c16b40feba7806ea3a52c10002d951410722002e591c1b65e43b054fd6c4cc5e841c832594a01332c96fe4b043f21ca0112301c94bec5f7ae59524100d061f01b9466913366d6a073572b6f1062917dd7d45ec3fb55201b96e54b055d485a5081f8becbdcfd41a40061ec5a04db21f54ec14b923520021cc8813f20a974280432a0ca01a8b643a050ad101c897c9b997b07f802e594411cab6e5f952c10f212e00189eb02a5984f9464ad46d1b716513f12d3e33e900ed965052c3b59506411f997b654a042a5d0e01019b1fd98e1d1225600ca873804efc3fae62016e20fb00c87340403f2a10131ed0036e99014a75402e994c11f21f01f60feba88050bd1e49ec025d84c13663683b40c8320805b8432a5ce010e2327540a045e72a7f9ac187a654a07f9950241014c418322418723b166066a00dcb610436b00cb6548044e4824a2752f30bb014b8182f196e850cb6538071f6d96815643b44d9f3ae59064126d014a8182b007532204186a3a953f6bb13300eb96507ae594641eb65219049739652a04ea5abd0a40631)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100b954504187f679198de1ea54e811620a806d00c7324054c9842c106093b658424142f01a8018320feca88041d5cd05e02892f7fad84241852b61b0654ad86c1953b61b0432a14a01790ca9e64b05fee16a50e811a6728531a041ec02b677466e00874360418402e594c13606a63a25fa061844f9bc86f0ac01a8182c7290736d9a0df801d4c9810608d92710ee16b2bf6af57100db645041cc0365914163b47f63116a33fd96e43b04c6eaed941090654ad06c100953200443b3439d95e43b05fbb1f654a8101fc0c06e2ac2cd3832a4ca013673eb729531a05ca4c4281531640b040326410a054d90428195b632a042a58ca013a5dca964904321c82010ca97280432a54a01729530a04ce8000b9645058b8d9039c18c031d4d015614670c7320806e5904241325410a0407f227573362d6b317d71addba9bf8032e5901060c9cd9ca878032d94a010ad0ab0ae6375f15b10c86438059902fdb53a33c6286262f82b26ef0c541080403150901a86b94b06ea1042417ba0ca86580594a106c101ab43bc2b81d01b418512670a973280460f87328042f87c48845dc03f6d9c1b97e43b07597f92c15e600b6d8dc2a01b9a8c5b43a5ae8ce592832ed3370b2625223b95e64b04000b9643041fae5ba52c142f5f332b287fc1f36dbf92c15e0b95e43b042a54ca013644a60ca8728041ac8ec0092 0x106a3e852a5d4a05a81bcd8018eb77e26816833e06b22f0ec0ad362060a8cf1ed401d50c011ac2312fd17a6b15fd7170a95438057eda960905506582c14b04a816c327410a04020ce818e71e40f077c2f22ec2ea2a06b200d65330403b65541064a84ec19afd5e543a0403fad541d65e43b0403f951416b401d3bb32f0e9062b5dd45b481c03fad94115780ba89813d803b594c197b653a044d839c4d53ebf995064100192a0ba07b7818220e4062a05a32ffb5a810eb65380436d94e0154ecc025d90c132a062d5da08c9e132328547e4cb1fd0c985fd91344f24f45e81c36a54e01eda9619044dd1f13a84e07e8c9d8428187a954a041a6552d86c10019214ea37a1f72a54641ca9d65b04025d44c14a3ed6510904c9d4428112f004bc32a5d201473739542a05ae1cb07b8ea1bb9509842c1009543005ce5082810ca9438058a002f706289cd47fcb0ff2f500dba800479428818cbe0bc9ce16d81dc02a59141eda964904495893236a5e813f31680c873080418621384a61344e072e009653205499042810ca953805ce5482815ee001e5a2ed7ab6a50a306195cbdd8996333793bb6bf102b01cd8128c87d43b076dbf52c166d00ba9ea1a8960765cdd9af0ef8ee17f18c018771747281f2061d5cfcdc8ef001d50d010075426044d5aa9aa018382a6c7db85a044885fccf7657992c1) (cond (Nat.blt j 12) 0x4ac8aa46a9b63100b80ae98c82a194601001833063d01a6d7ba0688819200741a4060ac18e63261a576a16cfeb6549047d15edfcd8ac18e71fa0ca7328041a6900652150401950541005410204bd48ec5d46063cdaa54f5c123ba86549069f650e81783fb69e01daeb98a04006a6222f02361704aeed96549049c85e45e9cfc02e595c11607ff0e83b1f594a81c7d943a0658ad06c100ed945043e3fad04241729533264268c7d862a048889a09b5bd89a49bc18b226aa65d43b049ac00607e07f7067e5dd1dc9dc1db9db15c9bf818681796a62f26ee067b818ec6019f51f70c87428050c51bc19b43ff22b7392a91684818bf56d473128421d96e54b05cd31f6a5a8118906384031d0901c7d962a071f6d5281962b51b05eb40268a87d54b076a7952c12670158c18b57b97ec7f413b4f5728651a07b6544241c86d95b06a3655281122c7da86a06a1ad52c101d8818362e0067b598819baed9651906e594424156e0763208043d9ad71f658e8101f81cf418312bb067a18f419b553b25ea5ac54c401d8c8815fc6b2088f14b855f601cddce5cecf9cfd49c57f4025944c11700ca963804194188072247006a263ca9db6b042a59520101e84d8ccfc9ac3bc2c01dc19aa16b365286e01c868437357333ef0609c8d5ad549c1992b772a5864100193d3c1d419a8206d85fdae43fb59601 0x110196d4ed07a3672ad065d41863633068061e01a2e2e2069a7d953a047cddd1a064c0f4ee17427e3241e60775ae065900064a42fc28019211ef061d8dc47c1ed53a5d9c01d8c981065a9f893c93d13a9a6763642aa1b606c065c81860630065060fb69fadac13c1a2a0650631f02ed5c2c8b94b90c1a92420781715a727b3211e30745ab06584013c0c7310804193f0053103040194c5014e70d86528049db61bad2c12fb728641a046f001ad0b5063061b0d9c8d818396e3738641a041a8bec294aaa196a52c1001d504201c75db4b046ec5e85f45ec00658c182f0af070063c599c18f92360feca78046f9ec9389cd81a3133427a1a670186577a4aa4a82f81d2f8025948810d9652804a4f076a174ed9641907b6590241ca9eb6b043e05b44fc9905b85892a419c5c05a407740a8069063a86e06e5df92c8466032e2741a0060fc182e595064122596d06c1063d81905cc1f05c5cc01f40069c829419818e71b57a963d17d06094183c581925063dd6b41a7e069f1733723c7eb54010c41c1746d52e92e01a3277a064c0f44ad0ca0ad4d281884e418080680a96528061ea58e81eda954906596d0ec10096327043f818ef0095323040065c5694325cca01476063f01a73308cd8d9ef92b15e13804d40064bdff57b43fb26201060c725bad2c12ab1ac758cc01707fa060bdef3fad0c241)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x117f637733170001ab01237b4144a32a7ad2c10a70a36356bf4f1373273001aae1448418bf12806ac4aa1f9819623ba7b2062b18c1bf0ea83a4196a274220062a1630c9840c49829828828d8d0399af87d4193437227a2725fc4f0dca941904062e1222796fc2aa001a3d6b372d631004907f019be0629018a82bb087320804021cc9013f43a437206bd819aa6f66ba2e7066898c0196efe54209041875471972b51b065ed90e815230097320047dc6e19980068ec4d95a419671f57670fd066c4187f66f0a4061f418a1625627feb651905bc002d9454100b641104dc003ad918100eb64404de89fc2d8325d0e017f900b6423049881a42a590e013c1b5bac9a01923839652a05bc89983f00066c83cc2b0187566500cb9860432e1ce011e973b52f0668c1a7a068d81871061d76d94864100b65230402d9494132d2e637036c00b75270402d908410aa2a313d23800b7421049ac325d0a017a877e0a965380439c18f713d72b11bae0e590a81739642a048e48e83bdb9405f013966613b2390039429819271f5061f0ddc7d9eed3c59f4dacac5fa46f5db53e45d4197710c90af53d5e8c6b4b80afcb9db00feb4504289e984dc68c5dc01d480815291a70038828c19241f27e64f64f876a061e4dd19e81862101dcbccd9827ae6d2f9498cb07a000e11f11f27b7061859e4192b2680700754eb 0x5bf01af566667066e1f555bf880ed8628061976d2c186db53a05db57ec006cfdd432064bd080196a7fa4d488186857e222068915f1de019e236d5a0268368422652941b0402e504c176a18e810d818ee76c208bfb7eea28120e0ed8658061b6d0e81863db1b05a9018b6001b38061855d4192a0eda878045063a0010c40c12280763108047ba8631904044183c0da9438061aa50e81edafb9b043218ca01fb94109048800067fcb7e806bccd06ad4183a06a8c1aa1069b819a8065e8196847c064cc187406f2ef6f652a061988a0cb88c41a68064e1ee0182026b56c060e01836060c94993d12f138018ff00c6424041939067a7b7ee1e8177eb86f94b0432e196017a4067b2971d8a81064a0e94ea49901937ba8f94b0499bb7ee9e81003067b800819ef001921062d84d867be06ba4306aac1830083dc1c81978069dc1a64065f819707b42662e57f4060e9d81bb0984c9089ce815888fc182e060b13f12e018f522822922a22b067908b08b4015ef41ae800874340418b84261abc87d54b041a657f900ed5450401312290679418b36a30b8062c418b5063a01aba398e4ac567257ef3a73b73b3065bc196b2fd0f227d2b83e33a5065cc2903a9ebdf94a1350d9743804500ca97305af5cb4b064f58ee0e550a81b654109049fc4d4006ad4ab01af517d0cdac36594e0106332d1294f5) (cond (Nat.blt j 16) 0x4ac81fd7acd10000dcb41050c95d419a8002d4187227a069f1af133e5068e81b6b06499f90c445632b40b05762f443b61ca01653b41b053b4006a980372d8c100b6535061f2d8e81c8db65a04197f001ba8729631a058981a68002a818ad063ec02614c416aa256f862a4314a58c6810029dab81abe3b200c8654041ac3214ca014fe6a67360753108041ac3b614a0185da43a06176d8e8116176d0e815b3063c43258c601631b40b04007d06280187ca96db4b07b6bed2c10eda9780400797323f83c183606f53e062916e03c41a3a5ba23e57a65cd01b2b7b806d841ed07b40087641041b2c06cb9af419e53295bdfed764904595d9bee5952410ed752804183e2443ba12973e229060d372a5524117f46b0ca9628049d4196516406499e88fbcdfd2001c9ec4032a1c8106594196374191d76a5281c8da96a0436a58e0137a060b44d85e4727067306484006d060e0521df1362a676a8db53a04b80006b060a01854c018765aa0e3068b01afd7aa06ccc1b4021d504106bf8197743f064f10b4e060d4183f0ca853804dd46064f44c432a18a010ca8638059b01828345c9dd89a6a176d2c1063e5b0eda868056600064439064d909c1971060e4dc019ad694a4186f5a306bd9e8c1af83a943f0ca063dddd5dcc998b185bc3b618e010609000627ff6149c186d5a10ba0688d58c02e55041 (cond (Nat.blt j 17) 0x128ffc19eb4f0363064a18f8b8819b8007654004183b7e75a72c3a9d4a0100a752404029d4d0106ad029cc82012fa2f973d63d0a36819a9fb61a811770b9a86cb4b042a194e01003d01ae90ea06ea01ba6060bdeb5ead7d56e419b10b4063fdd7af6357a30654019e2066bdeec500dcb43069d72d2c1a76cb4b04806991cd8006b943c018ad063ed8c4ad41ab700dcb53041a687fe0b515cd1ab01a6263487db53a069f2d4e814e007800a732404e06a9da6ef003ac1b6b06399fe818ee064f01a700a75328041b66a7cb65a052f1b3f6605fccc419998b25b50ec106b00a8724060a58c681069f4006ae839418a20bb5aa063c1898aa81aac39dd165a6063a81bad0e706ddc1f1df8182006e46407b06d069a88075066e4c8019b70818e87f417b0ab63e6ec3f22a3645061003901d019b6066e018ef069a589cbbd894b56b3f4a86db4b04dc85db4b042b82b5e6e92a0a85b43b0418e000fb9450419bb7ee628179d001ab30be06f802d168c18e95ff1ddb4f0663ee0698dddd0f41d17f5dd4197b7f94231029019717ed0ab2b242e6c2b03258ca01b965319041821535002ec1ab006db5e902c568018e65fc11da8c0630e75328055841a3f5fd773439070061dc9fc1aa157b062fddbc1ba20bc063504062f42170533001aae0b9062f02bd5f802e590417672418018e35f976d1eb769 0x401720700a707106cb7b67ed2c11f187d943a042f8006d901b6316f6b807c471068f55881a2a064b01c3717107d62c068b12fc1c81c2507121081ad0c23d6646a0064a01938066d0196e06b99aea597ed2c11fd069060fc1a87cc1e836194e01a8c953a041a4db41dfb63e5ac10ea8328041fea3b65a8106c901a47a41a82dc0006543104193c0a75438069f259681001b3816406ce4588199ab41921070b05981c98841a214b4067068071466068c94dcea8196f06fb81973070b8fd5aa48c8192d36592d46c1364fb964190418611e70a40741f106ae419a7c9db54a061f2d5281518068c83a9d0a010a741080419f236d52810677b40ec8438055266feb510904d85d2194681c86eb5b04006cb41b2c1386a1063d41c2013a0665f5067d52a1b701950e81a2652b37e0708801d9098106be1195106b981aae005410104197b065d6e5bd52c1077181af0282a1c82010a20073202061f6d528187db43a05df0197e00029d0901a7c962a069f2d528122a066e0012c064dc6b1cbe506d42c1dc94109041977a7c943a061b6d5281192001afc12766c670510a419f54fa0678818e406fbc4a555e4067910e82ca5976d2c1c95db4b0419e9f254e810ea7328058a7ed96a04c06af7fb6552410e387d953a04c06e2c680006bd01af30ff062f19a01be7121356f019bc46f00cb9660432d90e01))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x401e85b15f95ff070dc1cb2066ec19b7066d419b9532640b04df419bc63a6226325ea5e462c62a068f01a6afed6109058fd0e41a31fed6409041aa206a81ad802e584c176f3a0ca7d65b05ed3276d4e812a606cde9f6d4e811ccd043616ba766068a8025d04c140f0874108051006f8633420be0a060d5caa54681951b60b0401bb260941b60b04700dca91072a7592c1feda96905caa506810eda7280403ae3af729541a05a800072d06c96bc36d50e0173a324a54b61b05506d82c12e90da5428045ecc93b6bd96c10c93108061f2a5281069c1ccaa53586c1379329410a0401a8071990f5f94197d06bdd0e402d944c10629821447e8061c98c83a46015ed5b40321cc8106ba801a4fb96519048c81afa067a19e01c83943b61ce01001b7606dd468419bc4f10a40a5068f15c81a790af141a6f064f82b934a306c995d0f9c19ac6e26e43660b806da02c1d4f5fb96539048bc1ec8d91cc50e2225065fc2ace84f07824a0774182cc7a3341b3b4ef38006dd01b7306fc85fc025d91c1066c41a394ee56f4f5066e42842881af5069d82b29972d2c1069ac1bb6061d01868060d9990186e06d91847f066a194f122c0781fb4700ea652805ef488429c2a1cca0137c6ac065e803ed9141ed8fb6b04807100dc94307727ed2c11cf0ea8728043faa1e0106393abf71a8106cbd38e9f194a81 0x549c9b819818be7ba070881d018076a4062074a5dd818f6069071841af86602f5140194c541066841c03254ca01064c84d59d1ce550681067069008dc1aa8068e8196676676c7f043106a427068531b40b040070a88d41d23074f06067b1dc01cfb063c002a50d0116667506bbf2a750ec1ca9db4b07fb50c241072c40230074801bb11c02a54dc100a65330402a595810c1c3c062e936a23a300cba80041ae7001c2017c33e5f806b98006ffc8a81cfa06ead7cd9841c790a954180598918c02e550c13bb0638c1a3313a66906b8f29f6d6c12eb18192033a6a016c0a82bd00965350468c7e41a29068941873b963109056d04801aa45665b67a86720b5ca6d43b04bb5ca98c68106f0088802e54d417ae3be2b717e67a06b334069b018b0931b60b0656d90e8172a931a041a3306a679a7db43a0401fc0a21851d3a08bddec1be323006ee55073b01b7d5a95e5633073c8aac867563f06adc40ccbc1c2b063d7fb5952413b83714350198cfa419713e5007e43a1cca015a507e0d87328042e1cca014e222977506ef48a81bb33c1ce606ddf7195064163a06ac96d12d18c8aec1ceb0738dcc018b000b54130436d4ca015f806488ab49063b18bad94c4241fb653190421cc4201edafb6b04025cc4c106acea4f6c6c1a9db43a041a6b060e401eb226778772626c9db43a05f068d54c6d82c1) (cond (Nat.blt j 21) 0x439cda29f594e81001c772a26f906f8d106fc43f4fbc197b0bf061b4021cc981070f8187206fd9bd01bf24818ba4fe070b01da196b653a0402594c0106fa90ec1cba063e036e1ce01064b5dbd2d00372e0c100cb980041b394602e906b9c1cab00dcb6705ec81bf2136006543004280037194c16a6143fcab129daf0f841b3406fd02ddca59068133cfed6419069f590e810bc3e90b94653f67fb0ee0e8103999cc027506fb01862062d81bbc4fd3e81cebcfac1b30a8c973a0483b10e6f6541090438d9c00071989c81c67074c0a527069941a3f0699dba5b959bc1b7f00cb984041bb2072c0ad8706af0196a0648002dd84c10ad7fd761062a4183f060ec183d062c53b41bbb06edd3e0f8d3b25d2d86c106ae02fcea41f03872a76d6c1065f4eac1b2917c0a8320806a32d0e81001c6026b074a43520069801b78068f9b8818b01bc6a60db654805ad43a41ab30e61ac06ebc4a53f1da54b802690749c1d337e80ef07307227d07453527c070c19e81c26063b02881d39074dc1bea06e541c6f6b266007006c9819e0064e1e91aa0192400ba547041d99b41a6d2b432248e1c02550d0177ca95db4b05ccc1a6506cac3b47b3b67edac195da43a043b654a01009883654ca0143143b770a97db4b041a3f06c9403ed51411e5ed9fb5b065f690e810ed972804023b26f06fe01cf90e1065064 0x5ca994681136169b6d5281ca6db5b0432990e0100b9c1b34067986f46957d402e606c95d941b2b0eaa7db54a04193006cc8006eb8b901b2906cade065c41cc1c3313f58308be16c0bdc1ca16bb064edeec1b713418e106bf4192746465a31b06ea43d80072e0b8c1c81c6e0778c1b2a0ca9548041a3906ea5c065bc8cdac41b7f67506c9c306cac1c3113d075f41dbc063fcfc01aa13f33f17b9067b4b0c96538041afa0c00678decc18fb2ff001ba9072d0afc1ba664196c2306ae06df01b81c2e13a441c6a076fcfc559cbbc21d0c201062aee9948641fb6521904a4c1b3b0ee652b10b041ba0439520a06a76d9281439001cad2b806dfc1afd4819652296a706dd59ac1d7300764300402590c811ba0096434056f0bd10d5ea01a3c4af53d009742305d14b9c18f106284c8cf8f25b6c6c10874208041b31642b10b04006de81ca52b006bbdcbc1af528193d22167f06db5f06ffc4ac02ea59c1064987a9db54a0725b6d6c106dc89ba6510907ed9442410da6538042f002a9076ac1af6066a1906d42c1063cc18372750bf1200fd477060e40071f0a9d606fd84881ce206480b06fe1bf9be8fd0846b301be8072d81af20668092f406d9180e406fc818e0061e018725241c187007190606bc01aee7a07aa5234270a87428041c2106fb41cf562d729651a04187206d83fb5946412b70e2)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106fdcfa9db53a05480007494cc01dee611a59e5de42fc02594d0106f0a90729802d950c1067a419bb27f6fd06fadb841c7f066a41cb3072e4036d450106eb0036dc50100b53110402cc40c100b51030402dc40c1654b10b044e0325c420100973110491cce019720d49cb062e818be329510a053cc006fb4c8cb071e81f42c81c7217e0755e2654b41b07ed950641068f81e01a30329540a044c93bc1be5135001cf42ff076ac1e419ac2706ee06ef1ac81dbd1d0e0cf81c76564064f8cbd906c42c1068c45800073c8bf42b01ca8077f41a78077141c7406ac001d5080106b56106c066a49b5bac1bb96af076e90d4cec1cad629062068ac02d040c10053201059a84f0cb4da41a2d5a200be41cc19a60a8072901df9069d01c6806d89618d99ff03bd9c002a1d10106ca41933064c41879070bc19ffc76db1b041c2c06dd81b26742a10c201437520a040073a4bd01b87064c45b819f306684995b8c1bb1444f01b3377306ce428c1c6316f3e2071fc1df40719c5b59a05c81ca7061d4b9d9adb841baf5b00a70ca743804f0eda7380418b173a952a072a76c6c1952b10b041b6e001ce32ee068065ec8fdaf41bab2c4d81b37076881b2d06cc41b3307d070f45a41c61076e05d03dcc88c85aec3901cab065941ba97675aaca9d54b04fdcec4329d0a01064bc7c0cb54c86e0afd9ec7138 0x16fe423070b819aa6280690e017b001d3d3680f7073b41cb71e30e243606cc53c42a01c01cbf6c1a234e6072f419f52b9737070941cf306ad43917c0206ee41a775ccb81925063f4f9019731a737b1bd065064854dc0070c41d3c079a4d9c1ab45ef0f6073b01cb61e20e143506cc01bd39539d3c01cbe06be819f42b8736070902e5adc186630cd0fb05e189819c1aa417a0be1794e3070b0de8206f9818419b406500517a1be535001d3a3650f406d072f01a343700a5073c01e6506b802fc1af806a073a81cb41e043306cb938c1e2347e067c8ad9cd01c226f8077d5af1ab8f13b7ae07489395608db819a63ff385069d0a6b5001c2e074e4d901df20be067c4ad5ccc1c216f7078881b11f4e8c1cbb0f3072cc6fc2d8215042011a56220631a40ba175a94db1b041c27001c2b3610f0073981cb01bc0b30bb00ba657041b27067b54e8186d6f506c941c2500fb65507b6bed6c10fa97da53a04488007098cf02d81901cb33655a10eb0e3072ac6dc2b86a83943dee9904241fb64109041bff0da6438045ac0070881d2d3380b206794aa5c9c1bf56eb3f236b0e70738c1e3806acc1801caf06badd0087424041cf4077d51c1ab84b5a81e801a260772819f257c072986c82a41cbc078a418f4063b002d904c1061954c02c82fe996d06c100a964305a902ac1ba5feda64905946d02c1) (cond (Nat.blt j 25) 0x11ab1aa5a276e76c070f0dd18f5cc119446e227c663732ca6db4b04a81ca9906813f51eb001d7337e12d073b47e42981cf514fad0b43066fc1cf10f8068acbbc891dac1c3963a46266a775071068e44c4ca46a1da4dc4ec5546c0748c1bef06ab54cad02c142d1bd074c87a431e1001d7137c0a4073cc4ac1ceb1f70cfa4c9d30f606f068dc1a292ed46a0749c1e7c06bdc1e3f074f41cef074841a672be1fb7670609cdbc1bed06aad1b4193942c32a074c419b9951b40b04885da01c3663712e43f1bf1bb1e700de83d01a277352851f91020609403790f306899cd09144a01d24079e41af40a1073c01a683c5bcb2663ec1ff066d86073a07d01db4067c83f01bea06aa01a194ad02c1064bd3c4ee84b00075b0ddc3c41a247321c03b661011f50ed9838044901d20079d41af007d073b01a642c5ac72623e800a8734047e900b42e5763070c419b537d081bf306e0ba5fd3b6128003861d36c6c1064f52bc49803710eb067f81e41ce80698071671f712037cfed9649044b0186f070066c4007590dbc3a419fc2e073e070b01dc1ce6068f851b70fe0af181b225b4072f87a81daa067a03c83bc1abe064d21cad06c1072bea5b6c6c1069f01bec6bd061b0eec1d5082010bc003e8dd820c4001e640749cdf80070cc1d3e3690710738038c19f62ba73807099bf03e01cb81e40bb563241a2c (cond (Nat.blt j 26) 0x13b25f818ecd7d870758818a0201bf43b5073dc93b40018c19c1de106b072d8fb0be81ebe301cbe07b90b076b418fd062a41ca9061d41dec07be094f6071ec1d257af0c865480436e19601070957c1bd49aa18ad06c13ae7687aa00b941104eb8e8448402ea44c1074f0187a5f0652a91b041bed3ae3ad073c2e9be52c101f076e4184f9018cbc81eb6101cb607af0307694ad018f5075b41a274a9064b5430ea819ed09e9d2d51e98075a4c98cc85595189d87763200060076e1e3e30622f107aeddb2d0a810768c1eb487cb43a041cb3064a893a70679819ea06fb112b1063c9bb10064901d66192c9532332f0ed8328052460f6d0681271a8db43a05cf432a0c60101b3bc063b41d257af067a41caa3b073b3a537537d3aea86b43b061aa54e813a1060ec1a7706fe419270180728ce3b907aac18ea5b700ba943041d2d00b941605ea9de81bbe066d002e5454107291b841cf173577706ff57d1be01d2da65b94b0418704380ed6528041cb2edfba6a04ebc006ef4de018f5067841d37001aa0062a01d2806fd803b087a962a0436a58a0137a3a1009e4ce01bec074900081bbb003078cc00c93ac0022018f0004079c000c1e7100537c00406d8800c1e3a002078ec0075dce884c41d27073d41cf11fd0fc068bd1c0bcc1b6b0aa073e44a5924fbcf8ccb50c4025950c11819e2426227 0x41da007bd41a6c06fa14cc1b342a74bd3bc06a80ff0cc8fd45062e01cf76677a8001fc1f829c2901f418eb073e818b5607626965b94b0402619041065bc1d7d701ef2069a41cb506f941b31069f52e8cbc1cfaa7c843a06ea194641073c832a192017a2001e01cec07d077422075dc19ff070a418e706b481d3b070f5c918a1fd41cf07a17e3660062c48076dc321946010ca65180430719c1d77062ed28c1b03b594601073f41b4fec03fe072ac1d392c36a55201fb9510904ee0fbc0074076070072077062f81ced062a1f881d21317801de2074d01c36621062b818e01033b900ed86404f881bbb06ddc1ca9525067069c418b5075c4007207406f06e3f92418be074c81c346fb7ec0739dde18ddee97fc01d90d81075b41bff1dc8dce81ca709884fd0ec81bb9523069bc1d6f062cc1901941980073841c8fdc18bc06e881d908201075ac19f37c1cf43bd479865a91b041af6075d81c7686a954a0550a442c10019c1a41b81a01b4fc81d2b070b418b76f47e507381ecc4ac02e61141770062d01ce3061f9ee01cf775c843a056d41db75f6075941bf706db5bf17ec1be55f97203b7068fcc071c41cfa2c0077901981a81b81cb93ef2fd062b01cac07b9c1ee10db41080418ff381ce00c1da32b947e075f41d277b57b126e070a4bec1cf45f476d7af6f075cb42a04498b076d01b6a)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x107d8c1cba065a8edc206dd06bc1a28572069f8d94f8c39c398c9c2e0d6e9001e690eb4740f30e9072e41f623a63350759909919c79dee4c99180c06b6b2001e680ea473082941ac43a1064c01d305a3201b7257d0c1a400619c18350759000ed0f0079983a11c428c1a402e505c100965150402e5844106d9c1de50096545041ca81c537b064a81d2a066e0da4da15f402e5444106daf7259464106dd81c76066b18c01e3200b965505ef8ba13e4501f880372a1417e37e4001e3c0be0e6076f8dd4192407490ba4b9c0078ec395198dd0e0086524041ca0071c01d20612008632005ae0b7a987a643a048c8390183a7a5074d5e90037219413f47b14350ec65280723b69a810ec8328043fb21e01c8db43a07b3f69a81070ef6a7ed2c1001e2f43a368865cb4b05cb0fa43b2a1e01074a8fa90ad090036a1941a8d943a041e5ddc1c357782e6caed96a0400b34340065320041bf206ff18d539e1f258e813e50ed9638058c81d23424fed951905eb0ff01a65a8d953a05a8c00ad42e0ab070e4196d065bdcf94e41bf706fb61f254e814e13e0073fd08323658e813f86b33e00698c00788028829d0ac2a8280cf41b360c1c36065a81c7006a8819202ec2eb536334073f4c8dfb8ef41cf92a906fa8ff9ea92fcfdd9a6a36d5281001fc2802a10a42941f99063b01cfb062d827ec6270c1972 0x41aeca7c863a041d373b106bfc01231264a7401fc1cb2067a19b01e6e077f819f26d19c1ce206106d89ab4e3427fb3255367b206ed050609801254a6077f4f681ce16ac341f819f146606d841801ebf077bc182514fa0206f9c400485294490e07381aacec81f41cb0067999a81e6c7b17b06b046d071e91a8f8ded420749077b3470074e1fa80342d81f15201af11d1b51e004a31203e5072b819e2067991941e2846143707190b5ae6a5001df959c07aec1821077ac807a081be31c00fd1204a10793e207280a075f55072f1a9c83e03ae072b019e2666079a02cd27ad7ac6ac071d9199ec4ff51d9ebeea190641076919801bb1467468469864db1b051cc1cfe632910b0402e440c1011f01ca7066ec1a7b066fd0f91c41e2167e5a7070f50e90d93fc1e41bad463003dd1ec3e83e01df210f072d9a84021950413a777c072067950e81b3537507ab540729419b94f2078ec1e2f07a56053a06dac19bd43c561077fd0b820ee3bb46f071e41a7f06aa42fc00f50f8479066e13c41e3a3bb43a069f81d2c7be46a46546c001e6d0ef0f44780f70700728c19b963d078fce981935074d4763c3dfb0606c941abb06785fa03a03b04077bc19e34a596d52c137253d7cdcd4dc1b3206aa926eb79ef099832a54601061b48c41d68428003c43b11d43c83d019be3a2101ca0066d13b41e36) (cond (Nat.blt j 30) 0x143c068981b2643d0bc3ee7ef077b9afc1cec06889a981ea8233065a81ee10db84380402e1904100ba647041ce306db41de2076c8867e064dc1d7146306b950e01da343c067b50f41cbd464004cc2e01bf4781936076c4013813b07cb402619441436068801b204370739819fc7eb6e66a007a88193485a963a052959e01ae1018f2a5bed2c1075ac1cb706afcfe19d804b7076ad1f8193006da0007aac4b41eaa1314b63e4065cd3e82b81ce1067d5f07bdcd401cff073f41cfb7650ec308077fc187d141e636bc00c8702042079a81b2c06ca0cbd7801bb4071d8eb91bd1cc2c83891f01bb6004c04a52d1d0ac072fc6077f436ba29bc8e073cc1cf9073ec19f352c079d420ab3ad0b706aac1aaf46d4754a85bb4a647b064d4012f4b3702ac1cbe141dfc009643105ae0c073e41ded073ec1df107d9802550c41067c14a41e72073f81bb0951b50b041a6306a9c1aa30f57be3a6004984904b92bc56ed241cf4066918073e03941f63073b81cf60a7101e6406bc819f86b50ff37b3f10d28c24703a847806eb81a62004a81cb9067b54981e6f06acc1aa51e80b10a5004b01c6e071b119d5856d01da1004ac2901cb7067ac1bb7074ec1b235b7071b41c6b4665600a907680007a801e7f12212a120127141cf0066814073d03841f793b9065a13bc032e1981061dc1829075e0cf002190c41 0x16ae066881af44ec4a14a34a60068c5e41ef907be01f7517b52406f0689c1d6d06a47f0c85438053729074f019f27684310678159c1e81d3e06888ef90ec1df1062881cb41c1eea078c002190d814f6073841a3f069b419ef0c86418041f38101bfa33e06ab832d8420106b9daf894bb00ca96304b6a84a006bb91ec01734fe73c072bc1d39067f401d5090107b901d36067b2176d9281a8db64a04706dc0019040c1060a95fc1ce54b20ed85380616a59281ba85419052f81bf20c96108040078883436fb96109041e6906b9404f343547106ae81d7a065b036a596014be4e5005985a01f6216716d1704f17170ec8658041f27067cc1d39068d41dfd065e41ef0443ac1d2d48ff5bb82a9fc81b7f073edeb01a316b507adcda8c965a04186e061c01b78065981c68068813881ce2073b871a037fcad965a043294ca0100a8522043b694a01a5d943a0401601685019ec074c828c1868067e81ce8065cb2bb662810ed9658055bf65bed2c1ecfd98a04016307cd44ec4e8f077c42fdb881cef0679c1d2d07e290fc1a296ef422201b294601030ca96580482b2072892d52dc0139137076b04f81f331381614e20bd3ef3486ed19fc01def6e0073b41a236a707aa48d0196b07b8831050739d19d994a0769c1d75060fc1ae96a0460422461073851a00138136076ac4f44dc5801f3213f4e1307)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1075cc19bb6949401b453d1bc0a8069801da6201e6a37a070d851c3068f01aa6009641405bad6006e94ec1aa04686be071c81ce2061a41ba006ac81dee0d85328041f2106d852e018b70a40a2006c01f2e4aa482901a3c076882075d03cc3c401b7076841a3706a84fcc1d7177d0689d1c018b70789801b61ae5370a2066c01a3a0768036150e01069ec1e634e6078a0037214c1081d20074a01b7a4ed7419ac791dcfd001a91b31b0341fc19ad4e40789818b0072077bcc8ddc81e6100b9615052bca075b1de41a7c06a881d3e6f80618c1efa0dbcd4a1906816f000698283353176f07c060066a81e3e3f07325244fe4fd4ae0085313045076bea136c6c1a83db1b05e88ca104281006a42c01b79832910b045b9dfc01a152a6419a3078dcd9c1c23068b41d737600db643804f068a13d5ae13f01839581b7e001efd07bf01f7917f17d528073068ac1d71078d41b90d819e556c07f4a31981dcb884fc0758c1d610739c1a2776d067dc1a653e3460077d818a77660cd941c2134e0819a15d14f44e04fb073cd5060e01b7d0149c1d62068981dae070881b7c3818375ac073c92fcf453b801a507bec1efa07ddc5f54983074941c41a29075bc1b1284459cb01d3f067d5dad0d019e356a07d075841a253e143e077d018a5072dca07bb41a71067cc1d3b07cf41af706bb5b90fa85b64b0476a5 0x146b1bb1be4e9079b419aec8da95a05973656d87a952a0559405781ef071c41dfd4ec87cb64a041e69007b47d55d8306afc1daf06d9c1ab7503841a79076fc02150d01075813d81e818a506ef81de0007cc1e3e1f057406d941ab573907cec1b3b31cc81e2f07ba402ea51c1075e110be06ae1506ee024ef4f47334f2075c8d893e42c41e384f8007bc7c47b81e3c07d9c7a55c82f52801a2f078bc18e2067841e64079fcb901b6306acdcdc1f397ba2b647f5018a007b9d2ec1c2106cf4a7e64e6c8d965a0723699681061f4ad4036590c13a127500fb965041e33077b53cd94b6c6c1067982ac4d94e7b2bee6c11af12f075af23b59681ed6fb4b0401e056906ce81ebe0620b4069b01db2081da44b212306fe0484007cf47906fd5a079c1b3906aa5cb41f2f182cd1d81a25078941a6b076c41ab346400c9650041e6f069981ab0422076801d7c7ac068c803d9514106397b63d96c1078cd1f419ac7f3070f81af2721435a7c952a052c81eff06ca401ba1bf5625631e20ae069981dac06ab819ec38706cd01aa472807ca81b2a4e11ee0cb07dd8183c1f4063892941a6206ab01e313fe075e019aab95f64b0401e01b81bd141b3206a89c981f2806ca12fc2b01a64076a8c06a981dfc6ff4fc00eda8404307e06932f009641505bfc1ba41801b51bd53e069841da72443a806a9d4bc1d77) (cond (Nat.blt j 34) 0x1c85db2b055a42942980214c8013390a62818680a707ae55e41a6d1321bd5e00a92370e91b7077cc1a4c0a80aa003b01e2c13e07c801dd0c01910078f1d1ad1ab06b136077e01d02c55bc3815d15c95e01df2281eb8009c53fc0270522009bd4f0026e53f009ad59405ed5e0017b16cc05eb3fd017a95c005e90a0017a01a630179c1a66008f41aa3008f01bc023b06b9c026206bb0026106bb4026087cb53a04023d06bb8023da87b43b04023b06bb4023a66f008e5db80238177008dc1afd008d81b20008d41b21008c81bbe016d01c63016cca8405b2263016c41c6c016c01ca9016bc1cbe016b81cf9016b41dfe016b01e2b001f7f33b001f7f4fb001e732fb001f7d4ba001f7c00dcb4704007de92cc0079b4036e9101007f11b001fd766001f741f707dd47f47fd6803ac1ead10ef41c794f1781aa3077a52b81a3d078f41aeb47c00cb9560432d50e01070e41ae3075c41be3067a41e704f207c068dc19828d4c81db706b9c1cb543d067dc2b55a95c401f41fa1f91fc57d0e806a801de606ba01b6e06da01abe76207d901b6455fc5ceca06b981db6076c9f881a6a0c1b6c07ba1cc5bb1c079c432a1c20156f07806fb55a01e851bf06ca4007dc07dc7e07c87e95ec6643981a7e201ae4076c165c1de406b981db4069a1f801b664dfbc1b6c06af1d801f624a9062ad3dc1bf0101b28 (cond (Nat.blt j 35) 0x17438c39c3998b41d3d632940b058b42d1dc19808b99899cc0081a0192500321ac8db53a0400c1f6d003063075a401120b90040e100406b0729800c1dc1c33002541cba00e06b0714db07706541906807d07fe43181f2f060c825f05b407da17b888dca86f81aed5f2061b01ba70a700d3c1d01941d9a141ff8865b43b057b42908841c2d0ea728a65b43b044082e41aea0b40bf06e906ec1aae06fb16fc0301c55620062ac1f6206fa5790197d0080677150601d407806ac019ee5a507cf40341a419557c188a077741f3307ca4182c101866a96d43b04036a58c1061997842ec1f4bdc006c4076fe06b901978637a8db65a0401438001438401550cb86280401c2c801c2d001d7071a001d6071a4021500964130401819d6a00181997f80201ffe0080a08c02c1ef800c0a400c0a400b07ebc02c28c02c1bab00a06eb00301fad00b0a900d07000d07000e06dc40381e6400e079b403955f300e5002e508c100d06c00c06e00c4002e500c100b0788402c1e2200b078a402c1e2e00b6c029b0090720080768001c1e210060710050a1f00101d400c1dc008287e0058c1f25541e610b607c43506906f08183d0fd503d81eea56c001e05881f2407b4340680e50f0501e6006f073481eb4078c0183d0610788860659c6c41b38076060fc1a661af0770649c1fb807ba41fbe00b621104ce81a44 0x4008307dcc00c2b41901841a82b1c07c06d0b400307b06888009b06b8c07c1ade301a8d1c8068281f3c63a063d58d8207dd59b5da419ad2306332f50b50028ca0680c1e470a106478b))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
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

end OMACombCase4


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_case4Proof
