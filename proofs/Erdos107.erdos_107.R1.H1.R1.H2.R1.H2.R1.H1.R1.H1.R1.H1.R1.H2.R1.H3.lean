import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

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
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  ¬ (h 1 2 4 = true) →
  h 6 9 11 = true →
  h 9 13 14 = true ∧ h 2 3 7 = true →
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
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  ¬ (h 1 2 4 = true) →
  h 6 9 11 = true →
  ¬ (h 9 13 14 = true ∧ h 2 3 7 = true) →
  h 9 13 14 = true →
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
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  ¬ (h 1 2 4 = true) →
  h 6 9 11 = true →
  ¬ (h 9 13 14 = true ∧ h 2 3 7 = true) →
  ¬ (h 9 13 14 = true) →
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
  h 11 13 14 = true →
  ¬ (h 1 2 4 = true ∧ h 5 7 8 = true) →
  ¬ (h 1 2 4 = true) →
  h 6 9 11 = true →
  ¬ (h 9 13 14 = true ∧ h 2 3 7 = true) →
  ¬ (h 9 13 14 = true) →
  ¬ (h 1 2 3 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 9 13 14 = true ∧ g 2 3 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 9 13 14 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 1 2 3 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1


namespace OMACombCase1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,true)],[(567,true)]]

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
  (cond (Nat.blt j 19) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100c00b87610402802a1d94100800a87630401802a1d8410040720098765040000000f041bc0261d8c100000017c100cba5204006a0098757040068009875504012000e76540400fe00a765404000000bf0403b6518101f009874704000000af0402e59101003d001d95181003c801d95101003c001d9508101400987370400ec007653604007e00c743404007c00b743404007a00a74340400780097434040076008743404007400764360400720075436040000001f040261c9c1002e401d94981002dc01d94881001ac021d0901001a401d909810019c01d509810019401d508c1002a002dcc80100298029cc90100290021cc90100288021cc8810028001d8c981001f801d4c981001f001d4c8c1001e801d4c841002900350c941002880350c8c1002800310c941001f802d0c941001f00250c941001e80250c8c1001e00250c841001d80210c941001d01a001d0c8c1001c819801d0c841001c00190c941001b80190c8c1001b00190c841001a80150c941001a00150c8c1001980150c84101a00d4315040600250c541016009431304070035084c101a00d421104060025084c101600942110405001908541012006421304040015084c100e005421104000000cf0401cc84810092c010c85c10000000bc1007650204018010c814100000027c10042103040000007f0400001bc1 0x10039c3b718e010059c32e98e01005c03b658e01005cc3ee58e01005c432e58e01009b03b6d4e01004f432e94e010098029d94e01004e432e90e01005883b650e01008e81d950e01004cc32e9ca01004f03b658a01004fc3ee58a01004f432e58a01004ac32e94a01008b829d94a01008d03b6d0a010049432e90a01004b83b650a01006f032dd0a01006e8329d0a01006e03a1d0a01006d8321d0a01006d02a1d0a01007f01d950a01008883b6cca01007cc3e9cca01007c43a9cca01007bc329cca01007b42e9cca010030f800312200212b007a02e02e5cca01007983e1cca01007903a1cca0100788321cca01007802a1cca010078c1d94ca010039c3b658601003a832e58601006f41d950601006ec1d948601006d031cc8601006c82dcc8601006c029cc8601006b821cc8601006b029cc8201006a821cc8201006b41d944201006981cc8420100000013c100fedc40401ae00fedb404007f00fcba404007d00ecba404007b00ecba204007900dcba00400a200fed940400a000eda9504007300cba9604007100cba8404006f00cba8204007800ed98604007600ed98404054032e61010019c032e9c8101500ba97304006300cba6604006c00ed96404006f00db96004006d00cb96404006b00ba9630404c0366194101100d98610403c19402e6194100f00d97650403418402e5d941) (cond (Nat.blt j 3) 0x13abd9421090403a9b9421090403a71b398421090403a5d6421090403a396421090403a1f54210904037fd54210904037db54210904037b954210904037965421090401a49832109040377f432109040375d4321090403739432109040371643210904036f543210904036e0fedba804023f0fecba80400c1bc0372e5c1008ec6e43b72ea01006dc3b72a20100d903b6ea201008d43f2ea201008cc3b2ea201008f03fb662010021bb00506000dba910400c7a00087c40000003f048a432ea6201006943b729e0100cc83b6e9e010088c3f2e9e01008843b2e9e01005f43b721e0100ca83b6e1e01007ec32ea1e01005dc3b729a0100c903b6e9a01007d43b2e9a01007f83fb65a01008843fae5a01007fcbf03b6e5a01007f43f2e5a01007ec3b2e5a0100bd83b6e1a010079c32ea1a0100bc83b6e96010078c3b2e960100bb83b6e1601006fc32ea1601007a03b6616010069c32e6160100b983b6dd601006dc32e9d601007803b65d60100b803b6d9601006c432e99601006e83b659601006f432e5960100ac03b1d960100ab832dd960100ab03a9d960100aa8329d960100aa02e9d9601006843b2e9201006a83fb65201005f432e99201006983b659201006a43ee592010069c3ae592010069432e59201005f83b655201009d82dd95201009d029d95201005b43b2e8e01003a43b720e01 0x401aedba9319040420d9873190403ad98653190404b3fed43190404b11e1db943190404af1a4ba943190404add9643190404ab3a3986431904017edba921904016bdcb72190403eed987219040165dc96219040379d9862190403e8987521904037598652190404a3fed42190404a1fd9421904047f1a7db9421904047d16aba9421904047bdb842190404792a5d984219040477d964219040475d9542190404739854219040179db9321904013cba9321904027ad98321904033b986321904046bfe43219040469fd43219040467ed43219040465db43219040463da43219040461f94321904043fd94321904043dc94321904043bb943219040439a9432190404372619843219040435f643219040433d643219040431964321904042ff54321904042dd54321904042bb543219040429954321904042765432190400bffdcb9090400eefdba909040127fdb95090400b9dcb95090400e8dba9509040121fdb94090400b3dcb94090400e2dba94090402e3d9864090400f9db954090402bf98654090403effd432090403edd5432090400f1fdb91090400a3dcb91090400b2dba910904007ddc951090400e9db95109040079dc941090400e5db941090400e3db921090400a6ba921090403b7fd421090403b5ed421090403b3dc421090403b1db421090403afda421090403adf942109040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1014e21d650ac10139619650ac10138e18e50ac1014ca1e550a81017c50cb586c1017bd0cb546c100ae2a4ae46c1017ad0cae46c1013b5d6e586810179d0caa46c100abd4aa586810178d0ca586c1012be192546c1013fa1ca546c1012ae18a546c100f9a0ca546c1016e50ca546c1013da1ce506c1013d21ca506c10128618a506c100ef20ca506c1016bd0ca486c1013b21e4c8681016ad0c9946c10169d086e42c101695086a42c10168d086542c10168d0ca442c1015fd086442c1012fa1e508281012f21e504281015e5085942c1015e50c9842c1015dd0c9442c1011988bf72e1da41011936ea1da41011892c3f661da41008a7f72e5241008e3f6ea52410089772e192410088f72dd9241010dff65d9241010db721d9241010d128b661d92410099ff6e55241007e772e55241008a36ea55241011eb661d5241007cf72d95241007bf725952410108f66195241007b772e1ce41011c3f661ce41010836e1d8e4100ff91b3661d8e410079772e14e41011a3661d4e4100fe119b661d8a41006ff72e4ca41006ef7258ca4100fbf6618ca4100fb66194ca41006dff72e46410079bf6ea4641007fff6e54641006c772e54641007836ea54641006af72594641007dff6e50641006a772e50641006e36ea506410068f7259064100ee90a261d906410109a61d5064100ece61950641 0x1018d6a2e59681018ce9ee5968100fde1ea59681010c76e7f52c100fd2ea7f52c100f8772fe52c1014c765fd92c1010a76e7d52c100fb2ea7b52c1018fa61fb52c1017f32fb65281017eb2bb65281017e323b65281017daa3b65281017d31fb65281017cadfb65281017c29fb65281017ba1fb65281017b31bb65281017aa9bb65281017a21bb6528101799dbb6528101791d7b6528100df72e3652c100def2df652c100de72db652c1016ba1db652c100dd72d7652c1017e261f592c100dc72e7552c100e82ea7552c100db72e3552c1017c261f552c1016821dae52c1016c6a2e59281016be9ee59281016b61ee59281016ae96e59281016a616e592810169dd6e59281015ca1daa52c100da61ea5928100d9dd6a59281016ea1d6592c100dff6e7d0ec1016da61f58ec100cbf2e750ec100cfaea750ec100caf2e350ec100ca72df50ec1016b261f50ec100c972db50ec1014ea1dae4ec1015ae9ee58e81015a61ee58e810159e96e58e810159616e58e810158dd6e58e81014ba1daa4ec100c961ea58e8100c8dd6a58e81015da1d658ec1014995d21da50ec1015ca1d650ec1013fe19650ec1015ba1e550e81015b261f50ac1015aa61f4cac100bd2a4ed0ac1014ae96e58a81014a5d6e58a81016ca96dd0a81017d696dcca81017ce169cca81013ae18e54ac1013b14ea1da50ac1) (cond (Nat.blt j 7) 0x43298c6010a86318041d72a3b5ac13804b16714994e12bb4ff57d367583857cc38d8c06c5de919ee9fb52c10feba8804aa57d45ad1ed7e402e9d941dba654904b943ed5bc036590413d5819d86cafe98a072bfb5a810ca87580432994e012ec2060083d2dcac53d55cccf4c0b753b4a70fca758043f2a1e01dba7539042c81d4c42010a86538076594c641018f52892812c15893d12f92b09e9884681da4263b631460436771107012bd1fd2ac9e579c4cd8805fd2f53ccaa58f1285584eb4e94ee403b59141cb9ed4b0429d90e01a7fed6a069ee50e815e801b932ffb668101a8fb3ee628101a872bee628101f832bb6e28101af32fb6628101aeb2bb6628101ae2ebb66281019df2bae6281019e72bee5e8101bca63b29e8101ac32fb65e8101abb2bb65e8101ac7b3ee5a8101abf2bee5a8101ab6a3ee5a8101aad9e21fee5a81019d9b9261fb1ac1019d2e1fa5ac1017cea3b71a81011971fb69a81019f32fb65a81019eb2bb65a81019e323b65a81019daa3b65a81019d31fb65a81019ca9fb65a81019c198a1fb65a81019cf2bae5a81019c723ae5a81019bf1fae5a810108f2e365ac1018e321f65ac1018dae1f65ac1018d2a1f25ac1018d58ca1f2e9a810198ea32e5a81019869f2e5a81018fd8b21f2e5a810108d8aa1f2a5a81018ed8a2a1ee5ac1019d261f596c10189e1f2e9681 (cond (Nat.blt j 8) 0x127040d883c832a54e010ec652804b6b3965d43b05972d0e81432ecbfd4b0400a0ba6d54b058dd1ac056157c0f06a513c00fdb930403eea54107ba65b43b05aab654c82410cb953804552fecfdbaa044e83fb21e011448c03fae4c102e9f552c107446062c00856f00feba606e57b52c10fea878048e803aa19c147b2f1a6ed54a07fb54424101ae1ad56e95994a13e0c881e42817916b04a8eb81b4fb19dd8f81f47e06d04a18e818924f03fe43807b6243c1ac1a41b01a8bc87a8fed6a076ea192410650fa875805d6190a81070281ac80ca652804052207307a1246381ae310c97f8ca8ce19c47c93a8a3b43f85b44200cb94380596ae2fb53f5bd3a70761216d694f8c32a18a010a86528041ef2a3b52c1d965219041a1d6a10a81075210804006b07257e4fa0fc6691ea10fc18c06990a97d883304e2076210804eaceedb844143ee18a015aa3f65365b437e6a81c4d08254b8a2cc3404f706806f0f96661e77b062d1a35355b337d3b96bf0cb8428055e8c996a1a99a84f4a64b247c3327b7630b8fed4a043ee18e01965ed4b0490feba78044ba1ea50e8100ba870054983fae1e01ba8e96b06e1bb52c10a864380404eb7018c3b58e86ede919d91c55f51ec32e50a01b9fed4a05694e70be41d8c86013246752e252636e743a03fb29e015f95b74b7677288dba63290482b01b658c4241 0x403590c014a900ed6350729fb5ac172513a6e1081f03842a000bb75ca990681d96410904c9504281d96541905ae8e902db65944241ca6ed5b05ca994681002cc036594c1006532005cac18a7d9653090597590e81fed6539044941df2dfb5ac172a531a0529c32dd4a016b000fd64505d6e50e81127ca7fd6b0401d4c0810ca73080405b21b25a65aa06677e00da96005cd9ffcab49a5f43106206087a643a04036991c10614a74a34a12b1582e5a84183a7cc07400ba941051987902c1bec3f03a8ad01a9bfc6a91f0025884411bb3b29bf52c1eb9fd4b050bc5dc40a90ab2e975ca92a0545bb3eea281015f1680281d067172070ecfba6a0419418819005a673269cac03f2e4c16a166d6371351271331311a14d46ea6b147d2a707f060c150c76328050e829a58b546c130b8428c28450eca968043b2a1e010ab232a7f52c10654e86ed700077667358c4e4772a13ddad0451c50f5212f6e44de84c2a56ec064196bf6ea19641a86b43b0568c3a18ca010c8632805c005e82921ea54e8156d1fb3734a32a1004a1af41b83b21d60100c8752043a83fb1d601161785d41fc2c46ac063cd963219058940365914146a274076320805cf4036590c100db647051850b432990a010fe6b316a5ae00d965505dbc32194a010e865280418cc5712802ea194157a0741ecca9ed4b045fd1cf23ae9a81)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5d8c3d438d0944dd6e4c34efce22f3d001a8198c4dc18f5066061c019c1ac9a83e3654c8641060bc294036d95c10053213044fd3dc98432a1c2013f80e07ee00ca872054fc1946941878009642304d8018e973200db947052dd4ace957fc6ac03f6d14113e7261220ea0ec2848c4908770732db5420905594fec4b56bea3b55281b9ed54a04ecc3aa18a01222a86b54b0432190a0100186e0096541041c440700af5ac12f3b8008e54cd923317977e35c53d72933b008654306e57f52c112d0ac018bd8c402ea50c17234fd6dcc418e044183b494bdc07907b76b1a06351818211f5cafd96a0537750ca6438044953504dc3b18f439075832a19201536008654105c84062962a0fd6fe4f858491cb1707407676617b6346196304a46818bb301836354a8b08721080418b0062901e18e6a2e50e810dbf94caea3552c12ad34c018996063965fd4b0431a1ca8f96b0509848002832a0ca012cca150681017fc3cd88100b47224ee341a81b1cf05c5899be03e9bd0c47a062c42a5d4a01060ae614c86414fe241b58b802a1c8814a5375cafd98a050f032a10e010ca853806a2e55281dba8549052e1ca15068172b5005f66ea4e400fd945043bdbdc03590c8178181cc05957fbb2ff66c100feca2057e02a594a0177273a1079c0006543004decebcd003857b818a3fed321904cd52ec2a590e01 0x10a864280401a2063b4192c7a56771b15b95bd063fddadeb5de5d94aacaa432e5520112cfd96219044ed6cc4f1ef5ae44f5694ccd1b469c5fd8841d509c522d2a51e11bcecfd98a0721b552c10ec86280406a917c77f5b30639c19266711ab7a7127063e5dcc4dc4e51a45ec573f1385a17bd065e82a59520113c0662a47f112f6b81a206558017a5a70ad33113657f3a9064c8a9de7e353911eeddf4035508c166e00ed544041fc69daac7d8dd4c944cde8c4d448d1945dc01772a40ca8728054d4eb48853f418b76879568c2a4cb44c95ece9c329d4e013a4122060c01bcb00ecb93051e47075320805fb44f0aa1a986a55dba84190403fae54107d424328410a07fa504241009ec6f418a949edc1f8288a844bc2e19a7b953a06a2e54e8167f077005ad3c819237767626f61261340b5d9654090449df90c85502c10b2178fed41090658b506c101abc49c4bdf8110619c2d4036195c1d853219055c41dcbec4815a4dcd55632710f17ff1de0aefd9654904c086f9ce83f84802b17a0fd05ac3d030f6009bc67ab0681e006d675009b900ee7381340fc13c0086322048dc1b04d6ea350ec113301a9c4f818370ad283fd5ac1c4bd43e958cdb54a49ac032a1d017a60ea7f83018a877e760076420807655082413803550cc156f06f061d96f54b059b003f6e5411b633512c1b30f312d) (cond (Nat.blt j 12) 0x112412e2c03af754a61b044bc4c006f41e66e71dc8c3947f4183c2e9231061d0197a1ed7e7737063d5bac18af13513007d0a45402595141fed6549044b41f03fc8d04b03a46129060b4989fa5caa5068112a00d94130729bb52c107a01bb5bb87817b418217e37a9066066f97dd7d5ad46842adf36d0bf1c3cc617c22c5ab0a85e54054ad12b11bf5b95b847dc3ec1974060d83fb2a2010e42e21241ac060a05fc8f5f904b04984ae593546c11bd01ba831795e25f011f817d1c36a064a019676b21ec060f419f10631e87fe066ecba81908c01e02ec0061a8186817023a6f96ef0e301ba17a020ee7fc066e4184a0c3f4dc819b30f96f8176061a4f9006e765fec19b806025ef57c418a32e77f936d263116fc5d82a590a010fb066c51c83dc5d14a8506194eda9f258e816ef1f90f301b91ee97b818a02e47f636a26058d91d1780bd1418630a83208048d10fc18a76ed1f70f1fd9651907f65442410619006e01b37b65ea48d80187c2e0060ac96ee7b47f236623c7f4066c59965321905a9d79dde5dec3c11fc3d03f47f95f41ebb5bd52c119aa87c84948e0032e9c01a7cb86a0432e1ca01b86d54b048acb064fc7432258b0a01aa418752b97eb339060921ee50e816e600dcb870721f552c133c0e42db803b21ca01226064e9fbc29c84201a7ec86a050adca19468121892a1b256c1 (cond (Nat.blt j 13) 0x403f2a1012ac2280fc8718047942921e98c6811e722ca6cb43a04076d76c23f06181ec0196e76076477c7b80649819280a067c13e26676196a52c12750cb86580419f3067c418b306599c3602a800a9656042a550e0100d95410419c18b45ca98a1d7858d5ca4ad003b5514117213e6c6b46bc6c4737036a2642b0a5b943a046b45cc29d4ca011a5079ca7ed5b043f29ca0101d8058c18ae7397711fd36b0875328046ae5d750ec11a82e501cfc18a123173e060c8e27d79ea84c0f76e2680679d03f42387a206581cd818fa007532405d6a50e817b02ad061e0616a0711742e4067fed6409040365cd4118f6fa1fb5bd0ec12003658c4101cdff6590641060527641a04a6f5321640b0765bd0ec10a96328040061cdcc9cc4891177d12385a943a05d808e819b900853260418b02290608c0365d041726063a81898f9d1633386326306f44ec4fb5fd92c1085210804f98f81e809f418682c406113afd9610904cf5d4a586c17a0007f1db4192b6fd161fed610904036584c146d752d61b051e32bb5d681060943294ca01ba5d43b04072112416b28aa007227207217310f322b061a8bdc18a21fb7f56f56f9558c419b21233c2a594e0132a532641b054c9902c1532610b0421d50e01dba61090470ca752804312f3ae5fe163975d64b049fc01eb73c063e9bc018b4237fd9640907fb590641 0x100ab1ec5fa4197506e66f341a6a4f70649890c9d58ccc9ced419220fc87580489c1a402aa1cb069a01edeac3ac1b019f01a45b17af00a9650041834060c0c917f98c1e7c3063c8184182a4b475a632a0498c07f8066d819707a606083729d9241ca7d43b041f93a829c07b12a4141a62063f819819ea7f5066cde95ea4196d77377147526d060bdbbd840c86502c10e507d75a932a041f8182300d9633059076063a879807ad06206799ef4676f1018fa2691bd060aceddbac21d486012d485902c101ea82f994c842411340aa133009edd7ec066a9df1e81ee019640bc2c43b21ea23c1e50b816622f068bc1929063c4680790e90df8bd8f2e61340bd532d41b0491bf1e70638c187fba7d53b0407a5278068d019be1727e90669dde5df419610c8753804021d4d0120dfcde4192417b2f16e15eb295ecb84025900c1532940b04025504c10b50a31bc0a112c1e2965d41b042bc6fc6dc1877062ec498077d77e27127e1a04c19b7772776064e818eb31288321d4a0100875240421d482013773711732e95e3fecb949057d0025904c10ae2356ee9b50ec11a82fe320526410a0478018b312346fba7d43b0658f506c1061b5ca98c68101ebc999dcc18e04792019ac6790619c4dd995dade8c192f50df49c4af48bc02594d412ba5ec6602a82e036e062ec9f078478cea0e803f2a5a01))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x5d4a506c1675001894b81ab706d42c7401d9480132900752130419756b006ab419601dbe0600b763406df250e815f6ec9fd4b043cc3b25960167201fd4310567b16f17a18abc07f44ee4ec17900b8731042dcc42012ac00db83407721cc64116a01ffcd0603ff402a1d46010619818bc514801aa9063c8196922a0e91287662cc805c8953052e0f42924e6527631a0402e9cc41fd9631904018c40c10e90a7310804c9904281578fd94109040060f95903b2dd6014bd52b243843b1794186b01fd1ed038438838c07f37e350fcc2a1d5201069cc2a1d4e0106a802a1d4a017bc060e06064881a2922547e4a00ac6f46f27b67fe00a542404294c820146c1380a52108056af21f592c12761610e23fe0e3061880064adfadeecc3eb063f43fdbedb8d4fc9e87384988811e41ab67f9279135c87d94b0437f47b64ba3f2065a429d50e015a74a50bf27313e01fa0192824fa018fa6e02774767f60fc6f82cfb82a150e01b85d94b0403661141060cda9db951bc7acd844801ab0273061ec7e94e4cfc32e1d6010cb8538051fd38c79829d50a01163a7cb85a055fcbd42dc7bc006489f803d1bc0197c06091fc1ee1ed019e221ae14d09bc0365d141965d94b047cc1874061c91d8d90fa01a2c063a038c193f42247847257c0feb7580418310b3160ba7d94b047abfa5842410639c3c329fa5ac1 0x5aa08e4998b921ee54e8122e2e2062d4506cb019e11f11f4181c91fec954905c81dd21f254e8134bbc7e8b6a7300061d018a4062b96061c039529019ef1b8332576574062c83b2e1e0106ca019bd1ed00ea874050067bc68c3e4afda888cc6c6597592c11ee2bd0fc963804aec03fb25c1fe9654904887c963a0753a58e8176a2e6107c7b23f5ac167d0c86538040065a479479c416a1bb52c13e1001967561347b078c795ca190681dc86549059842e194e0100187d14606a842a55ddcf4c8430b41a77a312247947b0a85328042a85d14b9b88ab4ab800086530049cc3fc4b51e000a5571067b8bfd4fcbf40060f82915c02bd1b81f89066e5e00a8754041839068e41bdc0a85218046060b8f536407854e0bdb21f50ec100dcb85043b2e160153f85b632a04bd80581f55a42a119c1dc01d94c0106bd419b1583aa1d60100a87520418300629018ac06bbc1a3036607857857400a5324055e5bb43fd4dc96ab2f15e70a763280696d8ca81a5b862a04806c00b8750059ac47a7b65d43b054a83b2d960100187c00cb943041827cb9fd4b0542051c0521727cb7fd4b052b8ec96a069fb25a810eb8758043fa9d601638eafcb8a04006089406d8c1801cd0c8197d008753604188184595d854e418716297fd067533543746004310104d989ad4983f0187a62417a1a56222ba0002e5d401279) (cond (Nat.blt j 17) 0x40063c1c1314f0068ed6e91a8193e1260679089018202c026194411f0065b53d4698032195012fc1751287a223786b943a044a8dcd7c58acdec70c85328049b578832e14a0108fac18b10f83201f50018ea852941b0614a586c10f21be0f16a61b32fd013461064d4ba87a44946c95e401274e6068c56c120fc5e806dc47e8c8c9dce88bd08ec1a33066c0f808f44f4dd0fa0dd99a8c88183e001a2506485100fecb5043e819b82a87b65e606dbc036610411241f77b10629403f611412ee2a73a03e42f0a7cb43a0419ab064fceecdbccdc52364ab76d6e33673763653bf3bc3e1ecafd8b05d6a18a810eca7580405bf36d3b7773064ecbe92f41a2887cb43a041b673be3665fa3bc3ba0c8cc3b21960163f5e1060cc1a282f7001aa84ba00cb860061b2d0e8100ba867042a18ca014ae33647e37d3ae3f40018f1062d43ac19a92797a75b70f64b5068807a41a65063d418eb062fc18a10670685b906d89206df81d0690e356ec0194c8c13781714bc6b43fe3703fc7a2061d8fa8bf8ed0ec8da4ec03a994a0164cdc8424a7b643a041e01e42b2a3b25a813a000feba407abf2da81eb6fd4b05ab03ad94a01001b31067987e41ddca18c6810a51f787c943a040062a4187937c181b7217896d643a041b731e30be5aa067062c9a1bc7b80e94a8067cd6c018e86a0061d019f51a90ff33c2e5 (cond (Nat.blt j 18) 0x4b8cca5042812e1004e01b11a82a148201527310a040424064c81931172069f8e5370e0167637265061854c41a7c63945ca402ea54c1681f01a62060c1ea9ff818f256847e3223294a185b943a041af30668c1937064d518c02a5d4011f306ce81bbb2af42e1d2a96b366148641060c402a14881062361068b32ffa62811e7e96fd4b0489f2ba5968100cb8d3270ca8528056c4aa6a1ae52c12aa528641a04d8003f7064944e98a84381c05948e0d986ccf808d0ec9df818e64722f62fd47506ba019784381e906ec5091088021949013ff0086320050ecc840064f4fd0b13762300a76340419f42e47f206eac5848d01aee06b8819ea065f93f13e8aa4fe8eb802590c413e7433201a6c6253bb1b606ed1fb418e10693334213e30d3dd1ed1fd0b8fedeacdd50b4ff72bfae2813fe46306001ecd3f518d0fc32a1960163a3a03fc3a23fa4e60cb652804fccdc6d97b4ec1cafeb6a040065d8eb04b8fc97e88b0a841ba3060a04e53e01a6362016f2b63fa3be3e64782b52a600193312d5f922b0609c4e13dc1a625ff4c80c19754f32a03ab2a83b30648cacc1a640a3c86d43b04ad10fcaa53b80063d41844d93d41a605bf46f18032e1881065884a819e822806090c885edea0a948f481f54fa064884c44b97e18c8e0a3275b85d43b04908fcc18b91203281fd0018f2254a18c6811e00f7 0x11ad2321af631985320904ebc6c83fc9dae17b52c1c86ed4b041a62a7eb86a043e2196e52c101188196f1b056f06ae869472b828e06bb81ca006aac1aad06fd02ec1aa12a3061fddd5d8d8e5f95dc57b4df5fa41931177061cd2f0af0580e912f82dd90e013b53a67f63a900cb870052a5c872a04ac86832e3b5ac1237a7b865a045ec689d98043c102d46a95a41ab44b77e3098cc043b0b40d2d8706b9c1c791a956806acdec1ba05c04e4bd1f898a81aa617e66a066d9388406ad50915b95c08959b05e46958e8f395066ca4cb506c10fc3c0141aa217c668068c1580fd04940101aa106b901bea279061d46995941ab066d0053215046ecac42067894f92b81a3401cec18a17ab1e36e50bd2a9010d42b89d818721a356206ab59a81b0189ce852e80d2c1ea9ef14ca506c162b2e84bd06c951d404331a15600c1bf1171274061c01aab6680607382e606a1763394b106c901a384743644bc060a19b1d898815889f8dd0ddf594c82414784a801e0aa17417f53e06aa4183e06aad991b564398a024ba2b84a04ac6623374af06facafccf419645c18fc43e002a45f94f41aa83589d2dc19ab757fc1aaa6958c19c5cd8fc1be84710feca58041b2006d943b92b58b15912a9e9003658d411f86bb63f16c178b87d43b0419a41c3bc485b932a0764c84241010a90e45ad99e96e4ca81))))) (cond (Nat.blt j 28) (cond (Nat.blt j 23) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1273068854e55e4f8eea3652c1067c019e2a65b94b069d6d0ec14b20719d94a106c14b90019b93aa6d5f01af206ea81a26071a4eec1c2f1f6141a4e9c18fe26e0cb8628043b2e1a01067e0becd8419fa1f14b8a85b94b0418ad7393bc4af1bf5313e34e9017068c0bd93f43072a450094103040066cce915e01af94bc5230678819b8ba8d96b0404c1a2c2f213756e26757606bdc18a80629862cd1018fe063f16b1972e52814770ec653804f01056b068a4bbcdb418bd57306bd14cae46c1140066e44a4036e19415641c32d94e01001a7487b543a061ed94e81622db5f94b06d97652c1652b91b061f2d4e81066b91a803721941ecfdb6a07197652c143a00ac818ae1bf57e06ba46d03a9d0708c1afd06af01aba58b9d04f81bb2e46a20c7081bb05a62e32ad43a3cee41aeb4e71f50792eb12900ac418ad701afc06aed51be57d06ba06ccb983a4f4f71ba6a108b8c1ab9070886d48e98e47d0ee0ba84a09fc1e01a6d4e62e2380086d08e5fb0ee005a3a75b94b04edc1d504201011ac6e55e01ae31ae40b84390a4f20d3069b018663a43a64601b567c07094193a4785c1bfd2e57f22be06ad01ab62ac081baa5a02bd2a747624ecd0b448c7011a86e15dc1ae21ad3cb8038c94f100cb872051069a818643a23a443e541bfb064e0b8dfc06cd9e8af019e406ac01af52aa0629802a1d441 0x1067e19982bd7c81b7306af019327787761714f45ea0c8643805382a1b652c11250eda8780419fd875a92b058528002a97ac1b61621167065d5dcc0067d0af42a41c385ea06d817b01b6d06ad8192c00dc963056068cc7875b94b059f01ca3524385068d81a28067da997252c15fda7c643a0565f6065c19b1db82812f45893f85c02918c978babf71a814f0001a2047f0a306ac019265e606d9c1a2e87b643a05776f06bc4558600dca85054b721b652c1163ecfdb8a04b065a01a7407a001f97841b6206aac19214f7ca8d96b051e97e91ac19f2067b9463400dba450403b29901063a92cd2d4066f07a06a9c18fd6335b33eb143f53bc1d2996e4ec1068a8196676606ba197290e81dbaf94b052bc1d400d2eb6dbe52c1064f81a6a0700019611ca069ac0063c0d07306a8018f65e2067b86d94b04f16d06c4fe758643a056a03d16b81c7ba7cb65a043aa10e014ec067c0d0d2cd6a0193c3e016e9b652c1069940067a81b56c01b31069e818f046946adca9109050e994aa46c1ca6d94b043b2996010019e606fdce06cc818e50cb843804ed819c1bb606e9076ea07527a062f019a8062e8032e1901381a2532806f857f47061f76e104241db8f94b0419e5062cd1f834614f5ca8d94b052fd38018700e647b7418400678018bf06206ec41b7f0ed8438041bc1a2000db8470418af3af) (cond (Nat.blt j 22) 0x124193f06bf50e98c41ba7070fc6669667141bba12d5330618c19b13f856f7f10b70d7a54d15a14d6ea19524162a1f30199c1a7757f4eb6635b4db86549047d81bcf84076f52d5655616616254e90018e406180bbc19a63ef2e806ed5db94b15915818a18914dc03fb2901001aa2666073cc18e27680e906cb184f600db94504193700db943058a81bab06b801bf206a90789390183c060b019a21be2e406ec5da994e506c15275ab631940b047314f86c18881a53994c43aa1ca01069946dfabf65a810600ea7218051ae9f194a810669b19750ec1014f001d48481067f4ab02a1c86016fc87b932a0400bb06bf8a06ad14d068d94a506c1162537067e40062c81c685fa06dc01c2806fe16c1890182e065d01a600ed3bd73c2b606e8c00b80719d7e41b6f0709c19350d6bc1a3f5a6a7b843a04192c6a8001a344250658c2d81c655f706db57e41b7a06b8c193906f2ea0c1d28064ac192918284ce07c09c02e9291ba58941a390690c764380419a26285f47a24bc4bd06c912f9f5c00b45f706de01af70708c1b2552b37a5a20a01651af06fd432a18e0117b5ac632941b0558c8e50f40068a81a81c6007706dec2c41abe064d01c200748c1ceb064a01926067c819247b607c063d018f22419fa668215896a97a84cd0883065f18a93d97b044e3144a460688a1d6a4ec1741cba52d001a28 0x15fd5b606b060e03f8006bbdabc4d99b4192f7b506de42954c19d558c1bc19a5065a41b2f7b936a207f4032e980106d801b2c65a943a04187b081ecf001abc133072881c70064b1ed83b61960100dc867059a06d158d9b15d87ac2067d81c89c55a44bc006ba419297b3069065fd48daed49807b26a812f06dc81f81b28dba653904507556006366987a652a04fd807e775a942a049061c8012a66d5a706d069a43a1c860132f87a632a041ab500dba85043d121ef0049996a50a81061b019e20df816881a642f376665a932a0402bd52a52b67252c0a5015c848818fb7a106d941c53f19854bc1825064d59941be606bec1c71070dcc997b419bdcb9fe4b054a83fb1ca015b1063dc19695f9639ca9e43b051ec3298ca0143032406aad9c548d58d4980321c8812fa6387b887a932a041be62ea77f57952e063001ab40fb06ca119419018f477a06cf819f006a52806350196a064b81caa63c06bd0c0bf00ba755056d01a6b07491229edc0194c98106032d53a576701a38603066d1ce0b9e9ee4ca81015d01a34068d83dc1b3a066071999c19b81aa0105e46fdd5f0b86d43b046e569c1e1cc419af0cb932804b8c006ab59b41a31069959c4d0658c3d13d59a53dd3c58bd8b54e4032995015370ca521805cb419ab13a2e0001aaa0f1ba7d96b041a6166d5aa063a5dbc1b337d3f419237a9)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1067a419b71a42029e9d6e4ec117962f26106b98d17a13876a6f20d0d11cc18a60ed06af9cb03b0032a1c016255b966d6af1f60e71ec005a18e58cc3a994e01654b91b05ab9aa96f55b9b983d4192806bc83ba9f194e8116f005bc1cbe072b10067a05f5e06791ae996b2070cc1b6806bd81af26a6287150b85885909cc3a57dc5a5aa85d21e994e8100dba6505952a46c16bf064941af55b116a704f05ac0077d150043103041aed158bc5a9ab43a1d4e01072a8a067885dc1da3066a819bc066f819e06b4077e41b76067b01c3346730187a073d81a360e1736653a91b057e4706cfda876e9906414b8007066fc5d01da0066a419bb06784599ac5006dcc19e90678ca75a643a05c8849c3e03aa1960106bc41b3b6b77770b5a65d94b042bc1d90420156967767d0600b5063ee192a46c1001abe285801cef6a106fdc1b6d0678c1caf06cac19bd06bfc2e190e014b2192b85066d0bdc43732fa064b8dc92fc5901b2072e1630e75328041ae175a843a043fc013c072ac19b963372d06b8c298013b072a98a4306b898c80104e81b674a406df419337b9081c790a2063fd59c2a407b80cb863804db0197f7bb0649d5941c224f1004dc1b644a167a06fec1b7a0a0065a81930068b1fc1ed82995914c59d81fdd071e01abe06af01aba062b966b0302070845d14ed5e81ae4067e1112443f 0x1075c41da31b606f8c1a39074959892a418a906a9c18f35e3067f41fc490547a6af138667001e3e1b507591bd81c6c074901fc1b01d9c8018018343c183667a381b6227c2c5066a839c78c19a40e9071fc197a065e00150408156d72d72b072d17841b3ddc865190419fa0ec8638044804d1aad98c006ca81d6007b1b10726fc70b060c9bc81c68281b3e2781c4981e61076ed8b81d20073b8280036a19c10c5f01975065cc41769948641006b81ba76743d1b401ad06e98a72246c5aa66d6e601c958956f9c85b9cc5f1001b38078ec1db56281ab06ee13d5bb01ba40b941080418e10e20f10cb8708042e58c401a86eb071b01d235ac1c5d0794501ba81c6b073f01b7a2e10e87508045759410a040078b41b3d071b81bf54e5067cdb1a46e7071a01bb10689c1b7d6694a20bf065a419676fd6f90c1b31116957a5afd69cca83deea19064101bfd8a41af3065a4006cb95f85b97940078a4906a5cb7ff0763108041801d2e17f06eb01a2206de01cee073e98ac8842a1942012b8677659410a05ff81962065811edbd9bd01b2662e103fc98372190641dc8631904c8498c0db863190432612ff001af60d90621780749dae41c2f6bb070f01ba5067ed39c8a50f8590ee89801b236244762fedb864190401765db841801e2607495adc1c2d06e8c19f96b906dbc1ce5076c019ef067b419eb) (cond (Nat.blt j 26) 0x41e39069d81c205260dda17be1ea5528106cec18e5066a40541c3c069d01bfe076901db61e9075e1ca81ca006fd81a6c074e01a6606dd87069881a3e063902b856750c19a656e86b954a055ac2c46c12a9b841a2f6795f55730649529404c1c3a141a600638831e7075d9ca01c7e068f02b01a7276073e4b706dc019a206ae120739c01950581001b3e13a06dc81a6c069c07941bf2069a01a627223c5dc4e15a9c8019a206681cfaa32e5281629064001b3c074d84e01b703c1c3606ca01d7e076f59881a68069a81d721e306fc01a66141e610a200654260431c1ab77bf7737e30638dcedce571a906dac1b6308b301884d589dbf401e106fb81a64074c19b58e52d1295ae92d59c858c0070c4c070cc1b25075ec1dba63f0699c7801d6f721071ddc8c1ca406fb41a63074bc1a3d6374a66ae1ac06dac1d2106d9c1b6366c4a46b75371a756306385ae4d9d9c55ac006db0b070c81a6a06fd01a66075e81dac1bf075b9c801c767220728c1bec069881d2e068f026364a56ad1ab06da81d2006d981b6266b0696b6536062c82a15881a266b85ec670063f15a91f0006cdc1d311be072a802590441132241c30069901a66071b81d6c06fa81a60070d002e61181067bc02e5518106680197e7bc009542105ccdcc40259484106d881b3a384dca865906a1b552c15c4a97f1bc80070a41a3d (cond (Nat.blt j 27) 0x47c01c3d06acc1c29076951076bc1caf071f41c69070cdbf1af13bdcd568d006aa41aa506dc41aa3060d41bbb1f11bf3e8069fc71ea00cb8740518cd903e07b01c2e068f1f981a76b76d94b04efcda8da5db2d0e81a5cb43a041c2926eecfdb7a04006ddc8a81d790759c1c3706ab4b6f6281a7f060843b61d601069f01b6a7c1c22071d93a118c1de2076a1ad41ca806fb01aa67207fa06dca96e10e8175b843a04d881bf63b800dcb77041a31068cf1d7652c10f40ec75280761be52c1ecfd87a0405c8841bfa071b93810ec1c2e06a91bb419ec764073941c64075c01c720628018a227f33d073f45c0e9cea01af606bd139cbd4eed8a1be13cc1b6a001be355606fc48801bf9075bdd841cb70ea752804b36900ea754041df41c1c6f6ec061fdaf4cddbdfabf662811342bd5a6774069a0196206ae019e24213594a502c1063fdda43a948201a5b832a05884183d00ecb84040387e1ce43a9d420107a883a9d5201076cc1be70708c1a79072b4b881a731603600ea7538041d64069b81a6a069a29dae52c10b916073321a8062221a32760b106dfdbb7abf6e28116d2b317fa7c843a05da41be77ad5f973feafdc8a0419a877e65b910a0459c006eb92c46b0abc0329d4816325f700206de87b41bfa069c1ca8994c985f40081bbd1ec075a5da43f41b3d007adcb81c76072bd7071f01c3e 0x1069e9db81c7e7fc71ba0e9cabc0070801ac1b0516b073cc1ba95f156885b942a05ca01c2c070b95976e1902416f206ecc7b81d31779067fdbe402a195014723b1001a41bf80676ee7c1bfb06ff0199a06806a076f41db5066f42e1c860160036a51c106e8c1b7f07ad01cff063edcb0e773077ac19ff0638c187f062e418770648d89c1a7306ebd2d3fb58ca4106ea01b76060c1d9b2e3b52c1074af2e3b56c12ac07af54c57a1d9c02ea1041067dc02ea14c1139076e01c6806ff0e842e194a0100a8750041b347261392e846807880f2e90b8521804d53a942a07661482412e7072f432948201a5b942a040070a0f6576ca06dd81ea7063b9bfc192e2ed5b006dc01ea507699fb01bf606ee03b2d0e01062ec5fdad9cf29ee18e8100cb94104bac19fd963d42b041b7e066d0032e194106d941cfb6f606794f84cde9ed94e813e13a2d9653290418e907532180400748c63ff42873d06fb401c1ea3008078d40241e260090789c0241e28009078ac0241b6a00807bb80201bb90a972180401c1d2f006074c00141d31004074c800c1d3900207af0006eb88d41daa076901c62075c81ab806b070983b69d60106906f8450758c594036e9d4122000dca77041cb16fe49af81aa706dcc1aa5060a45c76d94b041c30070b9cd0182406fd81b7a0638903e23c1a3e120001aad230075fc1d6d)))) (cond (Nat.blt j 33) (cond (Nat.blt j 30) (cond (Nat.blt j 29) 0x1008643604218c860100a9644058d81ba4009643306086502c123806080182c081af406f8018786b876b002b4196b07a7bd064f432a08601071c2ea350ac1002a9cc45b8183c28193a7686f67fa06bc01dc00aa0a973077207885dc41cb1064ec19615221c1b7d20a060ec96f57f906bbc1d80070ec1ec2942ac2a42a1cbc1e20770072c002a5d4810799c1abd401f2a07800532120401d50d011a0178064dcc064ec193d4fe00c763405dac1b78009632505886502c11ddac3060d21f298e816ed7f106b9c1b80070d5c9c2858981ca80c8751805af9d69886816beba6d42b05ff41ae306ebc18676a773a01c8c18266bb6bc7f2c7eba6a041a0186506b84007b06f07c8c1ee907cb41bb806ea81870062809cc991ae839d48601070f418236b8226001ec1d6c06b07906ab89481ebb079c1cfc607c841ee706aa01f2b06ed819be06ea11a0187a6bb06d99ea1fa18c98809c49881c700729a1aa55281863a92b0594ea4ac106f8c5d43a194e01074f0ae4007607407307ad81e6b73a341cfb06ec614e50ac1065a11905c88081d3a06ef018a856d7301a3070d80075941d01c81c5be01eb4079a5ce01cf906ebc19674a30098641057c419fe15e807d5be41c346ac06480182e72e00953250594e50ac106d89486502c1137075d9cfc19617f73a86e97bf2b0681ab3001b1bcc1df2063a81a22 0x41a6f06f97fb2992410ca952804c901e6b7e60a32fb7e1077e1bf6d9750ac1062c01c20001cbd0f00ee1c19a37b4075d41c2b0678d9941c25fec654904183200eca65041e3d7e219ef47c81d632d8ea54a8106ef81f81df3c65d42b05972d0a8106fe9ce80076ec2f03a42e82fc3a03a82841f7207dc01f3606bbc1f7a070941c23068b41bf74b70638c18bd06ed41e3b7f71f66a12e0072fc1cab064cc1975135070b5ca9eb81c35141835072076bcac43b618e01073d01870072987b4bf021fb26e0b70722f22ed2f72fb00398a981bad075fc1a29001db80e60b70bc0e5078f1eb1d0c1f33070892d018e07f41f367e2bd072a01930070a9c9d98e1e990a81060d4ab5cfc186d002d439438c3911481e3a7aa075a81c200c1d3a061b18ea50a8115cf4f001c730b80b50e30e20e07670b40b30e1075a01bfe3d0008764104031d9101078d9e981ce6601e7e0787a7582bc1b52c150c8721805ce4b77b072847b877a02672e1060ec506c8c197b0aa46e1750ac17ec074ea086542c136967506e9c1875ba8d95b059dd9d81b2e0c1da25f8002f01c6d0ac0ba77c2bd6a27ac2097ba7a6673674667061cd9d81c23076857dc861502810cc06fa800b80af0aa07cc8906fec18f5063a59c5f9c00b7071a81bf467f7797a97b77a3ba8ed6b04a772a8b942a05af800a60b60719c1c680a773a0b4) (cond (Nat.blt j 31) 0x122c25fe04894818ea10a81522076a214e58ac11fa3600d7f94e190a817712f4061f15e4ce81afa004b81fe4071cf65884241075c00072f84ac4b84b01fac0679c1ab9077cc9068074cc2941eeb07a8c3941db3067841c697f2068848ac5073bc7bdcfc8f102760fc0ba4fd100194c9c10bd074f01d3a06391bb15942a150a010e0065bd1c979d4cc0072f16f4182532c062d19b5ba80073dc1ca9072f04a849c4a01e7f14183f079e419bd7ee076bc1c65067f4188037251c1070f19f81c3e063074b819b67e476215ab01bfa0095327055802e41d37062d41e2e07394a22c0f60b81efa65c42b04b84cadc741c36776001cb6073cc49849048c1801d2b07d07b8c2f5d076ac19b967b7ea070ec6071b41fa4077ac19bf06ac44066cdf840258c8c14819e487ca93a041ce118c200072cc4841cb012275a0c1c6a076a01d2807a07b801e780ba07998ab09ec7900372a1c10c41800f60fe0f1064e01934060b9ef1ae01ce26ac001de5067d4806aac00fe0fd0600b6066d15d51b53b5ce81a7a062c1ca0ad418beb87d42b041c2d003ec3f43e81cae0f4070e03ad4b02a53b02b432a59601074ac18b7194d01cbd069cc18b3060a432a146014b685b941a0400f70f9072a90066b1ef41d7e070d16aca2fd1032a50e0157b2bf66c1075b18e5f9818647eb001ca70f400a964607fb2a5241 (cond (Nat.blt j 32) 0x4183e060d018e5b65ed4b04186077042200590186a360067f4183e060ed4d81879062b5dbcff0016116416707ecc19fa060ac1a3a0e1074a0183422e76e0f70639018e21357a475c863a0401381391631617e9162165216841b7053b072801fb10619c1864063c81d747e1072b01e2acb7ed4b041d7700ba76704183207e9c1c72ba7fd4b0420748ddac8a5df43c819f7130004f84d44fc4f5f94457d06db14dc1c7c07eb418630618018ee073f81d627bd072a01fbf067e81aec078983e018f209dc81834069067d819407e413c13413e1600f70d4d81c7b07eb019f3060901a3323d7bc0729c1e2526e2a8061895f01fa4071bd0b9d9cfc81b6b060fc18eb075bc18715818e94340f075a863a044b4013c073bc1e06072ad9a0362a076941d7f06aadbf7f6594241004f04e840728c3cc1fbe07df01f31060801ff20729c1da5d952109041a26238081cfc26963359db01ca0075071f98f4cf018e46a76fa004dc4bc4e01ca1065b41ca57f51a507e981c25069f4013812e137139501dfe301fe107efc1fa506da01b3e07fa41c74071981932265101ea6074b81cfa00eca84055fc19a142f071ec1ccbfc19350758c18bf00eca66041cf47723682bc36a12533b0e0001ce613413312613612c0739c1fb4067bc907e881c7100d9545041dfa074e82b01ef2075b83b098ccac1e5daa10e81 0x127e061b4282f079c81b3e4bc1e9281a2c4a47e843f061c43781b26523072f05df21f50ac1064847c14a8017f1aa1a9073981ce406688d80bf94a47bc1c6e065b01aeaa7cb42a0401a91a7404841eaf0a0ac1e6e0653218041a3f069e41bb50738cfa819ad3a40103069c5d41d7800ba8630440649418f74b50ea8718053c81ae0875b93b041b670068c91a1345fc80a0941e6806cd03ec1ea917107481f8e5976d2c1965d42b041cbc072d81cb007fb500628c1a3616a4ee52c4a2002285f128000c1ff700317d2f600317b07380014192d00516f066e00105a85d8be000c5d419fa006073f40141d2e004074ec00c1d2200edba004016717216f17117312a181dae074b81cfc073c1288cb019f45af56906490a841b2c072a01fb7072b8bad094183707ef43b2d0a01072841fbe0c1b3713b4fd4fe08488580da81a274e84bf005c05945bc5b44074b16b41fb5072801d621284a0567072b01cfa06488ba61ee50a814e836c27e7ec072dc1e352b8074dc183f13c233061a81affa8ecb6a051c9fbc01611627f216c16e16a1254419ef066aee9f592c15a9563ba7db4b05fa01caf07fc01fb006ddc1ca7072841cb307fe01c7b241838061a81fb807ed81e31fed2109041d7e067f8186d24ff4182f061a8183a2b0963ed2b041d79075ac18f7063d46060bdf8c4063ec31380f013766c6e6136))) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x4022b07580022a075840229075900228075940227075980226075b40225075b80224075bc0223075c000a90629000a8063e800a7060cc00a6063d00076b43b698e01007b8fc801ed3e3001f8e8c007d062ec007e0ed642804007c774007d8da801f60a832180401f4062e001f31e1001f93d00076f9cf80075738001d0ac00075b43980076e9d88007af403e61141001ebb5b7001a8036d9141001b403e59141001ac1825001a9d88006b5e7006f91d0006913c001a02f001bf07ac06cc1981806f86d01a81906f41efe076c0e401fff07ed018a324286d073f01cfa073e01b22073a96b019b60679019e8072a298ee4ac107cbccc53b4ee8953387b954a043b298e01863b92b0594ee4ac1074943c8ef81e7f865d94b04fb0ec018b300dca650418ff27b075b41838369071ec197906bdcf006dc1da40611b368189c1b518807fdc1fac061ec1da80a08c1e70167062e5cb068c19e8072981b30073b01cfe079f01aac06d981b6000ecb64043b2d8e013b963b952a045941eba06a96996d0ac1062b49d819418333644b60e852b0738807181ae1b2686c01d2f07bc41dbf065adfc92981ced07ff81a65a7c943a04187506dd85ed4f41ce053c006c1a1ac1ae5d22818700819b506cb41ceb17807ff01aa30698c1874011646ac6bc6b57481eee17d0768091c2a194601659321a041b7026d4a1 0x43002f418029282fc0a5d02d82f04b42801eef69c4a947c0019bf4e912decfd86a0400a5c42cc2933182e9d07be01943c01d4391e00ec86604d956e41bad128072ac02e549417b74e5061079d82f4037299c107e953cc00a5b42bc292f00b9325042d5807bcc1803ac1c002a18d810e80e3542d61b2e52814710a707cb41ea0f2d0a81002c43d828350e1062d530a5a02a81e42c97068ac38c2f82dc1a291c2bc1e03c81ee31210c294cac2e4cecafd6b041da0066b595c2d41f7e00193100fec720403fb29810e800fca75040382f83c0c07da44ac188182a079a4192d191b0013813d16c003d06d800f3263004dc4f8bd80134363004f01926004dd3d4013347d004b11ac00ec066a400eb069d0027a069ec027b069f8012d06aac012606ab8012d530004b91e8012b7fd004ac9d69ee55281004a69dae4ec10049ccf40126278264004949ddecc0276124266009d448c197b004804bc00ff963d52b0400f806cc000fc23e003da1f2d0a810099d8f210a81003e82c800f7a86b42b0400f7a63b42b0400f5a6b952a0400eb06cf4023d653842b0400ed963d21b04026106e88026006e94023f1bd008f87c4023d06e9800a0676003901fffb2e124100390e840062f87d000e1fd96329040062ec1c7a001e3fb2e4241008c818b80ea008c7f6484241008bc1d3c008b8488022d0f5008b01d3d) (cond (Nat.blt j 36) 0x400f407707cc81e03cc1d8296d0a6ac3b4180612b0a106e0ea7518044d84c42f8b5f006fecaf98b076e3e5ac1077dc3e81eb9875b91b0400a6983a029686c3bc1c81f2d07a1250aa0f90ee0f020707ab59143f9a06bdd64c1fc19f2081fbd53a52b52607bad3f01b54a800ee103f41af61d954c0ea0a59c29a50e7681c41f2c0791240b60f10f300d5421041f3f07600d9523041dbc06f812ac1e9fb400eb10307aa43a84b84c029a20e40b30ec4ac0f3066ecaf96b041a41efc13a076e819e70730710ef07ee0006c0fc07c9c1a81a7d1690bd0b0003a04b41a83a4206e069883e83b81a606800e706a0a4c8c9829600a5f8381307c941c83f41b03a03d8706e092cc4d94c91c819ea067e44dc19b54b50040e20a4fc297d0bf483981a41f240710fc1260a1801a81d1f95cde18f50ac1066cc1cb7caed86a0419e10038c1981f211280670e44c40c1a827e2734066c41cb5068e419e00120c20f10e20650a4b4c84293b0a5e42ece07c801b43e019c38d2b84c54b51b419e5067d04c819b04b0003c0293a0a5e02e8d0e106407bfc1b03dc2a41fee07ebc29a20e607ccc1a82f01db306ed41a7506f46c066bd2b419f30038100ef06ba0480283a0ec5b90a4e429770b93018c1efe06b0f60a82c706ae1fbc1e42dc1f3c10307eb838c3941f3206900d9525041daf06ecd1f81b5f8004fa (cond (Nat.blt j 37) 0x100506e3299750ac1004084d4015107490014a069c001060ca62180400c4c8014e06b940185c00181ac4d80185a00181b04f00181c495d3583880181b81b3700506d078f80101b01b2d00317f00306d0708c00d10e000316c00216a002301af3001a4a70735816f4eb0c282e101a632f917722b63d0bc069cbf6e192410045818da2c584580186e060fc1b2c3ea4fd001983559281888070dc286c1a36a34ae3e94fc078cc1ced1270cb95280400c1f21005701aee00406bbc00c1f6200207dbc00db12200212201955644d74316e06ba01b6e0b4078b04dc49c3d83a43a81ce6069a81f6a06ac838d2a1aec8d84ea9d710ec10fd06ab45a828622ec070b41a3600e2974cd685b41a20066d021614bd068901cb8069901a68060cc28be0e71350f712e0a0804a02ac3905a42a4049958b68506aa41ab51780e40e71210a7904904b41a241270b1065844e04e803b5494107da05a01bee062c83fa98e011661322e807ff42fe997b52c11ef068ad7c0034b5560e913b00ca86304321886010b313412512f06fa41f6107fe45883e8b919b00104d00142dc01c2979007203940182979006381c2100516e00416c0050ff0050ff00613600516700513a00413a0040ad00306edc00c1fbc0020a5b800a6bc29710f80f107b07a064284bc29240a506c919fc5064f803fb1d0106b00ca750072bf9d681 0x400830a2a00111162))))))

theorem ok : empty (outer blk 38 700 39 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 38 700 39 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x101500d97610404c28002e5d9410028c0321d9410028402e1d941001fc02e1d8c1001f402e1d841001ec02a1d941001e402a1d8c1001dc02a1d841001d5e0098765040073700261d8c1001a4032e94810049003b655810048803b655010140098757040480261d5410018802e595010018002e59481001b8031d9501001b0029d9501001a8029d9481001a0025d940100198021d940100000007c100987450404402e59101014008764504048021d90c101b00765460406401d951010170076542040000005f04032e8c810000002bc100b963604010021d8dc100000003c100876350402801d94d8100800765320401801d949810040076524040000002f0401d94881002a0029cc94100298025cc8c100290025cc8410028801d8c8810028001d8c801001f801d4c9c1001f001d4c881001e801d4c801001ec02d0c941001e40250c941001dc0210c941001d401d0c941001cc0190c941001c40190c8c1001bc0150c941001b40150c8c1001ac0150c841001840250c54101f00943130407401d0c54101b0064315040640190c4c101a009421504060025084c1016009421104050021084c101200742130404001d0844100e006421504030019084c100a006421104020015084c100600542110401090043217040000009f04010840c100000033c100000bf040000007f0400001bc1 0x10edb8380401b90cba8380402770edb7380401b50cba7380402700ed97380401b10cba63804026c0ed96380401b00fb96380401ae0cb96380401a90cba5380400e90a985380401b80e765380401b60c765380401b40b765380401b20a7653804017d0cba4380402380ed94380401ac07654380401770cba7280402320ed97280401730cba62804022e0ed96280401720cb962804016d0cba5280400e90b9852804017c0c7652804017a0b765280401780a765280402230edb4280401610cba4280401fc0ed9428040170076542804013b0cba32804016c07653280401f70edb8180401350cba6180401f00ed96180401ee0ed94180401620765418040160076521804012b0cba30804013c076530804013a07652080401380765108040000004f0403fb71010078003fb6d01003f803f2e901003f003b2e901003e803b2e881003e00372e801006cc03fb6501006c403b6a541006c803b6e181003c0032ea181003b8032ea101003b0032ea0810069c03b661810069403b6610100190036e600100188032e610100400da980040000003f04032a6101002f4032e9c8101f00ba9730400aa00d98750400a800d98730400a600d98710400b300cba660400b100cba6204016c00ed96604016a00ed9640400ae00ba963040740366194101b00d986104064032618410170a600b98650405c0365d941) (cond (Nat.blt j 3) 0x100ec650c8424100ebd90c8424100eb83fb6ea0100bb03fb2ea0100306e00dcb970402e81e70edcba80401e50edca880403a40edba880402e20fcba880402e00ecba8804037b0fed988040087a4015f00dba910400c7fc0088b801f92b70cba9880403750fedb780401b20edca780403710edba780402af0fcba780402ad0ecba780403680fed9780401a80edc8780403670edb8780402a50cba8780403630edba680402a10ecba6804033c0fed9680402a033d0edb96804027e0fcb96804027c0ecb9680403370edb8680402750cba8680401720edca580403310edba5804026f0fcba5804026d0ecba580403280fed9580401680edc8580403270edb8580402650cba8580403200ed98580403210edb75804023f0cba7580402fa0ed97580401bf0cb97580402390cba6580402f40ed96580402380fb96580402360eb96580402340cb96580402620ec76580402600cb765804023e0ca76580402290fcba480402e40fed9480402e50edb8480402e00ed98480402210cba7480401a30fb97480401a10cb97480402bb0edb6480401f90cba6480402b40ed96480401f80fb96480401f60eb96480401f40cb96480402af0edb5480401ed0cba5480402a80ed95480401fc0c765480401fa0a765480400e40edca380402a30edba380401e10fcba380401bf0ecba380400bc0edc83804027b (cond (Nat.blt j 4) 0x10138b661086410138365d08641012f8fd661d08641012f3f5908641012ebb5908641012e36d908641012dae9908641012d3e5908641012cb65908641012c0eaa61908641012bbb5508641012b369508641012ab65508641012a2615086410129a9d508641012925d5086410128b595086410128259508641005a36e4c8641011fb65cc8641011f0ec661cc8641011f7650c8641011ee5d0c8641011e7d90c8641011df590c8641011d6990c8641011ce590c8641011c7550c8641011be550c8641011b5950c864100397f72e4241003d3faea4241003cbf6ea4241002ff72dd824100cebf65d824100eab721d824100ea36e1d824100e98dbf661d8241002d772e54241003936ea54241003f3f6e50241002bf72e50241002fb6ea5024100d8f661d02410029f7259024100c8b6619024100dd0cf661d90241003bbf6e482410028772e4824101088cde61cc82410108fd90c824101087590c824100393f6e44241001df72e442410029b6ea4424100d88cae61d84241002f36e50424100c9e61d0424100fae590c4241002db6e48424100c8661c8424100b8a6188424100f9bf508424100f93b508424100f8b6d08424100f836908424100efbe508424100ef36508424100eea6108424100ee3d908424100edb5908424100ed25908424100ecbd508424100ec35508424100eb995084241 0x1009cf72e4ca4100a8b6ea4ca41017cb6e9cca41017c3721cca41017bb6e1cca41017b1487e61cca41017a93ff661cca410099772d8ca41009877258ca41014c13e661d8ca41013de61d4ca41012e26194ca4101784a9b6e50ca41008e7f72e4641009a3faea46410099bf6ea4641012c3f65d864101483721d8641013fb6e1d8641013f1397661d8641008af72e546410129366194641009cbf6e506410089772e50641008d36ea50641012e7661d0641007ff72d90641007ef72590641011db66190641013a12c661d90641008a36ea4c641013912b661d8c641011ba6194c641015bffb50c641015b76dd0c641015aee9d0c641015a765d0c6410159d28661d0c641015976d90c6410158fe590c641015876590c641014fd0f26190c641014f52ba1d90c641014eff550c641014e7b550c641014dfe550c641014d76550c641014ce6150c641014c75950c641014be5950c641007ebf6e48641006b772e48641006f36ea4864101187661c864100697725886410108366188641011c90ee61d886410068772d48641005f772548641007a36e548641006b2ea548641010c661d4864100fca61948641013dbfb508641013d05cf72d08641013cb6e908641013c3fa508641013bbf6508641013b05a772508641013a86d36e508641013a05e2ea5086410139b72108641013936e108641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x101ca290ae46c101c9a10ae46c101c9190ae46c101c91ccae46c100ebd4aa5868101bf90a9d868101bf9cca586c101bfd0ca586c1017ca18a546c1019918b61da506c1018ae1d6506c1017b2196506c101bc9cca506c101bad90e486c101ba550e486c10179218a486c1018d9da15068101b99509d86c101ba50c9d86c1018edb90c9d9468101b88c9d9068101b80c9d5068101af8c9d4c68101add0dd8868101ad550d886c101ad9086e42c101ad1086a42c101ac9086542c101ac1086442c101acd0c9d82c101ab1085d82c101ab0c85d82c101885aa8c9d9428101aa0c9d9028101a98c9d8428101a90c9d4428101a88c9d04281019f9085942c101a850c9842c1017a3fb61da4101798bdf72e1da41017936ea1da41017896aff661da41017816a4bbf7261da4100bbff72e564100bfbf6ea564100baf72e1964100ba7f72e524100be3faea524100bdbf6ea524100b8ff72d924100b8772e1924100aff72dd9241014ebf65d9241016ab721d9241016a36e1d9241016995bf661d924100c83f6e5524100acf72e5524100ac772dd52410159f661d524100ab772d9524100aa77259524101493e61952410148b66195241015d14f7661d8e4100a8ff72e4a4100a8772e18a41015b94df661d8a41009f772e54a4100ab36ea54a41014c7661d4a41009d772594a41013c366194a41 (cond (Nat.blt j 7) 0x1013aa16a5ce81013a61ea58e810139e16a58e8101395d6a58e8101dae1d658ec101da61d650ec1001832873d92b040060cdd0f58ac100182ea73d52b040761987d42b040060aa9cf50ac100182b743d42b04006099cf2e4a8100182473ca82a0401afa3c982a04006081cf218a8101ff9cf214a8101ff1cf194a8101fe9cf290a8101fe29cee4ac101fda1cee4ac101fdd90ee4ac101fd550ee4ac101fc29ced4ac101fba1ced4ac101fb29ced0ac101cc68ee58a8101cbe0ee58a8101cb5f99cee58a8101f91cee54a8101f89ced94a8101f81cee50a8101ef9ced90a8101ca21daa4ac101eea1cea4ac101eed90ea4ac101ee550ea4ac101eddd0e98ac101bfa1da90ac101ec21ce90ac101ec50ea1ca81010e616a58a81010de0ea58a81010d5ea1cea58a81010cd4ea58a8101e91cea18a8101e89cea54a8101e81cea14a8101df9ce994a8101df1cea50a8101de9cea10a8101de1ce990a8101dd9ce950a8101dd1aa61ce58ac101dc9a9e1ce54ac1019a218e54ac101dc590e54ac101ae1a861da50ac1019fe1d650ac10198219650ac101d999ee1ce50ac101d91ce194a8101d89ce190a8101d81ce150a8101d8550dd8ac101acd51d94a8101ac54dd94a8101abdced0dd94a8101ce50dd50a8101cdd50d90ac101cc9ccb586c101cba50b546c1019ea1dae46c101c9dd0ee46c1 0x100196d062e21fb65a810018b1caeb96a040062bf23ae5a810018adc7eb96a040062ac18b087eb96a0405bfcb8d96b0405bdcb7d96b040062ab21f65ac10018a8b87d96b0405b7cb7d86b04006292a1f25ac100187aa7cba6a040061e018a087cba6a040061e6a32e5a81001877a7cb96a040061d4187a87cb96a040061e21f2e1a81001871061daa1ee5ac1016daea7f56c10168f72fe56c1016caea7b56c1001837987ed5b040064872fb656810018ffbaed95a040063f723b65681015df2e3656c1015d72e3596c100182b987d65b040060e21f2e9681001839a8b965a040060de9ee5968100183587b965a04057987a965a040578ba9fd4b040565dcbf94b040574ba9ed4b040063972fb652810018e3caed94a04006386ebb652810018bfa8ed94a040062f69fb652810018bbd6ed94a040062e5dbb65281014cf2e3652c1014c72df652c1014bf2db652c101ff21db652c101f8e61f592c1014a72e7552c1014e2ea7552c1014972df552c101eee61f552c1014872db552c101fba1db252c101fb21dae52c101d9a96e5d28101f8e9ee5928101f861ee5928101efe96e5928101ef616e5928101eedd6e5928101efa1daa52c1013f61ea59281013ee16a59281013e5d6a5928101dfe1d6592c1013daea750ec101cba96e5ce8101eae96e58e8101ea616e58e8101eb21daa4ec1)) (cond (Nat.blt j 9) 0x10028c842010752108068ed94a81d96521904019a89ab8ed1b85ac91f1bc4d994c9d86c1182a1d4e011a43f85bc0a7543804da5fd04e76595064101acd9f5aa4ebdbf1ab4fb51ddb81bb065a93613651e10a8743804294c82014a11773a3627d964109042a590e010056f76a842006689b9dcfc294c8601286f598d2066ad8ee96e50e81b9fed4a0406a44346746a03a60fa873805b98fec197d3e3060f99d5ad9b89bd9ed1db1d89cb01c41bf658c86414b64ae0f87438042a190e0117447c07641080490532108076594ca410a8653804fb0182bd95410907b55042410fb9548072e7b56c101ad99dcfbc19717a8963d42b04183166872d63262a0fb9428072e7b52c1019ebaebf66c10019ebcbfed9a040067a72bfb66810019e7674bafed9a040661dcbf98b0400679b2bb6e2810019e1cbed98a040066ff2bb662810019bdbaed98a040061f32bae62810019b9cbed97a040066df2bb65e810019b5baed97a040062b3a5ff5ac1018b772fe5ac10018f5a8fb96a040063cc18f887fb96a040063db21fb5ac10018f4b87ed6b040063c818bb987ed6b040063c321fa5ac1018ac18ee87eda6a040063b21fae9a8100197fcbed96a040065f72bb65a8100197bbaed96a040065e723b65a81001977b8ed96a040065d6a3b65a81001973061aa63b65a81001971c7ed96a040065be9fb65a81 (cond (Nat.blt j 10) 0x76ea1d2410feba88048b11e1ddc18255fe076420805ea9897b55082410ca9548046ac073a77340391f85cd0681d9dedd2b01a2e0619c2cc2dc1dc321d4e014b107f0a14e30fc873804900ca8730403f2a1010e200ca964042cc32994e010e26fe47edba65490432194a01c8fba6a040182e9ca91a9da5fdd4f829d90e011734b90ca87380402a1cc81064943f29ce010b801ca9c951dd1f52d53bd995bd5cb9ce1d9018227ba7747215ab42700a8734041cc2a0c8601381a3b068ac01d90c0152e52a3643e0069a8fb94d87f83f2dd20156f06c00a5426068ee1ca812af0a5210804ff95b81b03f2e0e010fcb85806df2596811a31ff83b752a042a150a01d97521904ea82a5d520101bf01a9b99bc8fe1bd90d81ac78920a965380435b3ed6532904c17806501be5bbdb8cfd41a0f17b72217d0a9654805bc86f92882a1cc201007430205f0647ed430468062adb89be418b80fed6580438f5950c2410fe985805fd985329050d02a14c201736dd4c241537642a043f2dd6016aacb7ed6b052a3b762a0406e51b11b963165bd1ca018a06b772473800d9651041a018231818655b25ae06d00ed655069ee55281a7fed6a043e9d020101afdabdaecf85bc93065a365d4ca413d0990f1bf4188d46e71eed0bb65950241062a8fed6a06a3f2da8100ed645050904217540a059b42a1c8601226 0x11e41ae3a8753a42b0698f50ac1063842a2e9b50ac13af965d42b042f898194f50ac108753080421d4c601baed65a054d9042810638bfb50424153a621a0658b506c101eadebc1b41887067d92acd065e4182200a9644058e15f08f0ed8025904c16295ad06a84ae4230b9c4c819b81b5067010f90bb6e9d924100a97300418ad0019def05855b54cd38c1f418ac084990ed0dc3e09bdaa5107b3c00667bb16053207c062ad389b891b82a1d0a0126d7630a7642804cfed64090439885d902816200e72ec01dfd55819ea47f2a57f618480214c860100854340616a50e812a6069f80365914173501de9df5df9c069d91676430068f01a700f72ba2b87f70853208044f76e9d8241ba7ed6b076e9d864143e468fed6419042a5d0e01fed610904036590c1ba7d64b040365d0c13b6974d61b04394ca9d06816e6063bfb5fd92c1baed73a04076b069a41a38063b81a6700edba004192c06694197d176168062c449848818757ed068f9ec5e8596a50a814ed865a93b04a821d6a4ec10cb8658041a3c0fe87580459c60f16775235ed632a91b047f039418bf426017c51c4dd432e1ce010fe8738044c403fae1010018fb7f477c77073d72d4ed4b5068dd90ed061c1ff86a43a15a443143453860ef0c18be29be5bc432a50a011f001ced3ad70eb1a72922cc0ed063e5caddb9ff159c321d0e01)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x401d50901075420804afc025951416f67f4642910b048bc5edec418b4652a91b040875a94b04ce83a1d4e016f123900182c0a20e30075434045841b75102d41932062a0fedd4ea4ac10096213059cc0060a03a81b7206c882fc1a3706c6ec06b753d62b04cccfe4fd418a4064e82c02c8a86ebb5d681174067521760b053bdf8c2a54860195d742a042dc00e406cb81e0183907f1beba8ed5b0403aea141068cc1a250688d7a16b95d94f84993f03e01d884201064999bd90a75428055905b44fc5b04d059c1b66102a8188c061064ccfc214f58ac1064c2ebb616810019bd1ed0a51eb47353a762a042e41975064b72e3b5ac1baed64a06eba5d681a3b862a05ac018f11bccbfe98a0400b60a00a2985d64b0614b586c10658c07f57f406800a9746059f908840c18270e81ac063dd4b8a12600a7544044f94d407f37ee0b07f27f10a52a05f22fe67c3fa06b999b8195780198025908c13ff7350096403055670068dd3b019418ef5019fb00eda6407fb59524154036594c1063d02a594a010f227450a1acba7ed5b07ae9d92410fc0a97538065d750ac10875218060e9d4a81521640b0420c842010028419ee06398183c3af24036588c13bfb588641531640b05ce98868108731080407be7b97bd07b0704b90669c1a246673e506ac49ad8e505ab4402ea514163c062076062fc1835 (cond (Nat.blt j 13) 0x1ca7ed5b0450790f41f90ca721806e9f50ac1a7b942a05cc08ec0061a5cd43c0a2402fc066c402a1cc4100ca871041880321cd010eca73804ae8320c860100feb95041ba0e990a8172dca6e94b04007412b2f3061f52841be3060fdbbc7bd18c7c51fc5dcba723ae9a816802f1061ec187f069c41aee2af27d0662ab0e874280419a947e06f81bb1180584af8506595288036e994176373fdbaf96b061f2d9281548289001a6c13d2ba2aa13e061d81bbc6e8061e862e82e2c87ed5b06e9b652c100fec8405c8fb2ff66c100f00c8732049e03fb1ce0143b3f6e2812ff6e99241063e00061d01877061e019f306e804acba02a550a010e90a307206af81abc573379865a94b041a60065d418e90670ae00975470580a964280510aa065dd1c91b11c01bae6fc6ba42e12f3cbf21d6e52c1875a92b06e1fb56c1109ac18f02b1653a92b043b21ce01109ac012c0f01ecfd96549046e818233832194e011f45201b20a96e80feb838046cee97b52c183b652a04ba6d97b52c1131c8feb6a040124584b89b8a983a2e9bb52c119b840061801863122061901f03dc19bf00a8751047062223ba7d96b043a0700d9745041d06883a42f41d5af53cc1d8036508c107983a942a041e41f01ec0060f43f01d81aa506e884302e9d4e011fd0e3975d64b043900060dc019508010ed066d421d50a01 0x1063fc6f8da81aea1bb1e3063d01aec06fe002a591816ed62b281c02c4321cc2010c8731804794c0613a5db8754904a27a5419ff068c5a00a9732047a5ce50428173a651a0479a597506c1ca6ed4b045980063d418f71b4063d85a4d8018ea6e416a060e849d7063b81969067d41ae206cf41bb706fa04b8cf0cd9e389f47936e98ca4106a79dc402a58d8113c1691819f7dba7549042c4329d4e012b0ca7e96b044abfa59524112a12b12512c12d0018ef1ad76b1623390638daf458c18331204bb4e51381f537713a13b13d13013e1321601310018ef3380638818e606ae01be6065bcbd82f82f4f7785fa4fc146a46a81a233262f21ccd01b860700018ee3370638418e506adc1d81a6806fd42d401d508810b52380c7542804dcc1b6844c7755f74f9653942b0469442f22ee3221a60ccc01abfb2e524106b001e81b41bc1b800076541042c418ba6b413a5787704f400965430418290095403041e041b2324c7eba6a041d41a1c069078ecfd98a058b000638818e117f76b4ef00ba9430418b8066fc1aac1ad1ac160e994a8112873bca9ed4b0499403b2a10132306f005e818b0062d01aa80f9407f8e3227c98c57381849474b22019bf005e4d8c298c945f818af062cc19ba06a9c1b2006c88199577b13d23906f2281f907056f4c19be00ba765046a069c932000ecb9305c383fb2a201)) (cond (Nat.blt j 15) 0x5d001820060880329d84137f37d7db78e681a7c0669019a028cb43f1d72e12817fc0609aea3652c1571008d019a77fc7fe071b818361f87fa064b04dfaff662817f10eb87380418e6061b169800c840012b8a86b94b041d4c420150c9500feca780403fb29010fec878043fb28e01a75c94b043fa9d601c86ed4b0429d4c201a3c862a04306a84b9d0db865490406fa536210a047f36e1886410019ea3a72e1069f000a10e500ec87405d72e52810ec7538040065a43b2e1e01a75b94b059b03a9d4e010eb8658069fae1a81737069c80070c03841ab306df4e881b2406c8819301fb06c06b41f8838c49c7bc4a08801b7b32c37e0828530bb51ef10e06e80064d9f8449849cd9c2b1ee47fcdf4e84192b071c5df53bd0e4192f068d81b7e16f0c1990fc61b9dba641905ee860b900bcc194e0fa00e96470403b590c100df0192612006052e068d40064c4299ecc1c69071d42a5906012ac5e21b200e964504025040c107c06390bfbfae4424112b16a0fec8380698ae46c183ca62a040064a019291e73731ec063f41921068a01af306bd41b701615371e406da8a42b0f85210eb0f91f1068b0ce4dbd707e60913e0c1c8b9f29fb5ac10ed2691b01a47a45ba161165162164007bcdb7fb2dda41782a432dd4e0175b942a050904fbf6590241fd96419044f96d04fc00b548291106a001920 (cond (Nat.blt j 16) 0x41b3006ba01c3e3623d00bb3754299653219044b4021d5141062a53fdea5206f94f068991db65329043b2d9601066fc1aec4b5875d94b04700dcb75052c71d7652c1a3b742a042c4cd3b3f61e810668819acd86f94b057fc00e80ecb73805d6e192815a0062b0046f120062ec18711e8177001c6706ae41c2f33314df01ce006c85df01bb80ed8658041ca806618df419f82a200cb8740461c400db8670438418797ed3c07264621e3062d0006788a8419f4070a81ca406200ca87404cb41c6107a06acc1afb070ac7e81c37072e89f4032e1c810cb87480418b876a5ee5e0376061a01864065d86840365094132407a060ec036588410a86208052085801f01a641bc062bc07e4061c01aad070ec1bc1c01d4ee01cc021d90415ed00a764404187a1d39113260a7521804b993456536e1486410019b65b7062bc1caf06bc1dac9b81bfe32206aa01c780ea7638041bff070d47b81c2b46eb86d94b0429d0c2010a74208042a1906015e40064203041cf9061af6e1882413818c1902069c4eb0196e0692f5009b4186f1ee00d964707658842414b7fed620904035951412f0007542604bdb23b596810a75208066150c241a3c852a076e1482410cb854804007190329d8e01071e83060fd96209044900069c41bff069841a21376060fa5950c241db8f96b04baadd7652c175cb64a07b3f6de81 0x12f72f307c07d064d18f03bc18f0061909ec2cd10075436041d2fdb8632904a4be070d41b3d069843fae9e010ea62d1ae3ef0ca85480432a18e01064876ea1924116c668075f02abfa58864137bc7e965a04021484c11b9dba8219056880068c0bbc19fd3e533507298580df48c02a81c0186f061b5bac19f53e70ae2713760e50ad0a90ac001a2f068c074b606ac41ab7339334072941ce008f901b29068ec84b4064e8df000f32ea0701b263d62f0638c1d6900d962507f6588641007642607f6484241229001a2a4b23337b40672fe4ae06cb40068a419f94af068e8e06aa8cc88f8ef41a344ad3752280619c1865075cc19ed4a506284db82896cc50065203042a051671800689819f723f071f01cff072981c6e06d801af83720647c1a38060301b20067cc3ac6373226064c418670619418636e1075c419eb06aa128c1875061fcdb029d8820107f5b0a3b852a04297721482411630ec8548040067c81cfa072841b3b06bcc1c6936d69b0e6067b81afb068cc77ded82e81b75071ad4b0606a8ca9018e227d0a8642804196d7f9731532641b04762e62a00b87320419d523b73f364a3b752a040067b41cf5071f01b3606bb81c643685560e1067a41af6068b80372e1c1641bec7b00b437a1331d0b832c60ed8738040061f819b01390b633f0ec865804883721886410019e7073bc1c76))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x1012b01bb900ecb84041cf2063f41da31931683f40669fe58c86416fe36906ebd39b6dfe5ac1234004f40329cd01fecb919059e8e001aa82e1065dcfd01b428c1df3069d44e84ec4f41ca44ed0670c18ad6e50fea74804fc12b80365074f4197906f981df13f61d28c374fbc196f6b73625a130ca4186d42a20196b070e9cdd5bc53eca3b942a05ba803634a14772194641070ddcd3fb5442413e8962d51b058b000c1867009651305be9cc04e4f9403ee084e0f9019770669cce8400fb5c984ee18ae46c1063841aae067dd7ee1ee552813a6543910b04e98033840ab81d2a06aaccd42e82ed9f04b4192e06288036548c10f006e7c1d730733f706eb8e070881bf40779419613e1063b765484241fed52190418ed6a73bc2753af87a954a0721bb56c106aa2a1ae56c1084944a1212d131010ad0a45b032a18a010ca86480510ca743804021884c1064c432990a013a7a6b954a041a741ab707cd6f40069b0ca81d663ea06e859e80365954166d00d952504036508410639418c18f100da960048cc193a965d94b06597552c10649819fc00ed545059dc98ceac7b84b83f0eb41a781fa0ff0cb8618069f2e1a810086211043ccfe0032a19810ca652806996e52c100dba62045f0d1e45ae001a3c072a01a3d361072c81ced009865304d941ae106af53913893069bc1a6d3f44be341a283f0 (cond (Nat.blt j 19) 0x162d077d5bbcea418a717b06af58ec3218860173472e86a942a061ae50a81077d8aa431d886014a806abd6b7ae7f52c1ecfba8a054bca9c006c80ef81de356a06bd01af80b9111f81b7f06e9c307998329886014313675f3065ed298006bf82dc1de1da65329041b7c56706bc41b7007590196b15ccdd4e98ac1581b75622372066f10b8006bec1d380b4067cdeac1db9077b50474da63219041c21201d61074fd5901901b6d06bb98d36e988641dba65190402a589813e400ca65205900c8656055f43214ca013bc43e2e737b06db40067ac1db1077951b01c20209074c0a94194eb9e8cf987077ad0f9ea4014c84c1578d96531907f6594641d96510904a909c8014840c1062d8f4a41a20019e5076ac1dbf006321304193a46500cb86304e981d28076b98a402a1d5010a87548040321d5016fe0c854380430818bf7ff0e806ce075f90019be076901db843f7780c05bf5e343406cd9dcc18a70018f20669032190e013f5db86419042a14ca0106cc97cc0073cc1cfd066e08c8032a0d814fb064b41db343876f06000965350509818a42736fa06073e06ff418aa865b94b04038192a076c01c6106f952e002588441063fe98ee4ac1863b92b0403298d014b000ca86104ca7c863a0471680fea738052ec2bdd7218e810fec758052de8f1d8a813f7066a819b6632941b04db0e8c187d5a5 0x12ff22d12a02e9b656c112e069880076b81cb800b98560419ec77c77a46b46c00ca865041c7a2ea46c0a8654806e9f552c152f074bc183b550c241061cb8fd5b072bfae2810cb863806e1bb56c1002941dac076d16e42e41b6706d8c1881e67078c10dc1e615f71254ed43c7c400a9630041c7b6a6071d50a76e994a4143b7a9073a10b81a356670f2065ed3c16068c5b010a96d81b607c1e2d078f9c079901da94345f44ea321072844881db10b643600976300513802a50c0100964360402590cc10097431041ca20689c29504280679c19fb72b865a42b049a4bacbe01cf7739430a04aa7fb54824122d0075423041a35068ac1df30728a1ae5528186a954a050956c72a7b56c14230ca943804b6292e529f5ab001b793fc441dff078c3f658ca4100fdb950658f54ac15a506cbcb078cc1d784235e34b92f0071c03c41da00a5071079a402a50d41079d98f0b9419a00738c1cb5071e5bd2196a4ac107a941a213f423c2be2eb7750e33fa4646330be0e40659c19f95a90770ca643804ff0fec42712beb86d54b057fd54309056880563273eb9fd5b06e9b552c1fd5420904006cc402a58d01062c00258c8c1015e01b22099b8f901e3e064a0057706c841ba0075c81dd3063075a832e1d6010650ec875804321d52012c1e36078d0df129cea4014c84810c8542804fad9898f832148601)) (cond (Nat.blt j 21) 0x46a5dc41a2f06d8c6afb3f6ea815f82a737a66c76a001bef06fcc1e3e4280098657041abc63c060b95841eb907b981da30eda878041bf600dca87041f3a503fb29a010eca63804d843b29920107700a86320402a190817ef067ec1a3f009520304f06ffc4c69ae1528106ce41b37a8cb95a05ef08c77214864136e1e5012901f30ca6ed5b045bc1aa916d6b37e757b4b80002a1d081069dc28493469c1ab50748819eb07cb4e7b907398329cc2013354b74ed5ba5ec17806aa93ec1a367e44b547d574b87d54b042b01b82b8dc41c00528068eae994864106a2b2a365ac15b60eca87804006ef51e81a7007ba001d508410075325046d00329d9410ca74280418b40a87528041d45ec1aa90ca6548041ca5073d41e2d06a801e7b07aa81e66066f81e3d07c801dbb5c1fc1d90c20174b6cbf01d38073e81cbc06fb002ea19c100ba865041cb600a86120402a1888120032e18014a4064e95908b47e52dba851905200865110654b546c1081d6012b001bad07a80d07bd81e23069d818a84a0064d95808a47d4e3c1a744402ea54c163a952a04036ea0c15fb075dc3b61520100da857041a6d00da651041c714bedba521904029948c1074d44ba8d54b05df41b3b3a1fd9520904c948cc4c00079d41eeb00dba85041ac1b6237e067b14d07f47a58ea14a81ba8d95b041a6600fd9550432e55201 (cond (Nat.blt j 22) 0x68ee54a815ae06ac41af31e487c954a04029d0901539071b0bc029c842011b406a917c00070e93e49e81f6707e957e57c41e72067fc19e50639d5954fc5cc7fd5e1ae41b2d5a3235075e818773345aa566ed6fd5b05ca0494007e8da8c1c3e401ab318334b06c947f41b2b07a0b8654804294007b0eca6580438002a19481001f7e101c39078ec50c3b29d6011461f706c941d0007df0019484c1070db729886416285781002a1d481754a62b047c8007ce4cf0329d5201066f818b80ca87580419ef5e1001c2a079d59d01dbb43f0619995791bb06bd060c1820067074b4df41df2401de65e0cb8ed5b05bdc1aed001c2d07dcb29b656c106bbc188ae0de93ec1829069ec29a9b2e568153f3a9070c40070941e704e343a501aef401d64061846d99bd5d01eec07be484c6009542504182806098c9d3dd3e14bc2b96e96f81d274f9078cdbc8a6fc53d076f81ae400d5433043b888ffb50c2410b00ef0b20b1b86ed4b040070801e6b390d4f06ba8b074fc183c1b107ba4329d4a01075b99a4032a1c0107da01a720095213047074800329cc81a7b854a054d01a35068cc6c403661541ba7d95b057f56bcdfd3b06068ef6e3e56c1776070a4006fdc1e62076a0e07d841a6b42c181ae10065425041d35660060c95941d654ea0668018265ac1a31bf1a6ba85219041ab7068946a1a070a81bfc 0x11d9895a40072b01cad56b4c18e9536078801ea8079e41dac07284fd84e59ace981b3ffed650907fb59464183a742a04193a4e7065f81c6a437ed6f54b054d0056677022d0e87a200b8743058a81be3069b41da452977300965030489c1970078e489018ea060ea0ee50a810a832080402a10d01a8cb73a0402a1d041071cf29f552c1001d6c06ddc1a2906284021d0d0163206bc83f488d08489406e106adc19232336f106b85a8dffdb700075a41b74061f81af02252d7840071ec1ee64b00aa06d942981dba077b9afc18b707d881e7607f941ba106abc1c3d5e0479541d74071cc1c6706095b951bc1ae506afdfddff41d640ecb5480403f6d54106ba5006d843f4806bb72e7f56c100cb953041a3d061e7b27f56c1063c0fa7ec96a06a3b25a8147b1e00ffeafcb8a041979001d6b062b81c6a6bc5e106c98a901c3e07795406b916ac7dedf25528150f54afccd55b4a9c1ca0a7ecb6a055272b6c954a041ab7061fe8ed90a813adb86c95b04af69fb21a81473dc8620904007189ad08819c081b60706e432e6a27f0eafdb8a043aa1ce01001c67525076e81c803595081076941a7a34cfc1f2d070a11901b6c5ab069f1aa81f720628018a247b0798403b2e5415e8c96ed5b044069f818ea1fa6b806aa19a9f983a9d0e01a7cb54a0400708c1fab00d9542055e4390f8cbd0ea41ef667c))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x59854a01fbd073b1cf84f81ded182b55068d81a3e066a02a194a01a8ecb6a07aa3f5ac1068d7597f52c1634071f18c81838633001a79063f418ff401b77ca865490403aa19012af20007ed41ce473613607f980194c941078f9cbdca41fb207efc1e3c079d81ee6077d1bfdbc4c84187d341e66639542a041a2e068a003b2d9010ecb6380418780ec6528043ac1b2b0618c8cc6069bc18f5061941b6f3ab2a96770ea652807abf71a81eafd96a07197652c106d9c007bc41cba72c07df81ecb9002e18c816e1eafd98a0419ba63f408c88911c819e8108001cbf07ca818fb078c9b941f41e306f32f507ea01cb77291294f40ee723079a81eba0ea06506ea41dfe7a7a7c854a04390187207fe01b22060e8186022a06506cb8306be01af673673872c3a2061901dd1c06c87d95b040072f01e2f6e207addc80189e90187007fd81b20060e08a039c1dfb063e01eb29f65ac1076b81d7c4f0079981fa2a7c954a057cc1b2c066f01bf6062f018e0065e81ccaf12e1aebabf7228107be019b3239634c86d54b040078a9bedd77f00b9540043f818f207ac4282009af1ab81d01d57bc1b2610183a368222001cb6072d53a81da25ec6c1e286f9063b418f1079981fff5c021d0c011d88dbf81db3210dffb2e56411e4fd9650907f6548641127065860ea54a814ed066901c7043dd96f54b04077c 0x42e194a0153b5f2118a9281e850810c01e36074acb844e6a0f54ac1061f01e39464ba7d52b0419e94a0572677001d345f2069f81895a51c09069c95a159d9c9a841a7a28ba81ebf07fec1ffd770ca8ed6b045f5aacf9c1a75a8fec6a041fe8067981d504201114bd9d818bba3c652a05687197b52c157e00add9c21ee54a81670017a84dc207fd4282606207fcc2820173079fc1ebd078e5dc07c87a4fd57fd881db91fdaadb881a76001d2b5602e107af01ab5064e4192d064ec1bb306ec46a892c7112b91a9972e528100ec8640418c0074a01ab211af01f39064d81bb0064e0626c00db862041bad1c1ff00a0845b94f01fee2bc0fec868040064d4193306ebc34b007b841d64074f01d30103b2a1a01001d2307ad14e0ae419251a207ab81b77064fc1fb7079f81beb1a80a5074b82a00074881cee537079d52d8f0c1aac064c019324610a0f01ba806d9a197252c1061f42d89b40074814d50f12d13ad8f99b41a662b607fa41cf876a16a073b01df9079c41e7307aad7dd7d09b02c42b01a64fec95490599818b1335068c41c31092c50f81a69217b801198c19b0066c95ca1d7252c1fec94190400678ca917ce0f254a81101df563ddc87549058ec0073e14b58d9994ab81fe116207a8c1a3a066b18f18e8a858ec186087c952a041ca34a9965fd4b07b23e5ac1001cf45294a8632) (cond (Nat.blt j 26) 0x11fd074fc1e6a0669cbf01eaa1d8b12f53f61e9952812f5061b9dd81ca8070a83941a340c83208052fc323706df41b7f236ba6ed5b058ac00759d894707b895f0bf41c2f102c44bc1d7a0668d8a0bc9d4f90a08c1f311f71f93200a0b8283b07be01e6e4e0a63d52b05ed888c06237ab7a56e806cac1c292e61f123307be01e682e3064c419612e40a2ac0075915e4be8407afc1c2c6819a007adc1da3074f1eb84b1acc3f58e03a82068f8ba4183e0be2b6069981c24060c13d8de83063e82b018342b00f5001d330758c183106fdc1d2f078f01d74365368379c87d54b04182e4f43744a12730b1067c9a9c1a36074893bc2d0058207bf41d78075b01d390601a57ab001d6057547c541a7e4f406a9962f60a0a538c86f45fb1ddf06a98dc64ee46506cb1b9c1e3d066f8383b952a042f01a2f271637067bc05fc07ba41eef952d41b054a5042815ab001d3b5f95704ef412f8309bc4fbc1ff1441aa17776b36ef5f607fdc7ad1dc1a796796a82f107b982822067bcb394e5a8018e5316b16a9b88d27f281a40074e81d3b5f856f4763c1a781b056e56d6786a716540bc028230a0d06841ead07b958b528de9108d0cc1e39074b8b904f0b88192c0ab078f51a06067b92955dd9f00074e41d385f756e4ed392f15b55b19dda98590f0a08828331a007ab01ee407ce01f2f06a8c036a5c01 (cond (Nat.blt j 27) 0x428a30bf07bf0dacbb59d8197f3677a14fc01d066e02d8585ea0007bd9c7ab7af07be94b42066d419b7070bcda4bac197d3651ac019894ad4a003b21cc1001da51fa49107cd40150808107bf987790cb6528041fb173607bc5e98286b0a1f02e028690a1d81ef522325585ee9c841ea563d06ba81978066c36ebe62c166f07aa0707096d97652c142a63a842a076e10824165cb84a042dc18f5ecfdb6a054880075f07c49201f2607bb9053a079f81ef60a19028750b1ba8d96b05be4021950c1dba854904196c36636707e9dcb07e5ec18cc19a607080196e66607ce02f81ee777cbafd98a0434fd4faecfba6a041b42c00281fa40639418ed72b06c4264f8018c890a0f4286e1bb07b9c1eff0769c1d6843d53307f9cbf81e772fc065980075cc1d741e9201fa272707b89ddc19af5a807b985f81eb210306eac19f90f713b076981d6706ee41931064b41e3e62edbaf95b05ea92ac0066b467790c2ecbf04e41da40019ac15de03a1d0e0107b81e8ded4032e1c012f306ea019f47e206eca1f2d5281063bc0075b01d6d62a066a16841ef707bf42833322062301ee7070d090b61342fd07cd81d60627087887c4bc5a958b41e6f7ac064e01962064f89d56acbd47807ac1eff067f15a96a4ba93bd6b09d0ff5cd86a118518c0075ac18428272c1ee65a0321070cc80b513307cd47ec1d7e 0x10a4a9be41c32016078b81cbb067c41b6d079e01e220a3f41c270658529cb077d01f7f077e941ae076ec02e9d8414697f6753b92b043b2dd601012067b41b69076ac44fe0718c1f3a078a81cb7079d01dfe0a3e41c23064f528c70a1901c390086545041b72865d94b041b6f071fc1ef607bd1fdc73f30f5065cc187f001dac3c28e40789c1cb4067a81b66079c41dfb0a3d81c20064e928040065321041dec3e006cfcac4b06db483b5dc865290440b201cd9cb41d71075bc28b9061de96e10e8100a077881df60679428f106fec19337bd32307cc81b3f064d51edd9c1de807dcc1dee206881b61076bc28af43e06dad6803a994e010ec653805bec3c43cc1d6b007076901df30678828ee06fe0193207794ee41b382aa4787e607dc01deb145fc1b3e074981dac076fc1dff18ef1c837218ca41a5b863a05c881b643ac439004077c019bf0a3ac1bf5064bd1d5f8c1de207db41de8a65b92b045ec1b3a072a01da8076ecaa01c2a06d8a9ee196813a94366fb0018c307da81ded077941db90769838d4845d819a4064d81f29070b0dc0032e5141001efb0617b07b407ad41fbb0a1cc28a007cddd8030708019ae6686677e40838c3d9c174076801ab04e57f2203e94b8006b9c1ae94e47f1001dab7c1fb973e07bf4881807c9577f41c1dbf103081c324e2066e1fb99f59f9d813f40782872))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x1077901b62068914dc1c7e0ec8638043dc0077981a41de2077b81e21078b41e35079841cee06e801a2407aac1e6b0a4c01c7e070e819c1972065d01e274ba3fb7913c1a2aa85b94b04706e9cfbc500a86550402619441681ba7fd9652905d5311261a713333e003281f6c301e3c073a419ff06dec1ea6078c0292b070d4196f4b564776f5bc0b86538041cb006c801a22001dbf281e3a0739c19fd06de41ea4078b82929070cc196d4b35c1e203f406dcc1fbf067bc1de7060e41dbb73a2e5314b80361ccc13e2071c8035d4c410a4cd1814f590a81001dbb077ac3077d8186f4331028f37376f1181e360738c19f906dd41ea0078a82925070bc19694af4c1dfc3f0076dc1ee406df418f54a366d072acfc9d6190a8106be80076e5c0828f1101e28067dc2923070b41967077e8fb81b6d4ad067a41b73073841db5077d01ee21b973143d3bd061b5cb94a1cd4afcfc418f33f2072a57c019fb06be40076e1b0c1e27067d82922070b01966077e4fb52b01b72078f419e8073801db407b842932072c86e1cc01c3243c3bcb8c965a05cb1498f8cf948840641e25067d02920070a819644aa0799dfe020a4c01cb8071806bc00789019f30a3fc1c290658d2a5fdc1e30072f41b6f079e8d07ed41db1077c01ebe0a3b4a524071a475dcc433bf06ddc50ed87580450649818a87f83ba63f729 (cond (Nat.blt j 30) 0x1078d018a60a2fde919c0fc829a80a699b701fe5627073f120a0ec1b76081df27a206ed1e9d376e074c9ee400a2a02b91075d4283a06a7a30a69c1fe4064079e819828f90a4b58641bb9119bda9028be078cc18a50789c1ea60a4e5c7500779c506c8c5b1df8379f7b05ed7afec8fd6b05ee17bc00a2902b028a63c283858025d89c10a2ede80dd97210905a801de34ab266079d8025948c106ea829a20b9541804026151c1073901ba606eb81e2c061f9f1ed7280a3c01e20078fc1ff234f3a00ea72180478003fae901a7b842a055f82a188601eb8fd4b072e7f52c10eb8638046ec1b7d001e24061d81e6b079dddc9ca41ba445ddc1bf80c406ab9ea4007e0788c18755828e97730a5dc1fb45f6070e5c91de81cbf073ac297563f28f84b6828ae1e46ff077dc1e6a079d95a85b16f4ddd2068cc711dc5ca01a3541dd81bf7009753505d4e50ac106aade98007b06e899c4547c076d029d88601ec9fd4b046c800780799100a38c28f70096525040258c84106e85dac296d63765d542a04ee0036551c10a5b41faa5ec073841df9061ac1c2f6fa770072d50077b55816cdbd46e8588db480a3fc02e50c010ecb438041a27079a8032e504187c942a0696e50a8173f6f90076212051bc0077c81864079941ca0076c018ec7606f7675471a5b642a046a83f41beb76406aadcaddd8006b0c28b4 0x5be819a2078f95a41974065d9f8c29e000a54340574eb7eb31d4e58ac107bc58d82a5d0a0106cec1daf076a41dab5b4627001e64079d01cfa079b19063d81fc29320a59818be079801ebf4463b47f17ed0669819a451f9090df99db5bd9f8c1cf85b36260659b721d064106c941b657e4001e62079a97063d043b207d0a4c029647ef7eb0669121c1ebd06689f88f062f01e3e075c81b68077c01b207e1c87d64b0588d6c3f6584241073d01ae807eb40079bc1e3f07a30283f475079e94063cc1e67063c5de018b9078ec57e11ded01d79075bcd7bb875d64b04196c7b939ee25d4c864100dcb85041ee7070b01c2a5fe5ab001e6b073c41e764018ef7710760798c18b5078ddbb41c79074ac1cef0065431056a5ed97f05b8193c7b577c001e6907d8819f307984e063ac1d018b3078d54e829b1072dd0f41cb35a85fb87c965a061f25928137f6e1069f429a714196585c964a04607ad41b60dc8721905d8402428bf472078f018e6062b81eaf07cf41c2806ed81b7e43b2ae7af37c069e81af00a8543804600a75210489c1caa0ddd1eb01d227a706581cf83b2e160106cec0079801b7a078e018aa150dcaa81eab0a2ed1b9eac1c2437806bb0373d527641a041a828fd0a4c5ef1ee01aed065bdeb9ebc1925070bc1db506cc5ec5ec0000a5424041939073f5dbc195ee81c2f06bbc00af)) (cond (Nat.blt j 32) 0x1063f01e7e5c37f7076f01c1ff82075c81824066c019bc076c81c9ff419c2a9ff1807cb59071c17c4007ac41ebc076064d5ee8509fd81dbb7fd7b74b206e0bc079f58f8a5b06635f001906ae046ae06d07aec1d419340a4a42ec1e7c07ea41a3a2724a4009642104025508415ed6ad6601c007207a9418f70c20779c1be74a406dcc1b757f87270608419737bf079a4007ab0207adc1c419307b5079c1aac1ea4064b9eb829fc542dc296a0a5f90075b1ff4963e141820301b3e077e005029a90700b60a5a4297d079dc1eea07bd819bb060801c39060c0032e50c10ec9658041e350a4001ea8079e02cc29660a5e81b429234b6070d029614429a60a90aa074981eb3064b1ec5eb81ea0063c827f31b04e04ad07ae40079ddd4ed0ac17b80e706ef01bb86c28e90ecb86804007a903dc29f4341e7c06906499eb41e687a607abc19286a321fd41ef907ff42bc29620a5d818ee079c01eef3f65e306dfbf65042415a1a5b873a05af8c85902c17f54e9181aab0a8531805fadd4e506c1537641a041ef906ec80079f41e6d079f01ef20a5ec1e750639c1e6907ba0292762a7ef065ec19a77f2078e41e3707995d7e87f14a14e50ac1074c85d64b043b214e0107bd56e765fd92c1076b4506cfc0079e01e68079dc1ea37418fc079c018fa7a10a3063881e6407b8c5078f01e2e0a681de99dc1fb5 (cond (Nat.blt j 33) 0x10a8bc1deb07a941d35060b1ff00443c4467843863800cb8330402e1cc014fa063e01ffb07cbc1bbe0630a3cc1eb06230a2d13a81f6507fb429a20a6d81cbc066a01d685fb060e0183443444188007acc4d81ebb064b43b89f0e0638dedc1f22063e41e1f0a49818f74f92818e942f22b077bc1c7b070c41beb06cce196e4ac1069d8186114183d00b8643041bef4ef653b92b04183d079d01b7c065b03b2d0a01001eae07ad819280e97e82418f4073682921063c83b2dd20107bf09d9ec440638d0a48941c7506c95fa01de907df81ce9643b90b0418a00ecb64804007aa85063c01bd60a3f418ee0fb57e07dec1ef94b41027ac73506cf81e78073f818370fa001ea91018ef06e57d0c1ff207ce8282007be019ab066b41d3f077ec1ae15f00b3060d9886502c100207de01fe00e20a5d429a907bd909c1dbb0728dea419ab001ea607ad838429740a6a01eae064801ea207c841ec19387c282f281cc53f6060cc182f0679819e8060981d81ac4060a1ebc1825097d59a01901bec06ea01b680609c05b35b406e84c990428106fa1207ee41b36001ea307ac81eab078064d423f30be0a5c429a51c1830060b019e507306807bf819e30608c1c018fd079fc1db3076c41ba9078c41b6173c0608818d9957c9b06407ee01b29001eb207a88606f07c9db07af41dc193607aa819347bb 0x1073e8500cb852041c2f301bab060c818340c3fb216016b9070d14a81fab1007f306c070bc32e14e010a9f0307ea418ea853962b05dc949ddcdad818fd5e74800697f0070c1ad435e6441aa4063f260b586c17bb032bae16811818fb73801fb01946842a76075f0029d89012f20a5d829ae402974527072fd1941b630eb7300a0f108818e10a4b8292c073c41c2b075d41c25061a829d842016afa5b872a041827060a029e10a0896ff2bb61681cae975a05cc818f7caed65a05cc3f5948641063a4007c95d07af15e82c41fa16e60a97418042c42a6706fac1ead078fc1e3d062e432e1ca0101aa3c872a068f258a815752e6075a76e1c8641062d0fd405829680a68002a195810a8c82a66075b029654f8072c10d81b340bc72100a76220402a1898107fb42a32073e15ec2835074b02a200a5ffa594ca41077b5b981879f9653290418370a48c1e7e07ae029290648818b6062e0294c4201060f82a084201062b1ec01fa30eca53804fb0192f0638c28787b400b8211046063ca9721928175c864a042950820100c864405af86079a97999e56991811841920008063e5ea418e76733e7fecb21904193606498032e494107cf81a6f85cb64a04007e801b39753b91b068f210a8107d895fd0fd9c8007f8c1f210f5541fab219f18f10f061d48018fe1291429d906010b76438042dd90a01)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x10f400cb8320418a00fb1ab073b0287b065ac4bc1923074903d436fb004f1b90013b7a7004e819b7004e41826004e01935004dc19f60018bded5f64b040134066900133cb6ed4b04013106aa8026cb65d42b04026a0618002694be009a01c210099d94ae46c10099594a506c10098c182c0018ad0739c01257260098018abfed652904023e47f008f76e194a41008ec1d640018a5fed64290400628ffb58ca410018a1fed53290400f853800187e061a00061f5ffc0061f15a0023006494022f078d80061e41e37003c7fb2e4241001876060d00061d7fb54c241001873060900061cbfb4842410089659484241001fac0eda75804007eb818b7001fac7e5001fac062c8007ea81834001faa063f0007ea04d4007e9003b72801001f765ab001ca500dc98004007e8d4f0007df803b69501001ca000c985204007df802a59581001f7c00a965404007de802a594810029e353d001f7400da94704007dd9ad800a6fc026191c10029bf009764704007dbc02a5c881001f6e47800780fa801bf00a65210401bd167006f04d001bb00965210401b900865230401b700654260401b500654210401b300653240401b11a4006c0019485c1006b8cac07f807107eac2aa2076a029a1534073b11c81b700ca54380429a20a6e9c0f775e342a73075f45e41fb050187e2fe062301c3368036e1c41 (cond (Nat.blt j 36) 0x10a8ac1ead0a498292006ce41b65061f98cc285c7a8081ae77ee0a3066940737182b7e114dc182657706d981a280a2ddccf6e9c864183ca72a0400a3f02ba507f0ae07cac4d0206fe4806d8c1ce70a2d018e20029251224b6071c0853172f0689000a3e8321d0a010087422052801a210085426041b2e72b08521080428ae07906cf42a1ff421d50e0107c901bf212d0a3fe0f294a814af001d2c0acd86142b660ade81ff007fb028f90a3dc28f36a60e906ff81c201200b70a506ae029350a5843fc1ff606cb81b300ace9ef03e8193456906ad02826062dc1cf80aa0c2aa550036550c10029fc6f97b91bb063cc28ab7a51b8e97f64b04c127778002b3a0ace02b28062b419a2066adfdc18ae1b807fb01b3606cd01b2a06ce028a70a2842875069e018b3181cf43018a852306ca000acc42aae0aab02a760a9d04c020ace419aa064bc182c07fac506cac1b372c287e52206c9c1f650629c1cf3002a750ad881e2800a76320402a18d81064881e3a5ba0aaac4b58902a710acf82b72079e02b2e060b41dbc0a4e55881c601e812c0a2c428ab078e01b2606ca03c83c42ab43a60d3fc808196f0fd001f6307f941cef06bbc18a30188888028a30a8ada0adc01e76060ac29370aac88b42a710aaa44ac2a6f076e95801c3e1e606c98287906c903c04b04b41d2206c881f60077aa1ee50a81 0x4197a065fee175d2c11680118c1cb90ca5428041ba200ca75404006c0aeb02be007aa02b7c0a3b419c19bd5c28ab3c296d0a2fc1c221ea061b01f20281ea606ac0707af01eba06af81abc4600a7ccaec5068b9294196b46e0ca865805ca81cab06096ea188641069d81a722a27ac06fab1faa16817fb001aba0a28c2ba80aef01ea47e74b872506ad9fec1c640ec8648059f0006aa81a78073282ba60aee81bf206fc01bee0a4bc196542b5be068a10a9f97f6d886413b7a3cb62a042963001eb90a39029360a4c01b6906dac18ae6630ca8748042c01ac1a247220818390b20a7a42bb800506d94292e0a2801ebb06bcc1aef5a50728c8ac1f3706dac8a0029508810a2f44dc029d0981169068d400a2fd92402ea1c010a1f019ae0a8e41d630adb5d702b7d0aec41eb70a8a53a81828063c01def079dc193c0a4c01b6306d8419ff066e018e30eca748042ba8dca7219045a002a1c981070b14ea1ca8116e0a680297416f07b941b610658019620a906bac1ae757d071ec2950c201222437610a041b6113012d12f13112e63706000187f0ad996542b760aea81aac0a5842836070b03ec6d01836076e01eec07aa01bfc06ff8292107856a101e704fb0a38c1a6a0608653a1ce810a3e028ba070841834060bcbcd7b0be003a5514107cc82ab1774001aa90a0cc293e070a4183307a9428b2)) (cond (Nat.blt j 38) 0x41baf66807edc1a757e7061f3fa5842411ae074a1d0a8841bb2002be90aff41ee50aee42a42a110a3984c0a0ab902a3a0a7f029760b606aec1aeb0aa942cd7ec89c1ee10ed8648056a5bd4196f0cb8648041f3b7366ef079941f670ea77007af5de43a9d0a01a7cb64a04206bec1c6b0a2941ef70028b50a38d1e01ce42bc0c20608d3d01ca04f3002abe069952f19336011d82bb60aaf5d85cfc1aaa069901c2260183433506ab828b569dcc31d50e0100807af82bb007ae8406ec020a40c19f10029720a95a067d06ed59bd8c8007ae0206eb81eb20a5c4607e0aef82bf20aeb81e34076a01ef606dc01965065f829c1f620a6b42a41ba2062c58ec2b607a373e001eb70a5c050aeb41f41f02bbd0b87438042e1d0a016e80af9c2a710a507bbc1af10aaa01e6b076941c6d06307f0b90a40a6d819ec06e8c5f419a33419a40acf42a340eb73b00a4302041b2877f46c0643419a817d062bc00aea41e41e0e0aad01fbf07acc1b7f0c1d01d6b0a6d94e1d0a8100c076842ab207ac4296a0a006df42aa40b5078b41e670ff0a9d42ba70770760aedc2beb067a018828b6065d819f2063f42be307badf0a6c81b7f2437370ace46881c2d07bb418e20e5069b45b83fb2120112323d07cb9606d0e606e0002a1c9011a90afa03e403b2a1417784650b30e11ad1898f2a3596c106f8909d84281 (cond (Nat.blt j 39) 0x41d6b074d41eb1006210304018c40410a5881aa306180a1a42eb07f8460b95fc0053216061654ca811f30096537041a6306bc819a6181b3006cba972e4e81061ec19bb0c1bbd061c01eb300b07f802ba45780668c2ba60aee97f44b44b01af006ba019a40699dbcc406cb81b2c061e819ba07b801bbc0a1a01eb2235061bc1a380feca58069721ce810071257790619d8a80181ea60a4d41d6007ef02ba20aed828f70a5ac296506d981b6a07ac01fa4068f41a2f06ee01bf6067d98900146065b83b590e010abb400c5b80085bc0084d80281fb607f88297f0c28f1082f019795fa06ee01a2d075b01d680b0a84884c41b6007fa09f0008907ef41ea106e8c1d6b068b00202be207f80297d068d41fbe0a5ec1fba0a2902bf00b0902b2306c981be00aa98292f0a2c1bf41bf60f207e13f182a04804bc1fe60a954380420acb82f42ac0182b2106c9028ae07ef8297b0a2882be0068cc292d06fd02bee0b0881bbe0aa91bec1f040a60fe12d07f901b600a706f882933065841d68130075982aa60a6841fb87a30aec01a24064f81db00c18230b726b262752961b0429340040abfc1b220a2b01fbc0a5e428a00aef81a310a4ac1bf20afb02c2006ef02aa26f907a00853260428c3ec4a81fe106cf42901bbf0a4c0193e075944b41fb50a5f01d6306180197a060b02a5e801a21064ec1dad 0x1182bff067fc1c77071d4806b8c297e062801c3f06dc41ab212e06ccd1cd9e4bec29727bfa5cb63a045cc4fd8ee50a810779c28e1a7cb42a044c4006c0670076434042bfa10c0accc4f05905c41a6916206f88193c00d9633045b418e8074d419e206eb41a72068e419a606a901c39066902978069aae1f50ac10019c18c9077fc48c2b34078fc1fe50c4904e45b81a6606e8c5ac7071b41a370b87218041aa106684006306506606112107ab419f70a8982b3207f8c7802af7078844801e3d067d41dfd0b87318040366114113a14dcc2e190e0173d07bd8286a0b8753804a88c5d90281068c08981a7b27d065ec28b40adb41a61601c66164122068fc186b7f7061a406df0c3ec2b2c078dc1fbd076bc4f81ef30fc0b8642804071975e07fcc2bb90afb41ff7069a92d019ee067bc2bb70a4b819b65ab2c6069d18842a28141b7d06e841a66069958ec1c2d0a5b05d81e33db87419041dacdc86419041eed13a7f8069a81a740f6077acf9d3069a697258e81001fef0aed42be9069c04ed8e98986e00641fee0aec969819b10aed070a7f42be862b0ac9429ff06bf81af606ab258c84241665066c41a70061a0306ce41ee1441be9864b91b041da60161e806794283f06f9c019040010a1c80501fe90aeb568419ac0aebc19e500a76300429f70af8989419fa0076302052a019e20a1b41eb3))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x41a63065bc1965202b6306adc6806d41b7706dd41837081ff907cec1f3d075fc1bb7062a800a68c27ff06dc01da2529001b751701b40a6896f01ac3e4b06c954e436bb0638803faa141341bb20aa17b001ce9075a41fb1a6cb94a0407e2075d418f907fcc006fc01ba2db87529046b41aaf002ac2a88069e88941da82c1ab707ff1cf41a3a0640a5ec29790688dea05fc036e194107bc41d75075e42c7f07fbdecda98a9dfd8036504c10a3f01fea06b883c03aa1960106b906c41963cafd98a052941afa771564169060843fae1e01074cc1a386afa7cb65a041b6806ab9fb40741941abe082972067f01d6f075cc28f77ad0028c306abc1ff40b0e9edc2c38081ca0063b81ef60028801d90c8106ab41881abb0b2b828e00076416041ab1276544f560b0bc1a2f533354bc6b8c00762100419b9da72109042c2700a8736041a321428e6102b6906ce81b6006bc01ab57f00eca72806192e42c17ea06df05fc007907a0a1fdeac1abc060d42aa00738c1804d02a34071150941ab2001e01e487aad96fd4b042a7e0738c1ce1132a5cb73a042a3106edb86409050841aae001d41d149068c3aa1d601527241afd541aae06a9419b00688c1a74145dc28bd0c19b30a39c4ac4d41b750fca758053f96fc1aea62f002b3e06d9c1b3506b95f953f539df841b7300fdb45045d42aa3077a80070 (cond (Nat.blt j 42) 0x11bf0a0ec29e677157b26e1cefc48428751f80cb8628041d41b210a199e9c2d8b1c50c19b006cbc1af876406b901829061e01874061ddd72a0a810a6e1e8000f00ac0699c6f029f10a78c29680a5982964079c86481c621c292a00ba847041839077e56f01d29064d400f10ee0aa4c1a651ba0a0d829e106a81db15d89a4021509013b9183b2a16010b3983e8286e1f10a7b41bc1afb0a1802c040a59029620a58029320cb842804ddb8f94b041cf8060d019305b7001b2606bbc1abb06080186b061a800e80a4343d8286a265068fc6d028300c2b044a009247f28fd0296007cf01b25003a839c28cc00cb8620403b2a04147d4a000eca83043c828660a6dc02ea18c14b70ea6428048fc1a747600a69c1a391ae0a78c2985fc7882826ca8d94b0729b652c10ea8428055a82cbd0a0b42937a82b91b050881afb653a82b04fa400be0bf0a6bd7a470a0f8283c066b0283806bdc02190c8117c0a08d9901b7b0cb6438041b720fea878043aa10e01077996f0182aa8cb94a046dc00b90b80b6641ae50a0a88cd606aa01ae13c4b81bfc3051e5007521205ef41ab887b642a0420b2b81ffc0a4a828fa6b8067d81c36074073c81cf00699d4b41b2a06dd018e706bcd32b5001da117f062a85b41a6652c06bc81b7306ed45f45dc6e400b5541ae10a099206a901abd2c806fe08a44a9d9c31d90e01 0x10a5e01f7c0a5c82ce406cf039d88601a5cb43a05db2d0a810a9b8186b0ff06def2bb61e81402a71061b880a7ac02c2c710bf0e706d8020a1ac4072dc1c7f0a7d02af6060bc1f77069e80082a630e606cfc1df01ee063e55ec1b6106f8801230e5067f81b3e241efb0a8d81fb90bd0a7d01a63081def077a4d981ab506ad01a7c066fc1b7707be41cb5064d02abe061fc1d6d1e5068c889c8b47ac8d81c63068bc1af1003901b3d202c6e0b1c80219504107be42c6f0bb0a7c828670a19419a00a18c1cb3061b8fac1cb12256b407dc5ee46ee9db252c1a76b94b04186e0a7901b731670ca8538048841f7006c882b6b0abc54e084281c76ed4b05ea4187c2800fc0fb0b50bd0a7b01aab07c06906ca0286d7ae781a7012721ddc1c212621fe1f21e50a1ec1b710a1849d83068ec196d0a5bc19b706cd81aff76b06bac1830063a06d4187e061a829e07a106dbdea01865271fae1a81061e800fa0b3701a6e1e30a0fc49428791f01fc06aa5dd41e81b260a1ac19c2ec1bbb1423c4003d8296e0a5b01c6c0ca8428041daf06dac1928003dc206406ee01aa606ee82c19069ac780283c1220a1d87b47e5dc830a7d41dc1b230a1a1ea42e029e7066c81b3106be9d981ae6060ac187a061d81879060f42ab70a6ec28627a3076b84071a81b6a0a0e018651b1003d818c1bb706a941bb90af601a6a)) (cond (Nat.blt j 44) 0x106aa8b9e53550a81067a018f026d7e301516850d0a2c01d280b580286c067e41b380a9fc28e60679401674cc068d452ac0aa91cb4ae02067e01b370a9f81a7b00598b4c588d10aac2aa372c068d0b841e64072b07c42aa52792e76f40b489aec2b3f0a29052e3078c89e01a6f063b418fc7e026e26a00d65330403b5950126326b264069801823069841be2077b01a3b068fc1a3c2330058c4fd0201a312be00d654104afcb902ca32b72b8064dde84fe019f40aebc18e90b1cc9fdef09a8036545417a726500da533040364844126000ed525042b2b269ba5d42b041af80060a7b80142a6c0040abdc00c2be10020af880101c3f0030b0e40082c3a003d83b9a408078807f96ac1ae906ab41aea07ca82aef075f840818660a9cc1bf2064a41b71007641f2b0a99833760ed077fc1aac077e42a243f706cd01fc1c73071dcdc81b3c537621a0400f3141dfd06b981ae75c3ac1aaa07c9c2aec075ec2a6006b8c1f2906b881ba5065881ce3077dc2ce3341a6e06d8c1d2110ce0fa41c33fca7649048847c803fb298123373906dc81bf30140e8081dfa06a9c1ce007c901f2606afc1ba20a4b8292c070c8197e127065cc498012b4c2c770e72429a306100b8741041f240aee82c780ee0a7f428720a680297e072f87c41cae072981caa0a7ec2afd0a9d4183600db84504182ddb652c1069fd7 (cond (Nat.blt j 45) 0x42d3807fa01d7c06bf42d3a06bfc1be16fa06f9429fa0a7f829f4078b01e602f426c767072b81c74067e801a907306e076581bcf20ab41ae900ba876041fe80b29402a1ccc16f7085bc1ae406f8829fb0a7c42d6306b98bc49a5d901cab071c419f7006981c81ac1b13102d3814aa81ae60abac9a0bc02075f81ae506ef42d6206f8429fa00698b486941b81a81c42ae8066e02aeadba7639041b3bdba7629042d3506adc1ae306b801ae507bcceb41bb2188f81f33066a87065c5fc8017e06f20d0683c6881ac19c1b8af8036991c10b1e0035d91c106b80036908c1076a499c1dff0ab902ae20b4c419b206f881d79075dc2ab606af01ae106acc1eef3a906ebbfa59064123907cb819a5dba741904196b7ec0030b0800101941afc00306400eba8404014406aa00102bb40030b4b00082d3d005d018191c2bab078e81a6238af01a300a790206d901a7806aa02aab005cd806016f182baa2bb078e4d068bc29e306984bb922f7079c4bc01e3f2a5063e82ca42b026f7ed00d95330532760acfd62e42e50aabc19ac238088e8a941cb8387f41a6a3c1928069a49e41a6e06fc000ace08c002594c410cb65380404d916f16e6cbbc1fbc06c942d660a2d8025909c10a1c41d2d2e40779402a549412350ba143070c81c2c4bc06b9819fa0a2f9ed403fa61010668c28ab0b1e87a8016a5c28e8 0x401020b0c40103809dbaf94b0400c607dd400900a9a80082901c320027c906db400c2e8286f0020b90a7880096105067a80082fc1e6a0060b60a3d40181e44067b00141ced0040aecc0107b84ec0142de6005602c01a2a004441d6c0030b0800082c2d0030800ab1c2b170a5f81f2606c942872001c890ab142c82a9a70864b32d77b070803a1486010a8d02a3885a942a0616e50a81079901e620a7901fac3e977e0729019b9073993f0acc1a220040abc00101b43a14ca01006541cb40074403a1d5010053c1b310047d2d400c285db000c2d680030620a406cac00828c1da800407a07fcc011f1b575a643a040102d600040aba00182b730050aec00141cc1e81a2b004071cc00c2bb10020b28001aa1a6541bd40750725c1dd02e606ba8a24ab820aea42b6b0ab84be41da4))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001f002e1d941001e802e1d8c1001e002e1d841001d802a1d8c1001d002a1d841001c81e40261d941001c01dc0261d8c10019c032e950101200ed95504007100987570400fd00b96560400fb00b965204007200b765204007000a765404006e00a765204006c009765004000000cf0403b65141001800261d1c101e00987450400ea00b96420404c021d91c101100876430407401d9518101b00765440406401d9508100000017c100cba340400bb00b96360400b900b9632040000000f04021d8dc100d00765360402c01d94c8100000007c100987270400ad00b96260400ab00b9622040000002f0401d94981002c80350c941002c00290c941002b80290c8c1002b00250c941002a80250c841002a00210c9410029801d0c941002900190c941002880150c941002800150c8c1001f80150c841001c002e58481001ac0250c541001a40250c4c10019c0190c541001940190c4410018c0150c441001ac03508541001a4025085410019c025084c100194025084410018c0210854100184021084c101f0074213040740190854101b0064213040640190844101700542130405401508441016007321204050018c8481012006321004040014c848100e2c010c84010000002bc100b96020402c010c81c10040042105040000009f04010840c100000037c10032102040000007f0400001bc1 0x10079029d94a01006b432e90a01007801d950a01009c83b6d86010069c32e986010069432e94601006e031d94601006d829d94601006d01d950601005f432e8c601006c01d94c601005e432e88601006b01d948601008ec32cc8601008e43a8c8601008dc2e4c8601008d42a4c8601008cc2e0c8601008c42a0c8601008bc2dcc8601008b429cc8601008ac21cc8601008a4298c86010089c1d8c860100894314c86010088c2d4c860100884294c8601007fc214c8601007f41d4c8601007ec194c8601007bc32e58201007e83b6d42010059029d94201005881d950201004ac32e8c201004f81d94c201004f01d948201004e81d944201007a42cc842010079c28c842010079424c842010078c20c84201007841cc84201006fc18c84201006f414c8420101d00fedc40401bc00fedb40401ba00edba40400ef00fcba40400ed00dcba00400b800fed950400b64403b725010021000b31af00edb940400b100edb910402803b72101006a403b6e101002f8032ea10100180032e610100000013c100edc740401a000edb740400b500cba740400b300cba720405c02ea5cc1005e003b6d881002b4032e9901001e003b659410059403ae58010058c036e580100584032e5901004fc02ea58c101700f98650405403a6194101313900b98650404c4dc02e5d941002800321d941001f80321d8c1) (cond (Nat.blt j 3) 0x400c8e00089940000003f04b9432ea620100eb03fb6de01008a43b729e0100ea03b6e9e0100af43f2e9e0100aec3b2e9e01008843b721e0100e803b6e1e0100ad432ea1e0100df03fb6da0100de83b6e9a0100de03b6e1a0100ab432ea1a01007cc3fb7160100dc83fb6d601007bc3b72960100db83b6e960100a8c3f2e960100a843b2e96010079c3b72160100d983b6e1601009ec32ea1601007843b71d60100d803b6dd601009d432e9d60100cf03b6d9601009c432e9960100cac32e5960100a883b1d960100a8036dd9601009f832dd9601009f0329d9601009e82e9d960100cb03fb6d20100ca83b6e9201008fc3f2e920100c983b6e120100c903b6dd201008e432e9d20100c803b6d9201008d432e9920100bbc32e5920100be83b6d5201008bc32e9520100ba42e5952010098031d95201008f82dd95201008f029d9520100bb83fb6ce01005ac3b728e0100ba83b6e8e01007fc3f2e8e01007f43b2e8e010058c3b720e0100b883b6e0e01007dc32ea0e01004f43b71ce0100af03b6dce01007c432e9ce01004dc3b718e0100ad83b6d8e01007ac32e98e0100ac83b6d4e010079c32e94e01007e831d94e01007e02dd94e01007d829d94e01006fc32e90e01007c81d950e01006ec32e9ca0100a883b6d8a01006dc32e98a01006d432e94a01007a031d94a01007982dd94a01 (cond (Nat.blt j 4) 0x1013876d908641012ffe5908641012f765908641012eceba61908641012e7b5508641012df6d508641012d6e9508641012cfe5508641012c661508641012be5d508641012b799508641012ae59508641003c7f72e4241003effb6a4241003f7f6ea424100eb7fb65824100dd8eafb65d824100f8fb61d824100f876e1d824100e97fb6542410038772e54241003bf6ea5424100dffb659424100df7fb650241003a76ea5024100de7b659024100ec4ee261d9024100cfa6195024100386ea50c241002ff6ea4824100dbfb658824100db7b654824100cd26194824100eaa61d0824100d9ffb6442410028f72e44241002c76ea4424100d87b658424100de4e8261d8424100cf7b654424100cefb650424100c8a6190424100cdfb648424100a8f6e48424100dd261c8424100bea6188424101097f90842410108fb5084241010877108424100fff6d08424100ff6e908424100fefe508424100fe7a508424100fdee108424100fd66108424100fce5d08424100fc7d908424100fbf9908424100fb69908424100fae5908424100fa7d508424100f9f9508424100f975508424100f8e5508424100f8595084241009903fb72a0100f8c3fb6ea0100be03fb2ea0100bd88f83b72ea01008f03fb7220100eec3fb6e20100ee43b6ea20100bb83f2ea20100722600eba9104014894036ea441 0x48f7f72e56410099ffb6a5641009a7f6ea5641008df72e1d641013dffb659641008cff72e5241008f7fb6a5241008fff6ea5241013bffb659241012e13b7b65d924101497b61d92410148f6e1d92410139ffb6552410088f72e55241008c76ea55241007ff72d95241012ffb6595241012f7fb654e41012effb658a41012e7fb654a41012dffb64ca41007cf72e4ca41008876ea4ca41013cbe61cca41012bfb658ca410139d3ba61d8ca41013b261d4ca41011ca6194ca41007d7f6ea464101297fb658641012f7b61d8641012ef6e1d8641011fffb654641006ef72e54641011efb6594641011e7fb650641006d772e506410078f6ea50641011cfb6590641012ad2ca61d90641010e261950641011b7fb64c641011afb658c6410128d2aa61d8c641012a261d4c641010ba6194c641014bffb50c641014b5187b650c641014ac6b6ea50c641014a51fa61d0c6410149f6d90c64101497e590c6410148fa590c64101484ffa6190c641013fe5950c641010c7fb64864100df3fae48641005af72e48641005e76ea486410059f72d886410109fb6588641010fd19a61d886410108fb65486410118a61d4864100fa261948641013cffb508641013c76e908641013bffa508641013b4fdfb6508641013acd8f6e508641013a4586ea5086410139f6e108641013950c261d086410138ff9908641))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x40674875962b040672873962b04072a743962b04066e873952b0405f4863952b04066366a876942b040668875942b0405ee865942b040664873942b0405ea863942b0406fa543762b0406656f8437652a040339cb6d91b0406efa42d91b0406ed842d91b0406eb742d91b0406e9642d91b0406e7842b91b0406e5742b91b0406e3642b91b0406e1542b91b0406b8a4b961a0406bd742a91b0403326bb42a961a0406bc75a321a0406ba65a321a040620874961b0406a9743961b0405fc872961b0406af842961b0405f8874951b04057e864951b04067f643951b0405f2872951b040578862951b0406a3642951b0405e55ec876941b0405ea872941b040570862941b04067b642921b04067c5e4879321a04067a659321a040678658321a040669543761b040671542761b0405e166f427651a04066d427641a04066b421b90b04066253b960a040667421a90b0402bc21a960a040536865960b0405ac874960b04063f421960b04063d421950b04057f5a6876940b04052c865940b0405a2873940b040528862940b04057e875910b04057c873910b040522862910b04062d421860b04062b421760b04057b217650a040627421650b040625421620b0404f852dfed9769040565fed8769040563267dcb8769040561dca876904053ffba876904053ddba876904053b562521ed98769040 (cond (Nat.blt j 7) 0x4076bed9fa4b0404a7dcbf94b040767ed9f64b040765ed9f54b040763d96ed4b040761d97e64b04073fd96e64b04073dd96e54b040060dd28ea7b6d281011df2e3652c1011d72df652c1011cf2db652c101db61db652c1011bf2d7652c1011b72e7552c1011eeea7552c1008aeeb66128101d8e1dae52c101afa96e6128101fd2a2e5928101fca9ee5928101fc21ee5928101fba96e5928101fb216e5928101fa9d6e5928101cce1daa52c10119996a612810118a1ea5928101181d6a5928101cca1d6592c1010b72e750ec101c82172e8e8101bf9d72e8e8101ee29ee58e8101eda96e58e8101ed1d6e58e8101bf61daa4ec1010ba1ea58e81010b216a58e81010a9d6a58e8101bd5bf21da50ec101bea1d650ec101adf65b90ac100fcf2cf64ac101eb990f64ac101eb150f64ac100ff6ea750ac100faf2db50ac100fa72cf50ac101af20f2e8a8101ae9cf2e8a8101afe1dae4ac101dfa90ee4ac101df210ee4ac101de9d0ee4ac101de150ee4ac101daa9ee58a8101da21ee58a8101d9a96e58a8101d928ee58a8101d8a0ee58a8101d81cee58a8101cf94ee58a8101da1d0ea4ac101d9990ea4ac101d9150ea4ac101d89d0e98ac100ec9d6a58a8100ec20ea58a8100eb9cea58a8100eb14ea58a8100ea9ce10ea58a8101cd90ea18a8101cd10e9d8a8101cc90e994a8101cc10e990a81 0x43cc019480410a752080407751eeba3d42b050ec18ed063fc1d88420100d6412048dc036591c1468016a96a59a818365ee4568ccec19305730a754280480a96408042a590a0116a006420105584b4eb753962b043f65d6014ad0f73230a974280406ba060b9798957b3334bd00d96450429d90201521640b050f0d9829d4860122bbad975a042a1d4e01753942b040062a5da9c9802950d01ba5d43b044b418750e94ff010d0fa994e50ac1171726036e9d8e41ba7d96b05be4de00563dcbf98b040323cbfd98a040063f72bb6e2810018fbcaedb7a0407e8d97fe6b0407fbed9fd6b040537dcbf96b040060c761fa5ac100182fb87e96b040063bf2bb6da810018edc8edb6a040063aea3b6da810018e9c7edb6a0400639e9fb6da810018e50608e1fb6da81014972e365ac10148f2df65ac101ff721f65ac101feee1f65ac101fc9fe61f2e9a810018aca7cb96a040062a9fd61f2e5a810018a87f3a87b96b0404f5dcbf95b0407b5ed9f65b0407b3d96ed5b0407b1d97e65b0407afd96e65b040062a6a3b6d6810018a7a7edb5a0404e7cb8d95b0404e5cb7d95b0404e3cb6d95b0402a3bad985a0404bfcbd975a0404bdcbd875a0404bbcbd965a0404b9cbd865a0407e1bad765a0407aa87cba5a04006192a2e59681001862a7b965a040061821ee5968101ede9edd9681012ea1ea59681)) (cond (Nat.blt j 9) 0x12fc0ca7548040329d5010ca410805505d82c10ca541804062b062a42a588201009764705590ab801908001537640a04329d0e010ca753806e9f552c1165ba7ed5b07b55082413f773e00e80329d0a011b153b171217640a05698329c8601ba7d42b0405e97f46261c50a81e70c3f29ce01017e57e979db88506c6240de37907863e0a15f33ab5e571d06506343b0745b337dd97f64b054b81f41804e81d57881f81c46f00061d97e17ddb801a98f01fd7c4ea588818a46b80775e10097643041c41bc1896c86e81f01cc1ed4805a8dd81d4062063a6be5e35fa62a3829018a26fc6b64f506e2df99ef02876d94ca414b20fcb65806e97652c1172b75d94b0429508201a3b642a043f2dd601426210a042f51f68edd8a81016e57d81e9bc97842fc3f2e1e015e4ba8d96b058baeb659681671bad964a045c5ee96dd5f569c18ef0a76428042a190a0111dc81be96e10e810638b2e3b52c156b016c01b8fb92815d2eb619681163d86e94b043fb61e01016f96fd6b16e0dc17a588da9d6a9fec19910659d6dca7649076e9d824106933c1a86dcf48260bad873a0453fded6410905557633e12e4f07c2a5952010fb5a34a1d7592c155e016e03064945193cc4bdd57b2396f43ad0a96528043e196805b600d9625051893e94c819260649018f80a96418054dd90a8112a615d8981bbcea02a594201 (cond (Nat.blt j 10) 0x54cc4802ad9cdda12fd6ec036595410619cf80019504014275fb061b8186858e9cbd5a774435608dce8590a74108044d01af65bf96c1d87e54b07f9504241019fd9f83b019f052c2f477f0f90a466c0e6103c41a253fe63a6682c3f47c83ddfc448c032dcd010fa32eb5d4e8130067c0e377c2316690e9067b54a4bcde908941961060e1fb80290c0811c1a210ab06194ed0bb029d50e0176a543610b048a17b02a108201373019dc3c41f1991ad418670609418213f663226cb5d873a05b8909ca22940b7806756740bc0e2067994883bc1e99899a8182177518fd18c18f83cc7a03b43e48b88e03c432dd4e010f9cbfed7a050935d7992c1762b8d753a04b89fac06700bd067853f5dc0ab42dc1d58f5cc8183a0a7210804294842012bf73e3ff1ad282a1d0a012200cb8738043f5416cf61ca81bad875a04d8c8b56f4389509842c1019a1da1fd038b61f992c152e0fe0eb0e30ec22ad87e65b042f958c06656646321760b2066d93c8af1db5c9d6c150a87438056dcba614a586c1bad974a06cf614a81142a150a01e65420904de05882a5d5201018f47c98a85b82a81887d2152586c10cb852804295042010ebcbfed8a043c3617992c1fe64109040623060a96060982a02a9fc83fae8e014e22ac2aa73d73500a5302053b4a1e51e900ca7440540ca420804db509d8428146a5a4172 0x418e30fc6ec6321790a8521804c2c69c2f95d85e42b059e806f36f476600a97520419777e9064943e1b81ba1bdc4fd680bc18e01a6416017326a2645b056637e2ec167061e5ad99e99c19e13e0018c80c1060b8bddcea4868140ba139832dcc6011a1062804fedcf50ac1853942b044f821cc82010cb853804afee1750ac16fd0a85208048a406e90ee6b66be6ed344b4f3061752b4061a418c5a56d89808f88e9698de855762e662e13d0076212059b5aad9bc700fe6450418231786d2f01f04d88a2e1f50ac1136104dd1dd77320732bb134061d006b21712b00619491297c595688dd88526298f88d96c988002e9d8c10e9722185062d01872061b8398ae41bdcc11d42a1c86012fe0781740abd96fe4b0761f90ac1666004b8c00be1ab36e9d9241dba7619044845a574fe0764108044f18d4fe48cf6e9d8a410a60e06a66b04b01e01bc0608dfdd6b1c67e00fe655059062901b329ff9ac116a32a3e40fca8380432e1ca01464b87d54b041a806b532a7b52f22ee0a96218042e5a85aa5ae048c3f87d4019500410a7540804a1340fb63913500ba8710518add750ac1527640a050e9dfdc83a520a072dff9ac16c32e0c201fe6210905bd75e62b0400ae67676b061cc186d6cbe8ed1de5f43a12eed87549047ac1c1d01a9c9c818270f4238067e14d0b80ca8ba91087a0901a983cc19f7)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x7ae98ca413c02990c0100a6420056ed6e5beedf6192810649c40659048eea3a5ac1ed8621904ec8072d2c8adc9432e192010ecdb86219061cea4ac173a862a05d985ac073319c81cdc02a5908117fb7d964a045a9f8c1aa2060e57836e9886413ab1be06589ef832dd0e0137c01cb84cdc8d0066245ec1a7f069a56ed5e55dcc062b8ec420f60e363b5610a801cb42205e81a685763d8e14f829c072c381907179069f56ec4063f0c060b090be063c0e9c18342bd7ec066e1be5fbaeb61d2810e20e15f02ee4240a74208046899f43880729105d81a7a5b62c1841a645741c18a93ac5725b87e9066d44b9bd9bf9d94018840c16f167d1a00a22eb6350cb8758043bd8c860be062bc18271c021e062f98ec182c060f819b212b6f36fb7626615671a61a75e3579067953b53c4ec4bfc29d8820100a762404029d8d016680628ce982e03ad3b05a31761ce81062f818aa53a762a0418210ee1a50b8536410a045f0e859e41e068c68806ff7f530dc818eb098d13d1288183b1796e227601bf5bf9c89fd0b371061f1dc0c066881ac1a79567064c0db462ed062b872018a02f1730064e818eaed62109045908f1b982f835ea100359080101bec4805d4ac9ad900e40e301be5be87067069d558dfc0db4187c2ed72c2391646fe061e1db08065f8192c3690cb752804ba018a9853962b06df614e81 (cond (Nat.blt j 13) 0x106bf01b28060842f41a3306784182d7b37e34605c1f19b2e9b652c1731008621306ddb652c10679818a806088197cdba8219043c032d90601653a82b05d7818f106bfa6150424106406101e981b207f90b5068ac1835061f419b907577c07a27a1ac7747ab7bb5ea501aec5e66303ee541e59b1366018c2d99019b016f1be07472a06f065dc1b5d4e90ac16757211333981b5b7d865a0402e9904139a075410804187f697a1f062fdc6c00701a77a67b606be4196e0cb7218041b29760b7d642a0511e60cb6428072ffb5a8101df1dc81c09c04c9da89636060ac1aca06b89898f90b6625bc5e07ef0ab068841873066bde85ec5cea50a81065873a42b050898e19ab6e1906416f57ac73a642a04b00cb864041b20dba64190419677ed1e528490b1a630d062cce3d8a115d273a852a04077476a0682680608dd8818c025904c106ae57f4eec2e1d0e016385b25b606bb1f9428419f7061a419a57777a7062b402a5088162f4c19ac061b818247e83bb0cb6438058eb6d9042410764208041af7064fc193b1bd653a92b043ec32d94e0117cb65d94b0401d509810629c1d484201985420906db615281103f432e152014cfbb6e1486417785f7146005a9cc8196e12d4f6ed852190402a1cc8163a852a04fa6ea3656c15f2001868061e819727ee3a7481ab9064d03fae9e01060d4d16472c763 0x432dd0a0106cfc18a4061e0182a060e81eedf650a8106a2ce9001d90d0106d9c32e18e010cb865805d6a10e810669ddf92a819b100d9525058aedf6552810b37e60b4064ec0069e8606db41a30061f018f40ec009864705fa818214ae06d81ae9a981c83a401d90901060b89c2ea3652c17b073a842a0407f8061ac49c1a7d068ac1877063bc19ed7ee0ec2ec0feb87805f95fadff0182c07206d941806b4946b4a90a047f738642a0506b4c86d94b059fc1ac1a5b00cb866043844e829c186b0cb861804b06098021884417760690678c1ac29c2a019ad064ec0150804106b7390ac0b2eb85209041f007bd7e50e32e36032e1c6015205f00e91a467e06906cf001d908010b87428041b66067fdfc4182106d9019b906d770006210506df658a815832e18a01009620304025884c1621950b05886502c17297636f96ff00d93250471fc7f7875a93b061e99068187a943a061ea55281065c403650d417a74c18fc067e81836075073074001831067c42c9ed1f8c2a19060128cb86d54b06e1b652c10e4065b1e859e4b063e099f6e1952410a865380404c1b32060ac19eb0ac1be7a67bd06788a986847c02e190601281b2f06691873bb7d862a040218c94175a862a047d761b952c175a863a042edd91dd81963b7d965a0418ee23ded86549042e194e0101eb818a577c066e15801b42887989)) (cond (Nat.blt j 15) 0x4ea019f7065b54e9d0a8100183813e08be418a77286be4f64f8464222169065ac19eb16b4fc067cc5a8006b984e01b84f49bc1837061b81a7c0658018bc063a01c81bbb401a733372325fb2a10b300a87520449c1b01be0068d419e70e97fe0c47f006d985067bc27264f64fc171242e02d8bcc182c0b0066942e4006b90186c069e818e6064f81835381a715f912606b068d09b48c04d81b1ff41bbf0e8b7d842a0403b611417ed06d8eddb50ec1067ac1b6c0678c1b41bb61383320ae062dc187906106b06ea1fd9d6a10a8106400e984504a8c5ac19f3cbfe98a06df618e810bdfe92109053a59ac03a54941b7d653a0763a552810609019790f2d65e94b043c02fc0060f018c1bac069b4183012e32e060a0183f061bc18bf1f01351a506d555b18f1e06ec81a27066e42edf9adf658e8138186c07707887a621a0419e914036e5041502ac02e509815a4069c418ad00ba92305da43a41d83a9ff43ac1972001822566636426066ecdf0186906b9dbc8afdef21ea50a81439ba6d42b05db0eea1ea48681069b1fddebc3998e550a81b65d92b0588419a087a952a05486502c10018221203201e24019f955fe89902a1886010c1abe6e967f7b3425b86d42b0419b1252f8006a983e0e7ff0fd2fd1bf3419f67bf0cb842805106de9fd89801b002e1904106cbc1a3a06dfc2a032e1d2016ec (cond (Nat.blt j 16) 0x1066e4197152a1b51b3b7d654a05f85d8c31d50a014cbbc1b6106784ff832d4c6010cb5308041b294f64ac153a621a0594e442c1061eedfb69681c7eda5a04182706a9a18b646c1b73d92b071cf64ac11a40feb738043fb1ce012ec00ba8610418e6eb8f96b045fc3ae1ce010ec873804e93b3f6e2810018ac3c1bf273200da92304193c4f51a017e062e819a473a542a055070901a79068bc4b4186c060f21e950e8112d00ba8700418bded6f94b0418ba2e1caed65a04b903fb29e010edecbf98b04294006cc819662fe7a500306a8c03725cc100362a002069f80062941876061b85d0dd05bd832f06cb41961105ec3063fc20f62bb061801a716aa22e0f02b07a02f90018751733730c032e1d01179061b1632d0669418a373c32952c0ee1a700186b17154cb019a4301a6e09ced4a4ca45f8ad8197e00b069841a6d2a2265061a85c1432b06cac18f3064f419a306ca4186806284193f0f0b3d942a048065f0ad0aaba594ca4177a00a54240432950a0106b84cd8bc48b32b61d6815ca9dcadccc682cf5d4a81225d75e94b04017553a642a05c8c1be3001af106bbc9e08ec186016628c841b21063a419ab06bfc5841dc9ac1877062c41828060c8182a06de8ab5ec18f0bd4bd890e83eeba7d94b0439418f0a6b843a04869902811fe067d019be677bad942a041820d76e94b06d75d8e81 0x419e607a06bb87079064fd18c6072ec18672c29c2a19520106ccc1b2d2391620b07be072c81ac32a1d20106b482ac1a2a062ce8f2dca81b72d91b0400e326b074064e90f8188196b07299f981c68760067841d41ae907606bcddb86fc1dc1e01e41f01f41f80194c9c100db76506d9764ec136f069f0ee002595141750b1c063f818ee96521090401d484811bd1be0b4a7ed65a043a9c8601a7b642a052e61f2d9681a7cb65a04196600dca720450b00eca878072a365ac137017a1600a60ec863804006cd019f900ba53104192900db94305a0a90fec878043f294e01c8ed65a0432150a01a85b94b045067eb2bf6e28100b85310432a14e01005b56538642a048f00380329cc81381c4006c9418f50a4064b01ab472f22c33337ca7b865a04fc018c18fa3fe00dba760419e807d5c5fbb63e5ac1065fd76dd00db923041aec06b986de9cf64ac1068069a3b542a0432dcc2014a00075302041841869b52d91b068f2d4a81066f980eca73807b3f6ea81064c7ed85a0614f64ac122b161cee4ac1738542a041924b85d94b0400ca873804a98e90f9000638418ed0702ff06b070cddcc1bf56ed065baddb64ec1069d6dd764ec1069f9be45aa18f64ac1f965329076dfe5ac1785fadf699681edaf96b041b2f064fd94f64ac100db75506d4f64ac100dcb77041abf138ba6d92b04dcb29f65ac1))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x42a084201068064d58001be8167071cd1d419be4e20b706eb41aada3b942a041d29061a439c1a725fb3a3062ac1abaa75b92b049f01bb1a73b92b041bac7e100db933069d6e4ec1523a75b94b052b81bb1183d838453e20e90ca7308069ed952810ee738062f83ac192c0ff0ec067bc3b5d73b852a042e550e8001bbb06ef84f41bad0f60f20be653b92b041a685f137906ac0037248c106e841ba506e9e9f2e1681ca7d65b0428a14ee4ac1069f11cc3b614e015c8873c92b0438819e40679ae0f64ac10e332a0e200853020418b30f9c8d654a041920a3c842a06e0b646c1073e8013006dd81b7c00b8732042a1cc2010ea8738061ed952810b1062ac3c5ced50a81063e14ba14b646c166b0b1a3c852a042bd2c92c03fa9ce01369eafdc8a07217592c1001a7b066b48b47e00471db8f96b05cf2e0a81a3cb82a041a730feca38071d7652c1ecfdb7a043b1d4e0100036e9d411ee3b2069c419ed22375a864a041869003e41bab4684f64a606fb4ad81aaf4be0b75208042dd486010b87528043c4029d4881f9652090418bd5e1d7652c10075427041aa406ce28edd0a81068ec1a37cbed87a04ebc1c000ef071d1db019ed2770a10a237e06bd4e20321d520108753080421d486010087524050f02c0e0872108041a36062dc1b3483cb72a046003a01cab7eb071b5d949c01ec1af80a1773 (cond (Nat.blt j 19) 0x1a86b94b04ab1ced90a81076430805b2cab01ba1172a65d94b04be45c94b43a9d4e010a30c01d50901063dcbe4052a0ba0ea65280432994a015201670a617d4ee06c8fabf71a81a3c652a07197652c100193a064d01b651d4914883a9d0a01a7b954a069ee15281064bd58f6e3e56c1a7cb86a044c401b5564b6d954a04bb4192b63b63e56c1db6f95b04197f5c5e95c7ed86a041af512c16f001c311b006ff1adc182b53f13113c0698018330b60689d4ac1abc6653ed063d41b2406fd81bfe2ad8f64ac12200ecb63805ce194a81b86d95b05cee18a812f5a7b864a04021909811a3424320842910b052f419750a934b00036e194106ad802e19081001c251a412506ac18e4f841af8072c01d84d01dc1e0036e1d415b60074302041c294b57290ed8738044a4183687d954a0729f656c14f652e06b8e8f2d8a811018fd06ca150e442c1065a8196cb62d91b05b8c1aac0018ea074a0019508010065430047a82a190e014bd005dd3c81aa362c3b406baded01bbd06f8c82ab00b653207e5948641062a81af326623c008653205384ca440661245a70690e0063cc1ab80754208041a590a442c1575064fc3e43e0017106b941bbd73b652a053ac1a7c6253ad062d41bb60fc068803b2e1e010fdecbf96b043ec18eda8b654a04f3e82e400a742205284015080c100a8426041ad94a442c1 0x41bfe3fb541a90b07e550424106db36ebe56c1001b26072887201aba00dba65056981bad06ecd5e01c7d071fc1bab074ecd17176263a942a044880321cc811ff061c82b47ec8800077c402588441738521001cad22c074d03c54dc6b41def064bc0074a41aff074d45ac4c41aa25a606e947075d4025d8dc1073881ce8575483f03fa1ce01568103f003fae101739210a04192c00898e06be81d3016606e8002dd8dc10f70a3072b02944ac1a7c5a00f956a1b5538075c402e18c81071c818ab0076530041ba956c061071a41c6f06ccc02dd91c1074a81ce20b92108042f9ad91064903e90f83a9d0e014f407d246a12ec1d6106ef01baa1be5773326b76a306d929f2d528162463b942a04193b0ca2a90f857b060cc197587b954a0401fc7a1862b91b0418b0067a81f150a442c1001c6506bb41d2313972a1c1936001a6906df95843c41c3e071901cb800dcb83041aaf06a9c68c3ac6994f05fcaf86d55ba196e52c106ce818b3060d5e8c3c28f218a81dc86549040072fc1a73071d07cc58c1c3f06d9dcee50a81076d418f517306de29dae4ac14e5a76b94b042a594e0106dc43d41a6656a06beda910b01934071941aeb00ba767041c3ca63b92b043b698e0106af01c3c753b92b042a002e5d481073b802e5d001073f9ab01862070bc5d4186c6f0069e402e549410618d9064dc18e7)) (cond (Nat.blt j 21) 0x5506b881e2e07aac010c41c12ff6fb6bd0698c0078a1daa10e817c1ca6001afc27f06f5f406cb4036e99c1401b72076981c2c077d81b3806cc0036a19416b82ef00da943041a35066f418bf062f4bbc1dae3377a700eda84041c6b066c831d886017a95e100b8652043b6196010f300dc8670719750ac10c99d80ec875805857f001b68075f07943fb1d6015b600c875205a57c001bed00ba86504bd96066b419637a36e9071d80075ac1cf026f06d8c1d77401b7f076a0bcc1c2d078896e81cbf072f41cbb072e41901cad06fc41956d81b7d06bddf070bc1beb06e841881972065e07c1cd83a1d0e01066cdd066ad33ba1fa06c801afedba832904bcc39cc066f0a2396fa181dae00a6541053e81bec00a8530054e884281853910b045068d80268007642604de54ec38002988441068cee8b646c1001d60264073941cb0070881df75c19671e5247c01af406ce01cb465a06ee81aec76b062fc196d3b006bd8e90dbee1764ac14c1bbf072c5206680ba58ea10a810669418e5dbaf98b041aed075a4026195c1ecfdb6a048e43b194e0137865cb84a0419b606fe402c197d06cc01cac45206b90c06db81bfa077bcf06595c956c41bb806ec81bbe5a306ed81d66605f01da837a12e388b002a18c816760b922757e22c0c864380432194e01066f818e6061ca1aa55281865a94b06192a46c1 (cond (Nat.blt j 22) 0x17f676406bd81a223a6641cf10a76218041c402d8c84171ff18c98c1dc8cf002e18c010e522e072e0032e0d41162865b42b06996d0ac1075b01c81b81bc1c090ec865804ad01c321b50ac17f45ed33800a7324045bc32994e01626a7c653a058843aa14e0106d948ab2a3656c1001bb10779403b2e1015fffecb9490428d8c9794bcc32a1d6010eca758057b00076d81db42b806cd41be8077c4906494036a54c106906bd8cec1aec06eac1de11f7071941e2f0097627046f02981bb8070c98ad606606da055fd0c764280576f00c87218041a6d721940b040074cc1dae2b20a2071881be2077accd81901ae706e981dbc1f21b806ed01c2e481881b64401cb800a6321041c2b00965410418fd00db953058ee54a8106da188c1b3c241fc1e01e71067ac1abd5819b1066dc4a6e8f64ac1863a92b041d332160f11421fd697bdbd41d01cbc0a1001da72ab074b01b3b070e41e2307b06eec1de432f741ae006dfc1db51eb1b106eb41c272db06cf49072c40258c8410649c5a17fc9ec1b1606d875b93b041f81cb9001a2ddbaf94b04186a071840076881b232a607606ed81dbf32a601abb06de81db01e61ac06ea01c2219606ce04072b0906d80a5fb06cd01dae07080b068fc19e7063a418e7076e0be5ee4c066f41c760a30ed86380619750ac10ff3913c9d419900675ae001ea206ecc1dbc 0x10798c2f01b6907ad59b43c4eb81b3f072901cc1bb2641d30381da006e85a943b6a1e01279a86d94b044ac1b37ec8f94b058f210a81071f85ac20e90ee0e8131401bbe001e23076981e21070d41e3e3a90b7071fc1bad501d2b27512806cd003e6114107b9c1b2306ce4857c06ced9b45ac1eab06fe098c3e41d34074c078e97210e8106f8f29f652c106aecaf98b04aa832a196012a196e4ac106edc006dbcbf81d7f077e81c2e078dce882c01b33071e019c1ba6070901b2b079f53301cf6065ec6f0d074918ee10a8106ecc1d7306fc40372d8c1205dc036e114100cb860043dc1b2500ec86404182ca63b42b041a3506c9c4b5bcf6e3e52c11622a006df5f00dca67046d44ec1d260b90eb00bd41d7663e0a70ec8728041af523a0a02e4071b81c24078b41941961066741b7c06fe81b21079cc900a9436041ceb065c06c69dae4ec1073e01941ba006da59b41ba806f981db206ea81ba206a0748839c32620f5a65b94b043f01eb444e3b806bc18c8527d23c136408f5206ddc0075c4bc01b6766b06e982881db000db947041e2106a981a2c06be81a26362063881822072fc3a9cc20123b29ff40372194134ed01e18b8e23806dcc8e40077a81d6d06db41b692ec06de9506d8d99c1ba206ff01e25741939781f81c7a07991706f801df40719802ea50c1070068b019e06e4077f41aa2))))) (cond (Nat.blt j 34) (cond (Nat.blt j 28) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x10719c1b6e07b801be9076dc1c71079e81ba0073bc1eb9070d41d81bc1d39066f87fc86a80738c2b44d81d712200eda758043171a76d94b041a7e06bd8186a3fa0e6001e3a076fccf81c326a5073804cc1d6a071b81e773e20f006dcc1cf2201b7d0aa074881e6827e070f99cc42ae73929da41f2106db41bee069846e41a039898418f30feca58048a6972e0e8100cec3b41ce907acc1af2069e0fd8186607200ce81c6a079cc3b01b7907b941ce807ac81c2e070d07074801cf20738029d90e0112e075a4206bc01a763f4061901c00078d01db9338070b01c68079c4ef03a81b6d65b842a04a9dccb1db652c165b942a05d801c2307be01be5241a381b02210bd063a80078c01db53340e607d070e81b6107acc1a41881d2c066c47c81daa06eadabcc06ef01bea071901e6d0a5066842981b7307afcee01b69070a01cae063074e980a728a943899dc3ec92a472f344dc1901ef70eda658041a3606cca98f64ac100a8636041d2d104f218ee4ac13f775c863a044901d3f001c2206f985e47e8c9dd72e0e8166e074f41b4488032c0be06b8c1a690b937f060ec1cfc001dac32b072941c3b079901f0197807d07406ecc2f41c3106ce01eaa060641d23066a07a5a074c41f81cb906306e89a98e081e3d06b881a6806988df84b8183e7b4073ec1904a0183a0651a606f001e26076ac1c3a 0x16b2073a8186343d06aac9842067fdccd2d07c046f11f95b91f80018aaa3b952a056dc1a396ef0649e8ee18a81001e7e079f0e801e21073e81cb06eb07ae57e10904c81bb506efc1bb707cac3a1d0a010c1ee0074ecff01be606f801da576e0a32ef1a2065b01b2e0f1b8d954a046881c2e001dfe072b41eb612f06ef01f28078f41c7107a9dbb1d3820650637a82ed001bf9077f4df01dfa078f1c6ed07191bd44b83941ca206ea41efb06fcdbdc1c24072b01eb506eec1f27071c01cf66e528484bb02a86b41d743f9067e419fb0768803724cc117e06ea86170076ac1da923a875c93b0617190e8161727306beb71be52c1763064dc1cf063cb42a04006f9c1df7128073c1afc42e6072981eaf06ed41f210bf06ff869cfcc1d7c17906e941ed6079901f46841c2c0a66ef06fb5bc50f4f6bb403aa1ca01269406e86e01af6760064d21f2d0a81001e71077c4dcd30798c2f01bea6ee00ca870040329d9c1078c41c65079edb80032e1c016e16e9078f81bf8072801ea90e1066f4037254c1121073f41ee70ba079ddae8037251c107a801b2506aac1b7706a941a3f0bc7b30e87218061f254a8187b942a04ef819aa074ee19710ac1a65c42b04513e4300ea653805ab43faa1e0123b1aa87c653a043c40068e1ef81d6b0065322041d7466e2230ea8758043fa9d60123c001de23610f30aa) (cond (Nat.blt j 26) 0x16b906bc01f3b09bcd9f0b849b81b34001c643e4078a85076b01fb96ab07c9c1d2a071b19d68ed94a812a526d53a3a2272652d91b041baf001c6100b654405a9c02e59441075ec1bfe070984461bad954a041d32071987e69ed94e81076f40078f41c3c070f4ef002ea54c1073e5a8819f872a32b06da81a323019a821a950a0419bb076a12e8fb10d81c62074ba9ee54e811e8076e40070d4ee01d7413d0d6a002ea1cc1070fc1e605a15ec42407de81ae05230788c1bfe06691006d98007ac81c365ced81d7e07ead3071981ef71f2073d19f419f3725075c85dc1b2f071a0036ea041141e21077edaa4f079dc1e604e54ef5ea4f0062f08a41a3022a46c09b8d3d41d2b4e0001c3407ac0ed1500db655041d7b07ea01d3d22023706e80ce41d6f67a17406cb019f0073bc1c3b1ffa73b52b040078c8ec41c30067b8c841bf8281b60068b0025940c1065f418b9066c6a3650a81b8d942a042a5c86014ad07c810a6086542c10748032e0860100a8212046e5bdc1d78076aa9ee18e813bb070c4025cdc7d52e000709c1ea320e9c1c390a96438050a81d6266d16706bfc19e3075b81f7b07b9c1df2077b19e82073f01c2e4e442c63d062b50b48bc1a2106bd5cd53992a12e12c52fc7fc9f41b73001c2507a84e946075b41f7adb65219041c3407b947801d6066b16506bf419e1073801d2e (cond (Nat.blt j 27) 0x4b079c81e70079b018e74bf06ca4fe4e9c18ef3b2062e41d380c8730804fd4a943b610e01101afb060dcbe4a8c19a5643910b041ab806fc1ec8a90aa0a981b7a0759c9c8f84fd0ff0ec9df9f071eae9b656c1001ca1071f8289084fc4598fd01f64334077a41ff606cd1ba01a3e280321d101064dc18e70c84308051c0aac1d2d437520a0432d952012b072b2b5071d01bea778064e8eb0bb0bf80070eccfc182f064cc5001e7c071ecfec1f3e32e0778c1fb806ba01f6a078841ff006cb81f75074e5b881a3876a076dcdac356d112064081c6207406ea81b019e8067f02c45a00071e81c77079ec1ecfe9b841a3707cf4cb41de207fbc1b2d07dd01fb706b9c1f69078801d387690076430055ac321d0e013c185dac1d66079fc1a3307ba81981d34076881db407ce4da01e64079881e3e6ec062e60ee50a814b006be8fa8de0187a06388e8c1d2f1e93e727700dba5104b06cfdfd54a07071f81c6d2b37713a537e76d3b41fb074e8021908012e4278c8ed54a06d8b546c1278fed5109041bbf429510a047e01aa606a001c4fc1d8dbf8f98bb01d6c0bf0d2c01b6723fedaf95b04f8033bb00fb81a2706894eff1fb69a813b9001c6c3ec0674fc83b642a05de8197206a8003ea071a81b2f006543604191ac01a264fd281ea300ba6430402e994c100a6432061e995281075b41c77141e31 0x4026194c1073cc1fee076dc1d3300b8752041829073d03060f5384eed49c1e72758643a04007f9cf2402ea10c1078fc1e6f414ea10a81073981dbe6f6001f74071c81fe406e881ca6071f01c7a37f061c01d6f7f4073b402e9d8410cb54280467aab5d964a052d41db85aa53b842a041d29079a5d6e10e81001cb7437075d5bf81a747a6741fe2481ce7241f6e06df0a4b2071b01c7607efae3659281061d569802e10c8100b8436041ce6076a002ea0cc173b842a0402a10c01078c41db9a7b843a05ba41cb8001caf42f6f6069b01df70a0914f52a4196677c06d904001cab072b90b81e7a072f81d6c6f5069addf41dea07efc1df60a08c6cc1b7306c944481ee806806a07380b8821db941b63368001cad42d079cdbd01a6a077d428220799c1d73072d41acbbc1b626a85a42e20b8654804fa92ecb8dde41d702e42e532c06fe4bf00072a01eac0ac42b06dc12981b22079c41e77072ec1fe407ff01b2a37b1b06b70a8101d71072ccb981fee06cb82064c88e49fc1aa63f45712a03af0ab06890fcc1bf8010a81fe307fec1b292fc0b87308058f81d7d2a877656f5790a91cfc41bf6010a01fb3736075f9ce994a8152c07fa81b30063c01d39181abc06a8819ae064b81866565001ca60728c1ea74260a707efc1ff707ec5bb41a63077b81ffb07da4ce41de206985de41ead075d01d30))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) 0x4b801865b8d965a055f0186ea3b852a041db87280a7530804b8c02e1d081ca7e96b0519c1fbe06fb81ded4301c35bf6b05e077a0658214a442c1076f81c7542e001f734a706fd81f370ed753804af41faa07bb01ef275d964a041bf075b864a04e85fc4dd18e41c7123c0128c4914d9082817332fb062841c6f325327001d214a1081c2806b981abe069b01a66062e9da01e6f073a92cdde41d29061880073c41f6c1214a02b707e901daa00dcb8705fc9fc01a56d01ce807e942e550a01009754704026151c1072cc1cb10c874280428224f37c1901f247e8541eab74919e526077bc1dfb06a079ec1b01f2f0749c1d237294a30c98dce9e990c0036190c10a0f41ca907d801b7d471474433473472003e91e56b8d070e01b2421a540a056b01e66252aaeb610a813c1ca6003dd1d81ffd075d13b81eff60f6a375b842a05dae10e81079e88cc1df00a1f1f842e190a01071b96a1c8857a1566077fc1cff36f72a641a041e70572b7d843a053b41ca03a32569558b2fb61a8110046f072e1d9c1ff6076d41cf7a3b842a05f3ec0798a197652c1070b003a9cd01217540a069fb61a8156a4e64a4071e7b63e52c10114e8074e01d3a53d776736074a81e74724001f63075941ff207fb85c8d965a04ee8353553b673734079c8207bbc186121c893981d28074e1dd00073d53916fd4a85001f60 (cond (Nat.blt j 30) 0x10a0c81e7b32906cd01866079f4283807cc41eb30e16295a6061a0032e1dc187cb84a041e6156e063d05074f0d881ff707293fb54824116506b86d8f54ac106bd21f2d8e815f207bd15b8c841e66005c93c41c6057662307cedf960f250a8183cb62a0428b0374072f0025040c12f56b333b069b41ba3001d6d4ed070f01e712ff06ca8183c079cd88402e99581063ad5941b01f3807cc8fa1df5fe81e32001d6b07f9c5b13adf955bc287600a7532041e6a00a7534041ee90a7531805e76407be01dbadb653190402594cc17f147b06dc401950c4106cf01c24070881fab6ec19dd01e393eb7fa00ba73704bfc1d3b0638c183f0ecb65805fa21d6e52c1075c8ed15b169d58418bd4bc0b13e3073dc1f28536210a05f001d6007ef01d314e006ff5ee9590282f0a1ac3a01afd0db753805bb002dd4c8147a060b418bb3e6078f0f801fb407ec82dd90a013e10b86438042e1d4e015e9062f01bee0708296dd0a816ed073bc1ce91098c18730720cb521806d7610a81012dd0df61be52c13e7ecfd87a041d24004d52d0a73006bc4182746906cfd1e41ca13a414182100db86105ba0ecd0ce1cf64ac1077db2bb61e8146f4ac7603ae00294d070bdea004ae07cc01f7b074bd2bcb981fb307bd4ffc1df536a0a1c81bb243007bfcb941882878065b81b28076e41822074dcafde8ffa588641 0x1060cc1aec07eac1a7007e941fa90a1c41c7626d9750ac107df8dc01b7b07b919f01eb4061b01ea41be3f9062addcd3b418b14e607ab018b54fc00b983204196207a84035508c107be20e550a8106eb81baa3be1bab62d41b054a504281fed410904007ee01db753736906dd01ebd070a819b033507cf49a42869071b8306fc81c7466b07fc49805c5f07adc207e8c1f7d341e7d076b85d418b240183c66e069900076d81fb75362680a1a01c6d00db423041c28066b81f3b66907fbc8f9d07ad45bc19bc0a0ec1eb936706dc818a407aecccc1924071c81cec075d82e01ba24c1a662c1dac062c2a2d94e81060e42a1cc60107cbc1a60101f2383b652a04f8d6941ea007a9818a5b7d952a05d998c4187e06cc98881b22001db053036206db41c6d0739c02594941068f895ea620317520a04187b0a8310805d8a0ed88681061fc1e7a014ac1c68068f0283d071881be6073881839ba5d42b041eb607a80029cc8411237fc652941b0594a502c107bc5ce94868131a520a0421cc42010148c6902835070e81bf6065f01f29b63d42b04286a07be01c3f072e4025cc80107c8c1f210a1d21e994e81164821940b041db10769eea350ac17b51755e507bb01a2dbad952a041eed570005f4563163000b653404f07ed402e98cc1079e802994c01001d7807de41f764f817900dc9430519c1c66)) (cond (Nat.blt j 32) 0x41cbf06ad41d39067be96e18e81a5b873a058c6502c1063b018f207352e07bb549c1d14f41a26078fe972d8e81015f41ffe2af0a2bc1cb4069072e81aa8074d294ed0ac11c294c420107994c5d88281063b41b6f6f40b862180418e6001ff957807881cd418e707af818f3070ccc6a52caa828aa072bc1901cb506a8c1fe807f901fbe061b018a306aa69ced0ac106c9019361f706391499eb13fc18ea064e94d41e61061f01ebb853b42b05d4ed0ac14b10a85308041e64537210a05bd2dcb506c16c05711f2077c828a3071884b65d43b0428761b60718c19e907dd92bc2a5486011ee061c41fb5001dee1ef56e077ac1fef0718419e707dd028a007294193d072ac1d2507e801ef407bc8e801bab00d96440418bc5d007cf4b076b97801f29009532504af41bb92b62be63a952a041ee71ea2e54e8107d9a0ee54a8107adc18bc0c1df11b107da41a7a73b952a05df41ebc062d5863966806ce41b69001de756737906e91ff81ac862e07cd41b3821a650a040077dc1dbc87a953a041872141f6607ae84f800778c79158c2875071e8d18dd41ba007b941c36066f01f69072801a6e07ebc1fad060dc1a741418be07fb01eb3076e9de20e994a81068ce0ea50a81062d17e81ba406e88196807190607bf76e99524107af018b522f33253017453152c001dbf0a0a47814fc1bfa071f01a6a (cond (Nat.blt j 33) 0x428f8072dc6ba8d43b042063c0187d07d95d94dec18f377807adc28e9773017904061ec1d21072dc1a3d07fa81af706bbc1d7b06ecc283407fd1ac81eb6063c8bec869d828167e07ec6eb658a8101784193c072d01a3a07f9c1c7c06da81cfe06bb01d7807c9c1ea331cfdcf8be029d8420107f801af108283007fb19ec1a2d3000a1801e3e5bf071e81b6c00a9726041d75072601b81c4bc028f0073d42a81cfb06ba418e9063065d480a091fc02a484201061c41a7c23d06da0025885c1064ac1929a3b872a04025840c1569065f41da70eca5380418becad965a041901efc07aa13d13d4062a6720ff069f0407cd405b6075b41a9007bf01981e78072a41a2f07ef01a53d5f629119c40258c9410a706888196c07f843f41a7ab5d962a041f32016cc8d01e3b064b828e5073a81ca6068b01fb90b2073c01ae6075a8c06b901fb322b067f81920632940b04907f881fe0a75b63b041a2ca85b63b042a1d46012f6729517320a0419210a85108041e770638216d886812f4068ce9f2d8e81016a8282b078c81e6c74af028bc073841d81ce7062d4f065ac029d4d81016a01d3f70025900c107bb57417e81e2f079a41922681ce406ac81d4407ecc18b2065a01966062a81ab4062b14dd886810a85318049008956901c3f06cb41c801d8c40100a873405b8028b4072e41c75067ec1fa80a1 0x50f01963fd65329041db0064b419250828750a1cc1afc06be81f7f07de58e0f06690300706fb41bf307fd98e8007a9d89589c1cb606dd81fe1061981b7e0719018ee071b01dae06190192c06df01a6a06094e541960b04f2690669401028a312f0030a2955d00081ea03a8001e7f07a8988188970a4d01db9073d41cbd067bc19eb074e41a7b60282807ef02d5584c0a2f81c7b0719c1c3ffed65290402a59101063e89ec18e70a94108041e3800f643304286e0a1a828680a19003e90dc106bc81af006bb81abc00fba32041f7c07dc81f6c07d881c2b06482e9f596c1063dc1920068f9fa829d50601009540307d950424123b065dc0079e09e17dc2929074b81cea069c01ffd0f60a4fc1fed00ba933041d3306c841ce7076b510a1fc1eb007aa01e6d0a3c01a7b064901ee82828660a09828240a089acdd6a50e81069b018fe76f070e01c3600963270418c1fb60659dabcdec475a921a05d698868106d8c1cf5660063941f6e0659c1a3b2e137e2265e33a000321d4601087510804196051a320a041eb6063841a35001e6a5ed201e6407a9c28e7063ec1ebf079fc1ca80a16fa0a000da9470428fe0748c036908c1074a01da2653a42b0418f56e507b8018a2066c53f821d4c60163707da4321d4e017695ac06af419390b16a307cd0283237f069cee8b506c1017981e650790748c1af1)))) (cond (Nat.blt j 40) (cond (Nat.blt j 37) (cond (Nat.blt j 35) 0x15f77a57ed0076302041de1066fc0190c1c11b6019c0296e06d06207ed940a2d94ac1b2f009620704025080c107b9419e90616401d900010a87408041db157c0830a8bc1d6f0a28189cd18006a069a0025901c10a1f81a21069b5200b7541042d5082010a28029a70779dde828a223206fbc1c0be41cff46c001ee60640667be07af819e207bbc032e55416284ae537420a041b42a5d4e01065a432d502010a59c1db6853940b053c0215082017f61a05ef07bc402e17c1ee807e9819ad068ecd076bc18f1772068fc29a1a76b84b05dd01fe500cb654046f588000a4eda7100a2cc1eb4066e0cd41ee53c1c28070f029e0341871a8d943a069ee50e8107ee41c240a0dc283b26546a06db01fa907ebc19ae061c019a8068d8a065801b680840a0ac193e06da96e4007ae81934201c3d067c40259414100293407ae170708c29bb06ac4283e0098603041c342402590141064e00194c94107fb41feb063fc19a4079d02e19020113d1bf001eb3064b47e81c361f906fe81e7c22800f458c14ee50a8107ebc500753250419361819e3178018bc292d07abce62d076d81ca8071d01c6c0097603041af3063d41fac141f7407ad81ea506bb419ef066a4287406fe41c2d079ded7650a8106184192506fd81a70064c82a1d4a01064a1485d02c1066f85cc007aa98a98a090728c1aff07ea81c67 (cond (Nat.blt j 36) 0x43b690e01076e8193f06af01f6d06b801f22068981e78079e81be600a5426044066a018be5ba064ac29bf06af5fe81f3a07ff81f7a066fc9d49ac1ae30eca438041ebe066872b659281062ec1bf107fb01fbe62f62e0019f60a9c81bec07ecd791dd8d5e34c1c3e07fac32950e010ef0029230a46a500dc9630579828be07f909b9ccc19f587c964a041fef062dc18e05bb0a9b81bba06ce14ec1faf079c1780007c89a8829200a1065bc2a7306d85cec1da556807ed81da906ac419fd064c9fe418ab0779c18bf06ee47067d41fac07db01b3506f941ab9301e7100961010440a6c578d4e41dfc07f849aca902a1d5201875c92b04007bf81965068f418a60a8543804007bf19f01fb0065a42a6d06cedcd41da306cc41fa8076ac1930067adbd89b819e95be2fc76b201bb1070d47b76d91b044079a01c76001dc1efa07907bc419f507c881f3c07f801b028ae7828e006ce54d4025881412c2a3c301da018196606ab81aaa06aa02a6a7f0076a01dbe064b5fd418b6067a10dd882810a84308042950c20106ca41bab07e8032dd5201067a079c99d6dc00a5c99d01c41cc28a807ee980a2e94bc2a37075ec1d7706ccc61c28e2073ec28e00a9d419c1eeb067bc1efc0667c8241db95a4069c41f721428aa07fc802d94001070d1b068d01a321e9120073f12a54f01f6307cf58f1da019e6 0x429e20e307cd4381b912064f01f3b068fc2d81842a270a2b028a00a09028222ae0650aae41a33068f41a35375c875219041d6c2650a5a0282f0a8f42a320a0c41fed3c292f0a4b419b71f45fb83c962a042aa50096215041de806dd19b56d158430aab01e26063f802a1d1012e806dd41a8af81fec07ab57f406bb6bf0be36083c972a041ffe2a8068dc28680a99c18f253d5b3142a1c82010d3854f81e6e075d029bf19ca5442812f12eb06aecba87b806bb33c074a14fc1a6a07aa07b558006ba33b081d2753e069a41ea7154fc00b86b933a068c92f54e81e6a075c029bb643950b04025944412ec0a3e41ab62e687cb62a04b9000b1068b81eec07bf018e94b907998c981ca2072da1f250a81061c8007ccccd1a07ca81a2e0a5066801ae20aa9050a8d028f9182ab9db621090428ae0a8a025f4381ff006884007cc4197e0aa8828d80c28f707ad01f2807ce41978069a01a72069c01efa277063c819a927806ba01af40a0bc1f7b53b862a041a23067f4182a001f2f065f02aa0076f81f2606af81f3706b801f7106b901fe3066a41a2a07ed41ff506db81963768067f81db606d8002a10d810a2a8d0aac8019080c1241974069b82341ca806395032d066941ae4067e81af007ddc182706880007cb1ab01f2b07cd01a6d0698c292207ec81fe0065e42a7d07fc81b6b765076cc1b3d)) (cond (Nat.blt j 38) 0x1753910b0402a1d5011b20048429a53a51237240a1a81841ea30a5a9a9c1b270a5c01fac5bf0ab9c1e276a55e10f607dec1a7f074bdac1acdab01b2f3cfb1b8828686ab0a7e01a73660069dc1fee5ed0a6ad6917e01bb3067e029f6060e41c96a569c1b23070f402e190c1066d16b01e6e07193aa3e5ac10ed6438057e88872d91b058f41901ff041cad842815355aafed6109041a230a1f21d7586c1b52d61b0401d4840100192c0c183100a7524059fc1aa2003d5be029790a0f8293e5b30aaec1dfb67907dbc1a7307e816d21d6e4ac13c19fc1a41a5003cc29773776f60f507db41a710a588283c0a4f16c42ab9077e59dda897a41f7e0644c1e750a7a83a01a6906e941a6507485a941fb8a53b92b044f4a077b15d0297c07efd6f96fda942aa0077b81b762f3077c001950dc107b844626b75d92b045a8cb75a0418ff1a017f003b9bc429723720f00a78c8fc28370a4dd6b02ab4077d19c81f68069b01f790e307f856ad49c19e9067da1d6d92c1003b81e34068f829350a4e5885a958b0182562ba5cb72a05898021d50415ee0648028395e86be5e42406ec0a5b41ff606dfc1fb60a4e81d730a4c81920064a4d0aadddfc01d508012f306e801d41e365a72e907fde972dd28100a8756041eb667f6f0064a8036e44c1625063ee172dd281852b91b058883b214a015e66b6002962 (cond (Nat.blt j 39) 0x113407ac432b05fc2b82af538210a0402b16be004f1cfc29e00a6957e82b2207989b81b8829ad077984c54f41de8575078b818b90a0bc1aac3bf2028bd182b2e07ab81e6e727a5d864a069f619281067c5d94029d098106aaf2b619681065b4287f678677004e4ba01a280a9d4182f079fc283853b742a041b36004d5ce029b91370a5f97cc2afb078edae55b828280a6981dbf53606cedbcdbe89e01e67720067b06060b41ea70689800a6e04d0ee1cdc4d8287d0a5f57c82afa078e829a1401fe76230ad881ff96b80631bd07407ad9ae81b3a0a68c1e38061b01fbf129008543004c0a2d1be0b07c8ca06a8c1b313b62e90abf41c73333074fffb618a41b5d874a06d7619281079e01ea2663067901b3006ccad93646c10a0c01866062cc1e21008410305abffb604241266753d81b0419fd00db756041823004b01fbd0658818e26ba6bb00eb44a5cb04ac1a41e2d0a1c81eab0a5c9abc1b2f5e70abbc1e2f0a5d8507ef17e002e14c016ed0054302042978060fc2a3a07807e841aa50fc32811bbc1a2f0a2b8183e074841a7906ca432dd4201066e88b96e09b83a41a766b7062f803a91250a6a5ca049c286e0a5b978c2aeb078adaa429720a5d01941ea7060f42a3807607dfc1aa30fa069edad029af0a1d81ff25fb5a85f1141ef5081a2d6ad6366ed5b6060f16dc1b2733e001db0 0x10eda538045dc1f78a5b864a041ab800a542205ad83a4294022532b00890ddc02233a200888e8c02213aa00880eec01ff3bc007f8ef001fd3e8007ecfd801fb6f8007e9c8001f9722007e1d9c01f777101fdfb6be62c101fd5eb407f4ed7f96b0407f2edaf94b0407f03a801fbdf98046fdb6f94b0401eb06f9c01ea061c401e906f9c01e806fa001e7062ec01e6062b001e54b10079018ba0078c1be5007881a71007841a710078118818f6006fd7f401bc5f0006ec1be9006e99f401b92fb006e41bf6006e21d6a52c1006d968801b4a5b943a040436627006cdf9801b21a7006bd9b401af65a942a0401ad062d001ac57f01eb41df201eb01df901eac1e2601ea81e2701ea41e3e01ea01e6f01e9c1eaa0109c1eef01e941f2801e901f2b01e8c1f7001e88ec400a0804f800a0816c8007ffc1a69001ffe069e0007fb8bfc03fd00dba640403fb00dba610403f92e6002a6100b985204007fd402a59581002a6f534002a6e330001ff000a97420403f000db6450403ee00db6430400a99dfbc01684780029ea6ea00595da029e91670a5079a520085434041801ff70adc828290a2b429ad6220aca81e6a6e80731ed0a6cc29b507b981fbe06b881fef139069b0021d4c010087547041eaa67506d8819720c1eb40086545057c436e107200589fb41828268078c89e5b8403e31610a6a029ae))) (cond (Nat.blt j 43) (cond (Nat.blt j 41) 0x5de01e000e70aab0e98fe41f7506306be829aa0a22af06decab800a3d43a439c019508413a806bf81bb3069c4190287907e9c18000828ba06ef82981c2606cc41b68006c03e028b906ef428ea2340adc85fc2881fe15c28a10a1dd40aec41b670a9a133a606ec41a6f3002e1d5c106ed029829af06ce5a80a7a006db1e902c240a1c1e942ec2860067fc2b5fe9caa1ed90a810780f40f20737a86b37a90720a1ac47e906dcdec5ee1ecea16e4ac10c852180400a38dea01836ca8d65b04182decbf94b0419e60ec853806172d0a8100c94196c0a8d01c11b802291a53028760a2fc2b670ed0a1b0920dec1ba606bc41a64541b02ba60a8f45d01dc28e7069b020a88d1ec3d42a37008a0690b0a1d428be0ad983b0286b20737a06e941af00698d406b069ac28e60ba06e9c2be11730b0fa5950424107ed01d428ac06ec01b6007b802bf80a19018b40af53f06f79fb818bf0b85418041a750a8d0036e1541a7b643a05fb41a839aa32d968106377c6400adbc1c81d029b6366002bba0ae801eb822006cd41afd07aea5d4842410a0f41ac1c4f06f8c3b61d60106237578fd4dd829ab005a41fab0a5c82a7207b0afbc2983904943d839598828fc09e981afa0ad9c1a01f710a4a9cf018c01fd07ad019a506de02aa10a9dc28b30a5c42a7107a0afb829438dba03b69ce010b0d428ec1362b0 (cond (Nat.blt j 42) 0x4bf41b2f070c82d594e486c1060ac1ff5061f83c02b3c0a3753d92b057a728f64ac1caed75a0429bd774061b40149902d41be506d8029e000dba85042c60074c829e107e80192a83a762a041f7906df9d4ea4ac10a58402600a6d029300a3d828e506fa46f0d0a5981c2d142c3d0a2b41dfd07df42aba0aad01f7506c885e81bbd081e7906f841c317fa0a4e07bc1b732637fd0f87370768da90ad85dcbec7c8293e2b707f9c29b21a37aa07ecdeac8a83b1bf4023f0a6cc40b0f01f7c1bb0a2b02ab306c841bbc0a4bcc0a5941dfc07dd05e41fbc0a3d41c2e0709028fd3e10c3b4f8c1ae9069e82b71064f01ba22b52b60a6c5fd0206889db58944b5cf43ac00aac828f4070b429b20a106ee41a0fa53b019e806d901a730799c2c3f0748c3a9fc829a20029b1082c3a07de86e428aa0aac41aff282963077e81f7207ee828e206f98292d23d07bd0185a847b019e507f80293b076801e2406ee07d87c4ec11a43a4023c241c210ec0f91b81200a3c829b00afd48081ef306ce01ad0a428270a70ac07f06edc293a78296a1310a7a1ee4182c14287f06db0ec82e0ecc287907b0070a3e428e0201c280eb181aaa0a3c41c2a23b070803e06dc3fc1be40a6bc1b6e3a03bf06b961f659681102ba50a09428818e707d0c287d06da81a90c01b6b3b0064dc29e60ecb538041d74069d0ec02876 0x10040a6f41882afb0a8944842c7207ee01d7607ae819bd07fd019e506798293b0ace01c2a067b41f32062a4036ea0c10b80e4064d44a04f82be306289cf0186e0ec7270a9c02a2e12c00a5211041870669061d01d3a061e4041f27e0c384206ee82b3e06ae42a802cf789f42bb70a8c429eb3e20a3d02a2b06e8c1b63073b8f8428ea00a749f0606ee0036e9cc10aedc2bb50ae8c2ba10a8bc29e900da8740402a1958107cc828f000dba8704192506df81ae7073a42bc28e50090afd02aab6029a7082b3f0a884297b06fe83e02a02c680e507eb819b9066e000acd829a6201ab10a20a2dc29300ace172760bd0c2c2f0a9062c42aa60a8921e990e810e10a4d54c9306ce8299cb02882f41922002549d028e107a941b3b46d102a2a0a4c81d7f07195f91f942a3e0b1d4015427306e98ae8f9c021d4d010ade01bf50add02aa206eb81bef0a7d82941aad0a2fc1ea3072e76e9942410875428051e02c710a39df8429b801026f07c9851019f70e006fc01b6b3428ba07a8829370a6bf6e9882410add9d4e98ac106ea4296d0020afac1f2507c8cd26c0ac8c1be706fd41b3146f062c840a5b0297006ea02cc18a60a7e81b3206ac5ef02dc28b906da000afa81f2407c88c0abcc9ac2ca40ab8c2abf202e1d5201067c82bbb0ac841bf306cbc18b000a86520429690a5b41ba50b00628c29f7)) (cond (Nat.blt j 44) 0x106fe029f87c2b360a9804f02cad07fcc1db11765264e473a952a0421d0c2017a013e76c43a520a054a82a6f002b60ca6d95b076e9946410af982b261630100671630af9c20a0f019fd0a0f81d980acbcad41bf10a8e44d42ca607fb01b7b4370a7ec2973076b81ca61c00755c2b2e2b406fc02a381340b2941feb13c0a7c05c82bf70b1bc2a7e062d84884802aa43051819f8770071fc19f9589061fc36b4075be1ce98ac167d0a5cc4fc3ddce8196800d0732b206fb950acb02a361320b28c1fe90a9f048070e50a0bc1a2a169062d03f82a600640b0bc2ae6dba632904f9c90075422042bfd67806ec82c6b0875438041c7a061f5dac4dc18a00a8bf1f6596817fe061c5dac4e818a4068a41b730a6a0296e853a92b041a271af062ac1c2e0c00add029b0067b819ed005836ebe5ac10e4062a4187f06290006a302b230a8b418ab0f50a8dc2c640a6a42b216caa41cf80c29690fe2f07eb070b01c281ae66e0f00bc0a88c1d626731354b57664f253a420a042a3e07fbc0642b6706b883d01a0a0ac842a2b1270b1e01fbe0a69c2c240aaeca9c1b6c0bb7bc0a6ac2c019e80019c90ac80a981be20a8a84982c7707ef580ad981ae10a6982c230aae82b3d07084efc1b6b0b70f400b86560402ea14c10847b90f10ad0b80679429a80151310aed4190a8c28300a0a81b6900a85420429e8 (cond (Nat.blt j 45) 0x42cb616a16800db843042cf70a5842a30066c458c6b18f05b81ee74a27fe6265f70a8817d85b418350a8b002ce16e0a3bae9764ec1169060d829f6065845b02afe0a8b85f52e818610a4fc58401c5bc020c070d8020b1e70090b4d002470075434040202ae50080abe00202b330070acd00182b350050add00102cb20030b2cc0082cfe00bc82cc2901d440b0b82c2c0afe02aa60a9802a221ac238437476060981c02aa006fe02a550a0106edc1cba13d13e174062d018e4064981b2c12c17d06cc84991e9d4b646c101c6c287c120081c7200bb9b68287b0ff071b42a680710ada02bc1c2a0a9c85b82cbf1760ad982b76121062e470a9ba0f298a810d7605cc1eb607a885c7d964a040102a6b06e0ad942b0bac1c270a9bc5ac2cbc1731326170a1e050a8c460fc071a82a650b3b02a270ad8d3cd01770a3a94e01e66c7d654a060f1d0a81001ac2b620a92e8070902a6c1680b2e45c04bd550287500a6540042a2dba5d92b042b6e062c83dd68c2a2207ff41dbb0aa8018be076842ba10ed743804252f285c41e326af209060a800670acd82b3e0a52e4070802a681640b2d45b01d7100cb730042ba340f0a1c03d168802e1cdc1062b5cf298a81075f03d05a82a7b0ace54a76e994a412c952307aa6e8b546c10f1008742404029c84c106088007d0ad90af018a82480a1a43b55e42a74 0x1004082b6b00464036e90410030ab07dc400d71bc00222800219c5bf00229ce000c23c197a0045c1cfb0047dccc011b6f20044c80a11a600507a1eb0041e900407a1eb00507d077a80142a320040a8e400c2c270043596f100469872c0055c1e1bd00147d0014d51be40148a80241d029a60080b4e40201c829aa009441a760080b3f80207bc020a07b900241a06c40201a06fc01c1981dab0060b1ec0181a429a900706836400770b007072f80182a3e0050a9e40102ae20031ea0020aff8059806055d7d92c80aee42a250a7ac29ba075e06b41d701a71a5072f86dc29a20b3e82cf80b39829786240b3b9abc6f02d284760a5c82ceaa76d93b0696d90e811bb1bf17406ff42b671791f31ad1760cb651804036e104175cb63a04f845bc29fe063f1a9818e76ec7ae865d91b044f81cb01a2071c1a9006443351751b9071a82a2e0806115dd6990e81075ec2ce50a5e405841e80c29fb3321b6082d280a5e0286806fc81e340ab8405431e70829fa1710a8e86ec1bf2078dc7b87bc296d0acc081af00a5114c1d6c0759029760a5b02ce206fc42cbe17a06fcc4e05b0038c2934900a8d82a380abf02c300b1987901ee9061e0025d51410098545046ac29730a5ac296906fb81bef0b2f42cbb1711770a7905b840a7d85fa96dd0e8106fbc2ce8))))))

theorem ok : empty (outer blk 46 700 47 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 46 700 47 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
    · revert c8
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,true)],[(2526,false),(567,false)],[(2526,false)],[(291,false)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003a81d94c201003a01d948201004ec03b6e901001f003b2e901001e80372e801002a803fb6541002a0900edc94040084002944c003b6e5010028c03b6e44100000013c100edc8204012900edb8604012700edb8404006800cba8604006600cba8404044032e610100188032e9d0100f00ba97304078032e998101c00cba6404006c00ed96504006100cb9640407c02ea58c100f7402e6194100f6c02e5d941002a802e1d941002a002e1d8410029802a1d9410029002a1d8c10028802a1d841002801c40261d941001f81bc0261d8c100000017c100cba540404403b65541001a00261d5c1001980261d5410000002bc100b965204078029d948101c00976500401003b6514100000033c100ed943040600261d1c100194021d91410018c021d90c100f00765460403401d951010000000fc100a98360402c0261cdc1018008763704058021d8d410000000bc10076536040000001f040261c941001c00250c8c1001b801d0c8c1001b001d0c841001a80190c841001a00150c8c1001980150c84100000003c10087613040600250c5410160094313040500190c5410120064311040400150c4410060064215040100190844100000027c1005421104038018c854100c006321304028014c84c100828010c8541008004320504018010c80c100000037c10032103040000007f0400001bc1 0x10ecba88040145a0036ea4410031790021a2007d46d832ea62010059c3fb71e01009bc3fb6de010058c3b729e01009ac3b6e9e01006b03f2e9e01006a83b2e9e01004ec3b721e010098c3b6e1e010069032ea1e01008fc3fb6da01008f43b6e9a01004c43b721a01008e43b6e1a01005e832ea1a01004ac3fb71601008cc3fb6d6010049c3b729601008bc3b6e9601005c03f2e9601005b83b2e9601008a43b6e1601005a832ea1601003ec3b71d6010088c3b6dd6010059032e9d601007fc3b6d96010058032e996010059c32e59601006903b1d96010068832dd960100680329d9601007cc3fb6d201004d03f2e9201007bc3b6e1201007b43b6dd201004b832e9d201007a43b6d9201004a832e99201004c432e592010049832e95201005b02dd95201005a829d95201004803f2e8e01006ec3b6e0e01003f032ea0e01006dc3b6dce01003e032e9ce01006cc3b6d8e01003d032e98e01006bc3b6d4e01003c032e94e01004d82dd94e01004d029d94e010069c3b6d0e01003a032e90e01004b81d950e01006843fb6ca01005fc3b6e0a010038032ea0a01005ec3b6dca01002f032e9ca01002e832e98a01005d43b6d4a01002d832e94a01003f029d94a01002c832e90a01003e01d950a01002b832e8ca01003d01d94ca01002a832e98601003c01d9506010029832e88601003b029d94201) (cond (Nat.blt j 3) 0x13a0db5321904037eba5321904037cb85321904037a9853219040378b753219040376a7532190403749753219040372b653219040370965321904036e370fe4321904036c36eed4321904036a36cdb4321904036836af943219040366368e943219040364366d943219040362364c943219040360362b94321904033e360b84321904033c33e984321904033a33cb74321904033833aa7432190403363389743219040334336f643219040332334e643219040330332b64321904032e330a64321904032c32e964321904032a32c764321904032832af543219040326328e543219040324326d543219040322324a54321904032032295432190402fe3206543219040274fed9609040272fed9509040270fed94090400a7dba940904026ced964090402b22a3987640904023198654090402f0fe432090402ee9643209040262fed91090401bbfeb9109040067dcb9109040075dba910904023aed961090402a02719876109040236ed9510904026d98751090401fb9865109040230ed9410904026798741090401f5986410904026398731090401f198631090402ae2b0f4321090402ac2aee4321090402aa2ac94321090402a82aa64321090402a62a854321090402a70fedba80401e80fecba80401e61790edcba80401770fedc8804027f0fedb8804027d0edba880401be0fcba880401bc 0x4042afed9649040231dcb86490403f1426ed9764904046ced8764904046adb87649040468439f987649040466437e9876490403fcfed9549040233dba95490403f8ed975490401ffdcb65490403f4ed965490403bbe9865490403f0fed96390403eefed96290401f5fdcb9190401fffeda919040221fdba9190403e6fed96190401eddcb86190403ad3e2ed97619040428dc87619040426db876190403bcfed95190401e3dcb95190401f1dba95190403b6ed965190403b4fed94190401bbdcb94190401e9dba94190403aeed96419040375e9864190403f23e398764190403e1987541904036f98654190403a4fed93190401bbdba93190403a0ed963190403e63b798763190403b598753190403639865319040378fed92190401afdba921904017ddcb6219040372ed962190403b83a998762190403a7987521904033598652190403e3fed42190403e1dba42190403bf366ed942190403bded842190403bbdb842190403b937998742190403b7ed642190403b532598642190403b396542190403e0dba32190403befe932190403bc334ed932190403ba2abdc932190403b82acdb932190403b6dc732190403b4db732190403b236398732190403b0ed632190403aedb632190403acda632190403aaca632190403a8ba632190403a6f9632190403a4e9632190403a22e39863219040)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x101790cae5068101789ccaa46c1017818caa46c1016f94caa46c1016f16f90caa46c100daa0aa5868100da1caa5868100d994aa5868100d916d0caa58681016c8caa18681016850a9d8681016b8ca9d8681016b0ca994681016a8ca9d0681016a0ca99068101698ca950681014d61ca586c10168a0ca586c101681cca586c1015f96810ca586c1012f6192546c1014ae1ca546c1015e20ca546c1015d98ca546c1015d15d90ca546c1014c948e1da506c1014861d6506c1012be196506c1013f61ce506c1012ae18e506c1013e61ca506c10129e18a506c1015920ca506c101589cca506c1015818ca506c1014f94ca506c1014f14f90ca486c1014e8ca150681014e14c9d86c1014d94e10c9d86c1014d14d90c9d46c1013814c8c9d94681014c0c9d90681014b8c9d50681014b14b90c9946c1014a94c9906c1011dd4ae5828100ad8caa58281014990ca582c1013892ce1da502c10118618e502c1012be1ca502c1010f618a502c1010ee186502c1013e0c86502c10129e1d6442c1010d6196442c1010ce192442c1010c618a442c1013c10ca442c1011e8c9d94281013a8c85902c1013a90c9842c101398c85502c1013990c9442c1010950ebfb65da410128098772e1da41011fb6ea1da41011f11b50d3b661da41010cbfb659641008e7f72e52410098ffb6a524100997f6ea5241 0x1011ef2e3652c1011e72df652c1011df2db652c101ad21db652c1011cf2d7652c101286ea7552c1008ceeb661281011b72f65928101aaa1dae52c1018dea2e59281018d61ee59281018ce96e59281018c616e59281018bdd6e59281019fa1daa52c1011b21ea59281011a9d6a59281019a61d6592c1019d999e1da552c1018b3b67d0ec1018ab65f90ec1018a365b90ec1010bf2e364ec1010b72df58ec1010af2e750ec1010e6ea750ec10109f2e350ec1010972db50ec10108f2f650e81019821db24ec101791d72e8e81016c696e5ce81017a69ee58e810179e1ee58e810179616e58e810178dd6e58e810108a16a58e8101081d6a58e81018b97fe1da50ec1017f61d650ec1016ae19650ec1017e61e550e8100f9f2e364ac100f972db50ac1016c69ee58a81016be96e58a81019810ee18a8100fb21ea58a8100faa16a58a8100fa1d6a58a8100f9a0ea58a8100f91cea58a8100f894ea58a8100f818c90ea58a81018c10ea18a81018b90e9d8a81017a96ee1da50ac1016e61d650ac1016d18a10dd94a81017d710b646c1017ced0b646c1017c610b646c1017f98810cb646c100df72e7506c1004fecb660681017e20cae46c1017d9ccae46c1017d18cae46c1017c94cae46c1017c17c90cae46c1014f5d2e58681014ed4ee58681014e5cae58681014dd4ae58681014d5798cae58681) (cond (Nat.blt j 7) 0x13be694e0a015f98d50bd795d8d28cd392ac6855dccc56a4ee53ec3cd3a59bcdcc2a594e010be2e40a753280571a14c60a76328042a58ca01dba7649044e949d9068153d3002fe326410a04a52f752941b0405735744a1402a5d0e0162a4245ba738478ba5d43b040294c98156a32457c00964310402590cc15384ae2b40fd963804294842013a00a96548042b52fc29d50e011240a87528042a1d4e010b8bad975a05d4a586c14644f60a5320804bbc00097431049fc3f65ce0136a00daf21f592c127c0a874380405e20e24745382f256a0fa8438043ea1ce0100fa87406ea3652c13fa7200fa7328050fee9f50ec100bb72ff6628101ea72bb6e28101d9361fa5ac101e972bb6da8101e8f23b6da8101e86a3b6da8101dff1fb6da8101df69fb6da8101dedce21fb6da81013df2e365ac1013d72df65ac101ccb21f65ac101cc2e1f65ac101ad1cba1f2e9a8101aeea32e5a8101ae69f2e5a8101addca21f2e5a8101ad5c9aa1ee5ac1013972e3656c10138f2db656c1013872df596c1012ff2f65d681012f72f61d681012ef2f659681012e72f61968101b92eb5d9681019ea1f2e968101a86a2e59681019fe9ee59681019f61ee59681012f21ea59681012af72fe52c101a83b67d92c1019fbb67d52c1019f365bb52c1019eb65f992c1019e3657992c101abe61f952c1019d365b952c1 (cond (Nat.blt j 8) 0x5ba9590000ba873061ea50e817671770cb87280558a1e94ca811fd3273e387a953a0404752397b74f74ff496fd79d7dd89402a1c8816cbe82a18ca010cb721806e1b50ec1200194c8410a86528045076210804bdadf618a810cb86280472005b33736b95690075ea6f20c75328047b71f6196810cb86580761b90ec1cbfed8a0405ae6641c249f526016fc62d89d6b433fb063d96fe4b041e1388e885f8c81c016f96f56ad9d51bd89447a34e306d06e4615b73715e95ff6169d3f4c8c1c8fc41cc3fd4c41d05dc1d41d8207936756f56d2f907806c07712d012b9d4e50ac12f5103bcf8c05bb196a16d0db98f13899c875e66225fc2094e42ae284d96f94b055a543632ff0753ed4ab06f0fb0fcb538054b01bc5c81c52d8bc83b0f8005a563b4395ff18866f155fc1b138d6c578c962ea365ac14fc6ba64a4341342cc3405a30785af3696394376374bd66d00ba431057817f0ebad943a06e97652c157a4be2a600a5436040295098106522eb65928142a3f65a814f46b2442a190e0142b12bbad865a043fb61e01d86e94b0405aa00d9645054e033322ee0643bc783a93f1f1620614a62e214ec005a85a763f4395ef76d4ad5d8542a590e0114f88a0a97528043f65d6013682e6382a5cca016058d5a405ea7684a8492c06996b98eaeb658e81ba7d96b06eb65968166b1829d90e014a02b0 0x1101cc20fa6283a00750ee0a4778372334018ec186000a863205cc36e99524167112756d737243d13a7b619524172a73a652a05f0b73208040194dd29c183a63d16963566d0cb873804032e1d017949419f6e1952410673765fe47e0f01f81206785660af0a865380404e62aa570266060a15a18e05918c001d8c8010e8181883a84fdcf5c8500075326044081a81c19d18982ac1dc1c8db01d01e4056d263063062b47ec182556562d6356755f947900954170501f2063672542a41c81c0062b56b2610e40e67390b76328044e81811f0182f00654130509c182307c7ad0641373ef0610b86328054f81a81d57d1501fb589dffd4fc3a52f4025908c156623c060818b84e8025d91c15730b87438055f01dd8f19b02e42dd90a010764208042d44c9cc1bd002e9d58100a75310402e1d48127b40025904c15ea46a004210105cea50a814cf41a6620790a246cdb8641904c8c4581b53ed86419054c0286df618e810664fb3c646f7336fd20ee495bf014e08b92b81a0032e19010cb8638052988c032d94a014f77332cc9504281db6541905cb5bdc025508c13b200d9544056dc05f07e85280b20a44a626a5302267ea5f81240636283640764108042e1cca010cb7328056e6df658e813300763208047631341a178d684f501d48420100fe94504f327652941b042e194a014b2ffa62813f016c)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x44b8187506806a141ad5d441350ff07a0620fd875d93b06e1b652c106b13146112866b6f136f21e84a0018706be29bfad7650e815e75ab06573d5e300db9410402e50d8100ba93305ab86e82897d028d7f9a9b61fa52c112e06412b784886cdbada87a643a061d6a4ec1ba6d94b04189de10e0d9998804696b35f96a16f5061e57854dd6e4adcbec194186977b18186e00d98520402a5d4810fed85805c904c45e44cc4dd4e9d8a814ef47561c695bcf85f66913b01dd9ec018645bc2b2061d16d14c818760ef67c404d44bdc886060806a9189400ba855041d002a1d4815002a148812b12f55a30e66715af0b00b1e985219042cc02ad06e1a767f1ab2f10690aa67727300a953005ab82d4b2ae2f20cb753806df65968109ae83c4c0b8382e95f8391ec8ab802a90a967326f6bb0b187a932a061e98ca815ff4bd3fdba6d43b054ca502c10a67fd7ad0a807bb65d43b0405235ad6751a166d6a556f11a6c32e1d60107753e2a40a00a13b06384b80aa53a942a05ac4b0e81290f1071015b018625a20bd66a6be7ee0bc1780e7ba8d43b042e190e0100a8530055c432d4ca01b5d863a06d7658e8106b3a85640096323058bc58d4ac486d761ce810753208054cdd6a18e810a7320805b96e9f64ec10018355754f30b063d0f10ff5c18625ef4af394fcfdc97e10af0ba43512eb61d6817322b8 0x10e41245f175a842a05d6a10e811b20cb7528044fedf619681b75d94b056d95f04c81d504201062cf2ffb5a81ed841090532040753108054ea106810050a5310805686df594e811c06a14bd21b8c06f072a631a04582df594a81d65e93b07597a52c106181ff0014c404167b6bdb7d954a040062e418bb301d5bf48a43c598c3c96c4026191c163c66c6fa2261676f476800cb87604187b27f2c88c9f469a9ee10e812c3a418e6064815c0ca1df1bb18c29ae10e81a6b742a04b0a63108042988420123c6e057a060894a9cc681b5d762a042d4842010018b06fe77e62406a0630640656f21fe0e66380e766213d6ea7325ec5e055f908e05f85acd7e00693059c5c01803d47cbfed7a047e5f942dd90e015fc0096535054e53975dba52c11b442a1a4121fe941090406f8062a9bf01917998f1b91bb07e03818c8385de17f9d79f72c5ba3def859477ba063185845a84dda0ef13611691dd03e2ddb652c173a642a045dded05d40b7d943a043a17f85a400618dc942b1c0178002990d0100a86300402a58c0100ba631040299504100ba83504f99ef1bf93f18f21ea5528100187c59af87a82c98902cd5c9ad9bb9bf875bc53a742a05de6e9f652c1636060f1ce9ee178ad97652c17c18179c02994c010cb6538056ac183d016c906286b81e41236b0724063b80194c88100a54340402194d41) (cond (Nat.blt j 12) 0x4cecef4e94694193e08754380469cba1ed86ccd38cc84d85e64b0478432e14a0138367873012e52a0147a5319dc4b54a5cbe14a586c146cb7d852a046c00064c1df5df1da914819bb5f43be061b0f707ddaf13896c002a595012316ef0a9543804bb019b35e40097643046e9dbddfc01d9058172a5a4db7410905484588cb5eaeea3656c10a8543804c945060d5fa4ecc394cb4ddc5dc19307c48d9b6df614e810cb853807b61506411b201dc9cfc61c19b05e93b306184476757d13c1ec7234fb4b75a52276e5066a96edac46c9eccda4acc4848a18c4cac4b06c761f992c10fd1230b532080418373af01aa92aaeb65d28157501db5ce9dc840a9641806df6592811bc066a4183a5e43b01eb06381fd0a6a40018fd063edcfc9adcdddbddfc4cc191abda959fc2dc1b818df9c907528b16d16b0787314674ed6f73ff060e57adb060ec29480cb8438043ad7c050b506391f8058996a10a81652a91b048b45addea1d690ac10018f80c2c9de9da84b9a81e101a5aa9f881c05168185981cd1896060d8281cb1cc879c795ee0196e73a26607475a642a046b85a06dc29c6844ed7844f40063d018f60b077876812c67e7032dd0e010666a77bf06d00764340459001d8c88116106e43d44183107b699ac03a61141726065899d2df610e8172b1e01be7b1060e45f818af2b517d2391662245e3 0x4aa0a983888981dc5e5c063a1d4a20018bd060cd1f4f95f0b82108042e14ca017ee35d4a817c9f407e17e223c7217af076077068818e508c18b10742703316a10d5addc51fd2cc18ebbad973a0407e023a6ff220203941d14957cc9d5ccc193d3c19e96a126418bc47d75e64b04193406e074067dd8a019fd6367b410ba8187a060b0fe8ef82e0c820122e35d4e814f601ef01c08d94857bc9c5cbc19392c19e567d26000d65350432ec0b7543804dcc192f0697a706f067e18c4fec18a906c6f96651fa7ad7fb27b2792720b54f31f906b06a16601ee1ee48cdbe1e981b41b819f76303fa062a01ac99cca13f97b09b9cb01936219907e5fe9d5892fa26f37236a132193c8586d765ce81119dd2a4591d9d584214c820185a743a0418235692773610661381f501ed1ed5906922f4fa5e826a72848bd89acd984b93b8032dd50113c07a36d77d069067c98acf8c29c842017a0064c02a590a0163dba7d64b0419e95fa3a83f20628018c1c1bc08fcc807c5e99ed9fc018a41b216053a7604a447e4384364340bf00cb7240429d042010cb210805d9d0940261044115fe9580cd89b8ce04bc7b1d13fc5d872a0418ad0c52108054aa1068100ea2169cca810b853180421484201b8d975a048fc07a47a31fe6e3613a56dc92396f728bd59066f17b419e25fb76d1e4771061fc18637f73e10f3)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x419e542e472060f06d88b4da15602a614a506c1528641a05f836ea192412b1237001825060902e497b4749f5aa11b1223b67c66037a770063d97e8aa55b1e88019500c13717292647f9060a57ad83672821d50201087532804cb47537641a04186e43807c0a12aa409f039c214c42015f11c018c40c1261009631405c84efc07fd7fc282c55638372768063b97c8a85590da9c888f5fa9fc818221d2d93a818f833e2e52b32a2b75d43b0452285e3402a1cca01326063c818684b20745c1d8a909d838595eccbfd97a043fc8f35d790ec16fc01fddfe02b1027072563336d763063a57b49f14fc24b1063ccce49f4ff49d419ef4e7065a56a4cdc7e0b01fddfd82acf26f67a43e108b59b98c8db1d8818e85ec27b53e0872108041910ad0941829061a4cd45950bc2a14ca01066bc301fd02a0c7717b957b3b527b0029cb3606f87e8b85d43b048c9fd47d831c84201073c7d852a041c0ae48bc8cb61790ec16f201fb9f8c288633b6f3b87d43b05da88b5ee8182c00a8750045b8183f2b522b3b7a7b832a048b5bb8eb361f90ec127117c571063ad84a54b70607c07e97e807d065988a5ed9ef1ef8182807e6098c1a270688419f26747b272852e6606326aa5fc42a26d27e062e0f73c07b27733844193e0ee3ae2fa3e03f80784173a22c81a100a7322055c418f1777bad753a052d1480257a 0x1069881a685b37330a9320804cb82a0c820172b5b9064f69db652c16a657457e0b865380402e60c01630064a08a58d8071a5af72d0699c02a1cd0117f064c002a1cc81064ac26a156b57b461062c4bd02b14bc19750019af18fa0fca96e1ce81062bc6daeb61ce81532065c80066b165af7270698c4a56a5f9d7bc1a34068d81aad6e106a9001d9080106980bc818222c036e50c13e33ed0ed875804de802e1cc81fed8649047ac19201ef16e0658832dd8a013bb00ba741054add06815272f4065a696dd0a81bad863a0418a300183d2c96fc068e03f81aa26b6327620a0568d5f5eed78c3c57eded59c58ca502c1732940b056bd4e45850d4c9d84281370062916c07858802887cc193833400ba861054ae186814f62eb0658296e18a812b5061ec00d7900081973001833061d018282730e706b66e3a877e064918a0add5e846f2574007532204021d4d415f81eb2705f61bd3661b90018300e406837d73566b2a82707fd51efc706685784be578c8c09c9cccfc442b71431a40628cbe06fc29cc42012ba5347e800182e0e249ef41989b852f72707313ef0a9630804018c40412b36673a1777063f5884ac15cc197d36b60a91ce419e84311b90f82b7853941b05f900066ec182a0be0622a26ad4715c981a85994dfddd418fb5ff2ae571009865304dd9cb9cd9fd9ff89988f052351ab43e) (cond (Nat.blt j 16) 0x13a03a24a300986e94c824157b532910b04192c061d00068a82d02c828418de941ec19a506b8469c1af10b534c2489850c183b6e1732960b058c13d819ee064a8494008186966d471061d419293643355a5067a400b10689dc88d94d8c19280c4666061a855158019a4002c01a2607d0678d8a5b943a0696d90e816630619c036e44c1414f019a00018be77d0ad75a873a0402a1d5810e806b9c01d50d0100753200576f9327640a041ab417a00a5324043a94ca010ca53280403a9d50100ca75404a10cb8cd8dd5bbceaceec3632910b058c92b88e418fe3ae209b40062c8281dc41aad007643005bc06dccadbb0eb85c0183c060e14b2d93646c1065b616d90e81b74d91b0418f9327410a06e1f652c1061a49988c8e9c006ae019b206ad81874060c18d0cfc0259514143b063ec5066a44b5d964a04f8032d50e01001d41cdff1aa97d0d847b0ee88bc0060dd7854bd4add8681060d0e884ec5900072763069f581b60659d9281aba5e500a6430041a73069bd9b0197200875410492953c63ff483b61ce01065b3fb6152415e70d8532804021d4dc15c006b73c4520d6f99984150281a761af0658018b0069e04f9fd818c21bc0611a40a93bc001a8187c7f55eb6b173b4110da8738056f1993b6be62c10eda73804c19fe16e14c9902c1532760b04beccbd946502c1577327510a0400625b5 (cond (Nat.blt j 17) 0x4183506884fc10d5eccac433f91f787b954a048bc3d019f40049002dd0c416725a0437520a0419f1b75d91b0594a442c1062e400ff069d419312c2b8a0ec7f00e506c9402a50c01067fd3fc85bb7333a1065d41c0fac3650c201066f839019ee065881b2a1f006dd1ea0f911b91985062886e93a13802a12f8f9c19a00a7065e99a079419f443006cf96b94edd0a812e8733062e5edd4ee18a813ee6ae437620a040064acf811b0187e3e1001a6e0e506cf16dd3e432cc8201003d8192873d4712f806194e8800f50649c291d981bc3062811c0025900c10618ce8000f3069a5aa8289d901b5f902e819e466406049b6002594041061ec036e54c13c1ae6060901820067b0eed0804061d1ac032e55201062dd946442c1062b18f95f078019be1f9003b9efdb301ae37fd3b806d9ddec2d419bf581821067a4ff4798a327540a0598819f0007543004efe59504241f96541905cfd952442c106f0d865380418a1874d91b07b63e5ac1078001a3b0b2875b94b046f82cc19b30018f50e2072734759e8014c80c17b30a9066cca1cde0ea4196d43542b532610b0418663a9062900258404162b061f4ea95b55c52ac19af0ecb538041836fe96419049a87db2dfa5ac12680018ee009640504025941416353a1423067ac183f065064002e41a7e063ac18606aa6a2009760304dfd0ac1d0183d 0x483384f646e2b82b6001b2d16806af818396b9401d03dc1cc1c4b0627a7078363062d5ed5ee418bf2a04777c18eb069ac182906cf4ff04bc32a1ce0124ccd1e91903b29ce01ca7d96b0419ba068c04c84ac498036dd941060ccac6972dce81430061d818722b242d4f00a083b642a041d508201642910b04006c904fc1ab5060c1ac0706b0ee06a068009641705877d06e339062adeadebc18b527646d5418e1069844941a2f3f23f0066d42a1cc20172046a12c1262f5068b10a9ff14dd90a81426007530204b98b9c1dd94e442c16af0fd7af004e4196b0650e87aa060a81b640ff27d068b84801a2a065f81b6622c06ec1f9019fa459a18f9de9de1db8c4204aa4a2061062f87d93f03913e819bc0e3066d88841a3046c3254661341836ec142dd88201229467004dc1966067e018f0063d0036a44c15e75fd423068dc43b9066b4011ba1c016a5a068d5084ede96e18e81066a804e90cb4308042950c2015754ef6e30669c29d882013e1004b819734e90b72401d95001069b81a66067c82a1d520106df81b6b43b12e7b9060fcadc3061d59ed6a419e531eec18e50ef350e4b2f80a84308050f818700678803fd1fb188d03e419f9001a7f129067a82e140f67fa0ef06cbd50e97f467a3002e50c01314a41a29497940259444173c7687663aa065f81e4fd01ba0241afc060e8025951c1))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x5bed39419b14281806ac67642606b880315b538c19af06d950e10a50e41a77069841aa766736f063c419650a70874308050e9482810019b51a32538019ac06d88187406ec09d81bfa6f412542f7f00096415050d10d41f01a737e17e573a542a04186206a9019242eabad954a06db6552810c87438041a7f0cb6438052c84b41824a63b62b04006d805ec1af1061b01ba826e6ec161162069b04a9fb029c4f029829018de376063c9fa01d418e842f2b37ba42d4aa0ab06b9819f2072135063f81a7e1019340efa76d91b0589d8a58941a69069b41a650fd4ad0ed3664674a76e5332464325864d91b042d49c9bb9fb8006cf449c181f94186913f069a5fa418ef42c42a067bcdcc18e546b060cc28c2912066f41ba526b68d912ac1af7067d51d44a935019ed181b684e987d965a0419fe461061b04464061f9c0a85308057537420a0400e719484006ba41b38061904e41fc4d0489b7e054cfd2981a3e5fe7e4063a909c4e8d470392b1e88f067a0db818e046607e16006990b06e80998c067d89a75b94b042bd0f0187d75b643a050f93fa9721ce81a5cb63a0721f652c10618fabf722814760fea75804006cc05ac1ae1060f1af130770fa07607438195ea81ecd9818b87b87bc06388a8d1e818818ee069b8182c34cdd1f81a3613806dd8dd6196e52c113012b0ea873804384916a28187c 0x1069a2196a4ec100b865204036e19410daf5ae41af742bba4d91b05ea819ae001b6a068dc1a3500db9330419b206099ea09bcecb21764ec1875b93b040321d4010ec8758043fb1d60154008193400306fa00101bf4005067ec2a5d0a01004067e51dc00c1bfe00206ffc0067d079418b606fc8ae01ac1ba452206da019ee3b115e7c75aa7fa070887991dd3e04f41af206ad81a6a5ae00a732105a94193b0629dfddfd4a75a643a057a0d841a6406ae13e018b0062e87c7eda6a0492801e1067c819d3f819ea06e8018280ec72273400a9732051e81ab10019ee1bf062c01953f01b623ab067a01b7e6169197f44714f206ac1a81fc8800dba65041a7b4f3064c43b21ce0100c87320431d90e01ecfdb8a043fb1ce014e00018a906f94aac1c2f793d419e14802588441070c0206ac05006d9c4f3066fd07eb727dba521904d064b0192a401a74dba651904006ca46cc1836141ab400db9230584ef066ec183706dc4c7e7464068dc18a306cd4df81bbf2a5a53b92b041a74064c81ab42fe2194ea4ac10638c1a39525062ac9805815e41927006bd54ec066e01b6e25f911841aa0670065b81a34062f1c802a5fb818a006cc8dec1bbc2a243242e9364ac106494193106ac4bec606a9c5653a42b0418e0068d9488cac21d4c2012ea53a420a041b002f82f90628c1b350019b83c036a50c156d) (cond (Nat.blt j 21) 0x594a906c107a06acd1f55a90901ae107b0c86528055d0037219410fec87807197652c1ecfdb6a043b194a01009adbc01cb3072e4edc1aaa06de01bbaca7d94b04390187f072a41ba306e9c0369908152a641a05ca99068100dba67041b792a33b352787a642a047881aaa00dba85053813a4ee4346f2018f31d2cc5ecbf98b040ecbf96b0490feca780619764ec1caed65a0529594b646c1008f01c01a7b06b841b690b6061c41b79071e41cac7d8dba621904ee5626c3fa4819f4067e86f9c881b3c4be067066c82fce068d063b706a812dd3801a2a008641304388ecbed86a041b74fed841906eb610e81001c88d9aec1b73583a1cca0100873240568c9c53d4972a531a041b6e653d91b06eb590e8187ed65a07fb590641001ba422e06a0a80618c7ed2b41b6932a410a040294c881067ec5f92c55ed2a0c36d87b943a040060832910b05ef92a01b6400a63200402a0c88136f1a7069b0d815f8017e0645ef065f40068d19061225071901b3e20dc81fc1c6f24187c061f81b6207e06ec81ae406ab94e832d94201065e6997652c165a943a04a0c873280419c2953e46901ba40699819ba7b665a910a04efc183137d7ced0db87d93b04006dd18487f81e01c680096311041874061d801d90d8106ce47a5f06ae41aa306cec1af106a954c4196f65b943a040299044165a843a05f4f1520 0x53c36e3e52c106dd3b2fe52c1067950855f3b3f6de8176cb43a041b6f003d81c370f506b90a06bf0ab81ce3170578670064c81ce1067f01a81aba06ce01bfe66a07f65b843a05d6e10e81a5b843a043b2dd6010ecb658048dc0372dd416685a13d4ad90681065a500ecb5280526245000f30f20f40ec2b806fd41c27132063b550ba742804029d0d010da743804329d0e0100a742205969d0e8100dba750558d1c8bf003729dc106f9c1b39071c41be506fad4cd0b802ea190107952e068980299098106b06a9c19e90618d5894cc18a73e0681a673eb63dc76d94b04193873027ecaed87a043b1d8a01478cbed87a058cc1b2506aae96e10a81ecfd87a055b83b294a01d86f94b041935cad865a04006acc2e01be10fd3f006ca42063d59a4a06ba4b57c37b002f82dc2fca8cfbc1b2806f8001d90981067073a831d906014b21c1ce7073941a7a066f08063e8025040c14e83770be068e41a3f5783fe7257670708c1ae506ebd6d41ba13fda62d91b041fc036e90c1242c00321d481431edaf94b04b882ec38c2bc006aa83d13e81e81bb606c91dd8fe4006ab02bc2b89e90e401d4c901360073841cbf069c819b4060b818f2063c12bc03e6114100f9645041a30068d9bf1cf81b780a3dbaf94b0443f477106ec418019bb63e52c1ed6f94b04a0029c1cb206eb01bb0070801afc5a8)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x57891996cd8f721b652c10710ecb728069fb21a8106d72b641a07b23e52c15e006be29d7212c1a7c865a05088197c001c7c13a162069841aff06f06d841b6f2f32c1c3b0c26af066434435066c4dc4e438001c7b13907494bc9af81b6847a3ef4f206052f141841bb4062068981a3e4625bd06306406ec80071e84e0c901d242f16bd06d9d1e41b41b3f241bb5070e41c696b3068fc1afd0758c1c3d06db6996e52c106c9073ed57200db84304036e1141062c1960842810ac06ae6e0b646c10744c3b299601001c731391382fd13106606ce0ba81cff1ac5b4a76b94b05aac196d0618c197f075881973068dc1af506c958e4c06d941b73070e5bc5a95ce402e10c01429710a9d78029cc9014bb36506e840298c98106df09d0029d080142a4355be1819a32e900ba64305a881b9a9028c032d9501b6d843a052bc32d8ca011d6c41c2506b84b9c012e12a071a4bcc49c1cf32e06ac06cd91a1c06cb81cf51a25aa070a01a2e0097641041f1a841963069ac1bf106bac1afb62f0a87428041b68074c01c2a0640ca6438042990420142106af0197a241af00d9e11481b7226a42c5b52e0065f99e8198b888a81ec1c2063ab5d843a052a001212ed3b753c00db84106197652c1065e81df2bb61a815b00feca5806972e0a81001c3d0fb0739cad1a801b2a43c06ff01a221cec52d03b2e1e01 0x107246d06d12d06be81f81bbe06fb01de2072f0dc0a5b4a64b91b042cd9303b29c20174eca8d94b069ee4428122e6240a84108041b37479864b91b06e13646c1067c436e19601006d81bac073c06b86d4de81bb306ad438c1ba36b70aa061fc19af06946406412406bc418e1067f47a41b73076f81db7367076e41cb306f8c1e002a59581431065e0ec41bb4072d83e81b327fe529d6e4ac14fe5ae383b2a1e010eca728072a3656c1ca8d96b050c57e7217652c10c1bb64e80af5e20688a9ed94a81127524126001da6068f01aac074a8edc02e1d541865b93b0614ae46c15b5652b91b043b214a0106fcc6cc4009ecaf96b076dbe52c12032994a0106fbd94ad06c1005ec3bc1b6f6a30eca75804329d4601ecfdbaa05407ffdb41090432a1d60106e921d6d06c1005cc5e85eccfc1a7a0a806da19f01bc1864065d0e429243a41ab6681b38377075f81c785200ca7328051063cc7e99dc0329d8c166606bd81afa06ec92a9fc01c3c7be241ea972d0a81622ec7f96b043ee9f2d96811be5f12bd75cb43a057d03b1d4a0101bd2e365928106de401c1c29fb2da816eb6e106aae1ed90e810059ccc81b3516e1663418370659c1a6d0bb075e019a906cac1ec1b6d06dec1d71071ac1c6f072cc0372e1417266ba63e0efecaf98b05643e07132b0ecb438047a960ea7328041cdb94eb9aec1aa5) (cond (Nat.blt j 25) 0x445ad00fec84047f43fa1d6010089c898fac7fc1d600e6063c01a20078801ab6078c41a6206c984d01bf47280fb423070982e92d42d41b6267f0ad06379de1d104982e1c0c1ba8066816a819c7eca807f54c87d93b049f80074fc88c7f48901bec3e906c903904c81bf27260f9063b819fe0b84b30b306d819f42adc6803b2e101077f41ab3074943b2e1a010790ec86580403b2e081075883b619601074c41b81bff71dc403b2d9010ecb6380449c2bc3f479c1bbb3af078841cfb070ac3801875061c41ce15f700dcb4704197606de818660618056f200dc8670721b50ec11f1172758632a045cd7d01c80074ccef41e23068d2d9764ec10648c1a3f22b06ed40372a14106ff01bf4283faa1e010ea8728043aa1d601875b92b057b41ac3a994a0187c652a07abf71a81c65d43b0406b72665f9267066a75c42b0579c00749403b2e481728066f828418620078c7881f51e01ae91370778c1a790f706eddbac1be914406b9c18610ae06da7fb2e464106fc01962a7cb93a055ac81bc06806c07d0079c7806fceac79803fb2d4106b9439c3cc1be506ecdb9c2e818af066fc1e51d01d01b21a7b643a044c81dbe069d0f841ce6072a1972d0e81a7cb43a061f2d0e8106f9c406d84193b565a75b93b04329d4201060064c41d41900073e46dc6f8e8c1bbc06af83b01bac6e00b3062a019b8 (cond (Nat.blt j 26) 0x1078841be0641950b07fb544241229ba4d51b04043307199dc01db60c032e1c81070ec1961241a7120acc18f9074cc026d26b76e070e88c4ad02074d01bb406ec15e9f901a7466e06580026a26c4300718c8c080c8753805e981b6287a653a04ac5fd41ba55aa76b070dc1deb0096541055d17d01a2e076e99b55f01972069e01a7466a865a94b05ab15e4fbc1d25237063c41c6f00ba913042009901da042a266070ec01d4c8c10a97538041df406cc4df01be1066f41e3763d06ca56008753404192c068f0e7385d7a01e6b1a8064d81a66337079b41a7e06d981b6a229060c8c8cd91df01da606c901baa52206ce83b618e01074a41a7b87b653a057d019832194e015717291b77270ea8538043b194e01a7c653a046cc3b21c2011b4070e42b0373d87a910a041c28068c80069cd7b41c630a800ba865042d2e99506410ca6538040075b41d703fa23623406ff4db81bb3066bc82818ff068bcb064a41a3900dc953041e2e06b881b3806ce81b3c201c64070e81c3c73472e7fc2e1f2552810689d8b41b6f06dec3981cfb7a5865c94b043d4a06bb08e81c7e07081cd0406ca21f194e815e50ea6538046a1be8189c00fd01d6722e06fdc8c01e2906af41c357f76290873208041b3200dcb87041c3500874340418f606898037258c187c964a041b660bd77c87cb63a041ae36f9075a01ab9 0x100ba86305bf5eb8ab01cbc5606bf5eeb85d94b069ed94e811a66604ff068d1ca150681070ded53646c100adcae11f01df2066ac1abb3ac06edc1bbb06efc1d067661ac4b4073841ef5078d5fc41ccde002ea19c106eb8192c06ff81dc1d72075fa1ed50e8112e5e7178331db5f94b04391b81dfbabf6da810bf001caa2b3477078d9ed01dfa0728019c199d06ff07071c01bb6065f01b81aac06d729064f8193c076901d78075c1ca9bdc1baa06ce21e950e8187a542a0428d2c81a2a72a541a041c2d3aa2a0654d91b0499eeb594e81076b40102001ca31402ea5141075c18001ca046e07785406fcdeac1c7779e8d8d43d94981a6d076077c5d7a987c953a0498c19b206ad802a8071f91b1206fc5ea41c7571e858cc3d14901a6b7a7071e41e2b07a2393002a5910100ba941041bf706ad41a3b377cb9ed4b04025500c15f9009541305be50881a2400a9532049672075cdbf128c1d3f07687fb50424172a651a06e97506c142032a510a040071cd184706f99df81c6a45dd98a03a53e41a6000a943404ea81d39101beb5f132a940a06eb654e81075e4043d2b76bd6bc069c81d786f0064e8ca95028137237423006fd49a00071b41dae27743b2ddc1de01c64074f9c881bbe06ee81bb606891fbae9b552c17b700dc94304700a943205ade1f250e81074e01d720652b86ba064c819f6)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x59fd4f81a73061071dcfd01b058ee3594e81328410a0432e0ca01001ceb2f64ba2ee066fc1aef0b20647a40b307a981be31402190d81008654505cf402a18d016a6070b99c01bea062881db076a3bf073c800739d2d8bc9b073e419bb06bac1bf506fe42b8181e801cfb0af07a881bbf1c85c9076bc2068bc1be907295da41cf150ef99dc1b296e2012d4bc41ce60ad0ae07a841bbe7c1cfa06fe061c8076b81bf4681cf85819ba06ba81cae07cb81db06a47e41eb06d901b2a10186600b65410402d950c13c1cf21a84002ee0738cb9da841c6507cac1b61077ec0150800106c981bf01e70a90aa079f41bba6c1cf606fd002195041a85b94b0402a14c810769c54c1cf13d5b41837078cc02e14c81070c81ebc3ef189071a97e81a62842910b041d7f6e163b842a04006fa41bed1a800a6543041cf2729001cb92bd072ecb901dab67706bf41f2106cdc1be71be0769419393ea07e065b41da1341ceb06f8c8c42802841e7406ec42b802a195815642159899435f47b07a817a268a7cb53a040072d8b85294ae41be4281ce81819aa06ae81da07b46b806f801c7e07d07e079c41bae5f4060c89b50e08c558c1db0081ce026f7250778019a2001cb52e007c07d079c01bada7b853a044c999148dabc5e81c72001cb32be4a21c1ce50669c1ab706f841c7b301ce707a07b079b81bab 0x1064d81afa42b072981b624260b46ac068c81a7406ae21ee54e814fe077d55e81d3d831940b041828b8d953a05cae0c68172a0788adf654e8100cc41e6b4f50c1d3007f52d181c7a064c01af44252c9a7b953a053841a3906cec007490cbcca53cc1f54ac4071e0192e06bc81d380eb0ec07afc1bfc2b05af5b006600a8534041deb081e2d2ec068c41b39067841cddc81b275b1067bde95ffc1b67070952d4032d4f107b529081c76064b01af01c2d1dc01a3606ce00074881cff07998cb13c0c98607a528074d41df3076d5edc1c73071ac1ab9061b5ffcda52f5c8c2e4b9aa2e50e8162f077c01d32077e802e1c8810e9ee50e81074a0db9db01b2c078a019f82e7001cfe4ec3283207b306ad41def071bc1ce9076cc7cdab46fd5b01aab7f5067d41cb136e116d9fe47072d41a632cdc0182d001cfc4eb07984bfcc94c98c9c1d41d300e30e407adc1bf40739019fa067c01b2a06c80fec1c01d2e2c1dee076c81db0071b9feaa2e55281b8d954a0432dd0a0100a8432056c57c41de87f4060981df23680b86548041d21a7b954a0418c3a9d0e0100a742405a91fb158c1aa2365072b01a3a72b651a04d981823001cf22f52fd4e10660749019e606bd81c20072e81ac1d260b90ba07ab41bea20185cf5fb8bb01cfc5ab5a06ff62e06200db85506e365968106fc81ba0781869ed50a81) (cond (Nat.blt j 30) 0x41de2103060941d3806be19fc1cf00cb7318059d8186d01bd41d2c181e6e119d4501d072cd39019270b875280406c18e9235065c5ac418a16f4001dbc061a19d98c5fd00074ec1dbb0769459d4d139939402dd4881dc86109059cc1cad0c8643805fc01d2400dc14d1254da81eb707bb5d981f2b072fc1b7b00d9644041c6a832940b050fc1a69069ac192fa8b832a05ca402a0c80106ba41a73079ad9a5f8418790769c1d6b6eaa5b832a069ee18e816ea7f4532078fd652b831a04052c07ea456270a54108043071a81b7243606581fa01d8c42017220698c028cf4d954a41fa60043101049c418b1075fc1d710758d8dd8da9d6e12c1063998e14adef81c7e06e909a41daa0c183673a667b73d91b041abb072fc063d6fb06dd9f880101e3d0040798000c1f3f00207d80052033c07de42a94e16441ca5064ec1aff381d3b31b847cd1a06141dfd077ec01950dc1060a0182e66c73266e63f062b01e2a08182c060f9389addda81bae06dd01f00074bc1e7433a074c0cc8cd13f837b41140a85364eb2f407586e3650e8125af8e0f50f607ba41c265e75bc06307e06998bd50cc1cb60621a2001d2d079c8ce02994d12093a4bc81d3f281d3721af51903d1f983d41ee8070941a75070bde4245bb0639c1b6f060a41c737286b4073ac0079c53eccc4cdc2949074d876bc463222533301ca0 0x10c7631805ef8010c40c1259ca9f2e1a817f62a72bc067801da0073981ce21bd06cf1fbcbc0af4cccda01d60077f81df0c7ed86a04af53e83f698ae46c13b823e75ca62a041c337ba0033bf00763260403bb0a23a6066d81ce027c00ed81f96801f23120681dc29d8c6012894c1f76074a81cbe072d81b829c1b22066e0197c00a86520402ea0cc107898652a831a041b81df3060b9cb01e2175a832a05ec41d7006c988698c281065a41ebdbad932a040076079578072dc19b10f80a86318041d2206be82dd8c6010629418b307cbc5076c57060b419ad060fdddd49d8c681077e0183b075a885d8c28106bfc19637b8b7d932a04007057207a941cb1066adee41bb9073f418257f87aa009652504183707599886502c106bec193f0a86218061b64ca8100ea41b81ac1a95b4e84187c7a007edcad818f6077901da800b843204abd9e8ab539c9cc8bc8fc52ae0608c8ccd063e419a52a200b6436041d640729a9fb61a815ea2f672b631a058f81e7400e90187777b077ad06a8060b81d6100e88dec19559c1a0e8c1f200b87428041d3307badde132af063bc1dbd07684aa59d1384556a667069f41be72e71c1cff0748dff61cf646c1753b91b041be30779c18ab7dbf9ddd4edd0681063b8037e0600610632ab075f41efb774074cc1d35576007631605ce5ad29ee19681060a1fddd6e18e81)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x56dcf80880282e0668d0c15c4236b06dfdb95eadffc7dd49c18fb36e2aa3fd0639c18f1181cbf1c007cfd0903997a50941a43a03a8cc81df206498be58841e245b60a0d5f801c3a42f201da21dea9ff9ea09843f55854071a019761ff1f6007541307721cc64136b77b2a7db8741904fe418e3063b403b29d01072ea9f2d8e81001f390e43ff3f932c077b019205fb5b006de0eecee44a41e260e700fd81f380bf28ff838438d789ee5ab14d85c1952e46c1265079a1590abc8e41e247752b4266758643a04021504c1061d802150d01a7ed65a040214c8813ae122b8d643a040081f750050800b519ebc1c2d4e30609c20658400b60b40b83eb5cfcd6dc3142823070b1eb9388c801df2078061b801d4c4c1061f81e2d060941f6f2f90628d4c5707b2f80b2078e418e57e96f60b106dac1d6f016d4fac1de707db81bea06f801ba606df81aba06a901ab60098631059ec186007bbc34bf060cd8a41e2b077bc2992f01e405b30b13e9283073c81bfa067b01af206bb0182200b8634041fd89c03e50b220be81e280c193a2f4061f820100a54403e30ad0ac3c2c16b96bcbe01dea077f19e5ee5ff8abcb901cb00768819e8070c0b941ce80619c31d8ca0107f8c1ce91e46ac6af00b9431047071c8ce4db88a7297a4ec11c0329d4013be00282528ef82a080ab5aa07c8029c1df707ffc284c 0x106a8dee81b6b061ac6060f9aa0a0a9652804ad81832653941b041e6107ecdc9018a27b6631940b041e6a87a631a04006b623064c018610a0d41e66181dae077e01bae821940b0419f1b8d932a0432e08601017fc19c192c7b307fb41e62081c66060dd8a8585ac4043207dd10e41983ed0e97f83fc3f4192b6e85eb367078e41e27064eccb8ba01d75588079847b4183c7b242977376b7c18b53a67bd4ad71be41db718b849d84c819ab00db643076d904241077d41d370609cea5ca190681060c59ecefd89e9ee14a8117b23034eb0c003e81843d90d5091d991362078d0b829f2e1681066945e49c05ec1b612ff13e6780fc077c404334327d0ac3e01d41f6d5f706491b84d801e20064d0c9cb841d6e62f5e4066c15f8fb4b9418ab077c01d3222d06690183f381db056b06aa81ef600db64104e8c377c2b6063cc54ab063fd5e6d8b646c1280703c50bd0c17d01f6a0f50f256806a9ccf41dfd064c58b1784fa81b3b071dd18c283a071ac8a81ded32457b078f4bc92ae1d6d0ec123d062a818290c8e0a9cab0183a063d018f800feca4048e400f207d9c3c15941e6e2a433a077e96fa1f2d96817fb2b73a23b43b1c8ed65a0418ec0c854380432a14a0113f0018b52ac0629c18e9062c8c92972d8a81001f6042548ff90981a83acccc1df30649d88818f76b42fa2b407584ae01977) (cond (Nat.blt j 34) 0x1181bef0ea7208043066987bcac143222b4065a8bccbd819a007a881c34a7c652a04ad4ad8016506a076981aa03f7065a818ae065b0378197a07f98a90283e075f81cfc07ab01e7087a942a052a41c35065ec1ea73f82a73fa2b43fb003b21ca012ac065e419a14a7079b400aa079d459198c4065c9ceda0660a0e81d7a56e072a81dee061ec02a594810a0c819b707bac1ee9064ac5199cc2821065fc7219fc1a71079ad8e87f818f47f236f07dbed8f506c17660029c585980196f7385c18c2837073c41d7756b0729c1deb07fb41a3f069fc02e988c1201877066d1fac1928087520804021d490166e07da0197a00532020549904281678069a83cc1e646331f75c18ee43407db81f7652a310a06e8f506c1001fc4d41fae079a84d98e1b00db947041d7007f92996d0ec10a0b41d6d07f9c1a2f068d41c3b06595cb8d071f41d7507784740600a65220418ee419c81f68101a6c66c063f81f60065c9cae4c6810ec078f41cab42e9764ec1734001e6463213012f133070dc987b652a059b94071e0b300194c9c1063a41fbd0a09c1d67068bc02e98cc1065881f360fd223070b81dba06399cb4b82b631a05ccc2a08420107ceaa2d8ca81ba7d95b041e34018a91801c81e3c128064dcd071c41b691700a0841d61072fc1d69076d41e6d0cb87180418677bd434061bae3658e8106d8c1a3f (cond (Nat.blt j 35) 0x1071941964064f84d01fb907fbc61c8101a21067ed94e502c107921a530a04007aec1eb812907ae81fff6a91aa0ac0a2801de00a0078d0a070d01e7e069e12de1ee4ca811765b5071841960064e81fb500a972205c86502c10c872180419ba060d4036a4cc107ca5d6a4ca8107dd02924064f01fc21d486016b352a631a0418a107ed01962001ff61a11206a017e077066cc1efd0a306a0a1dc1d31241db70739c1d354418b672d28606ab41be30f31419bd07bfc1ea985a632a0616a50a81060b81c6b071b41f27066ce99750ec14af4214bc4e44b0005e81fef0fa07fc83f05f59f01fc2873076ccd729073066bc1ef90738c0214c90106aa01bbe85b632a041a79062bc1932074be16e50a81063074a8036d08c1062ba1d6d0ac1064f418bf06ed0037251c100dc423041db406ab9feccd4af81972331066b94c41a6e071801eea85b932a042aa97218a81329410a048bad8b506c106be01ef8065e819742e04a30668800b716d67007f983b81ea10a09c3c12b01cc4f89901c6f5a00670668c1eed00b9850055e81cb6077e8197e062899e86007652004192c064a43e818a67ef00b9752041ef207bc018a106ec01a419250649c1e76066a819be6a50a85208041ba3527310a04066a07f802c85a01b41da906a8c28610768540768c1df52c807dfc18b1061d4fe91c1ff0196d065cc196f 0x400831019b2004501ab300414d0cb1e866f0050688c01505ed005441b270052d7b40141eeb00407bf000c1f37003241ae0003202064f40117a00141ff700707bb4196700607bb1e8401c1b7600606e9c0141bbc0056b6071fc011ad41ca60036b407384009acc1ce801ac81ee40a0a04c82d41e3d1a05bf0a9067941f2f4c293307a9c1c6b070f41aa1065ad3802b9f1c1ebb067bc4065ec02a1d50113d0a852180400a095abc6b42982c81e3a401c3a07a901a7e4bd20407ae019ec0a87218041e01de70bc0688c85d4c2810c012c0a089ab01ebd1aa0a30af078dcd070dc1ea1069ed2e8517a5b9))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v567 : CC8.value h 567 = h 2 3 7 := CC8.value_turn h 2 3 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v292, v1400]
      cases h 1 2 4 <;> cases h 5 7 8 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v292]
      cases h 1 2 4 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526, v567]
      cases h 9 13 14 <;> cases h 2 3 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2526]
      cases h 9 13 14 <;> decide
    · revert c8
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_case4Proof
