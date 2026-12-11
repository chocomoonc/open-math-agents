import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1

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
  ¬ (h 6 9 11 = true) →
  h 1 2 3 = true ∧ h 0 1 2 = true →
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
  ¬ (h 6 9 11 = true) →
  ¬ (h 1 2 3 = true ∧ h 0 1 2 = true) →
  h 1 2 3 = true →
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
  ¬ (h 6 9 11 = true) →
  ¬ (h 1 2 3 = true ∧ h 0 1 2 = true) →
  ¬ (h 1 2 3 = true) →
  h 3 4 6 = true →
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
  ¬ (h 6 9 11 = true) →
  ¬ (h 1 2 3 = true ∧ h 0 1 2 = true) →
  ¬ (h 1 2 3 = true) →
  ¬ (h 3 4 6 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 1 2 3 = true ∧ g 0 1 2 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 1 2 3 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  by_cases c2 : g 3 4 6 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,true)],[(18,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003c403b2e901003bc0372e801004e803b6e581004e003b6e50100000013c100edc8204013300edb860400e400cba840400e500ca9840400e300ba9800400be00cba740400bc00cba720400ac00d98750400aa00c98750400a800c98710400a600b98710400a400a98710400fd00edb640400b400db9650400b200db9630400b000db9610400ae00cb9650400ac00cb9630400aa00cb9610400a800ba96704054032618410130a400b98610404c0325d94101100c97610403c1f802e5d84100d00a976504006f00c876304006d00c876104006b00a876304006900a8761040067780261d94100195c009876304006b00a985604006900a985404006700a9852040500261d5c10120098755040400261d4c10018802e5954100194031d95010018c029d950101900a98460405c02a610810040098745040000001f040261d0c101300b96470404402e590c10040087647040000000f04021d914100f0076542040000005f04032e8c810000000fc100a983204000000af0402e588c10040076526040000002f0401d949010018001d0c94101e00643250405401d0c541014009421104048021084c101000742130403801d0844100c0064213040280190844100800542130401801508441008005321004018000027c1004321004000000cf0400002fc10032102040000007f0400001bc1 0x401600edc8580402720edb8580402230cba8580402240ea98580402220ca985804026a0edb7580401fb0cba7580402660edb6580402640edba480401f50fcba480402600edb94804023e0edb8480401ef0cba84804023a0edb7480401eb0cba7480402360edb6480401ea0a985480401f00c765480401ee0a7654804022e0fedb380400f80edca3804022a0edba380401bb0fcba380401b90ecba380402240edb9380400ee0edc8380402200edb8380401b10cba8380401b20ea98380401b00ca98380400e40edc7380401f60edb7380401a70cba7380401a50cba5380401a60a985380401ee0edb43804017f0cba4380401a00a984380401a607654380401e60edb62804017a0a984280401a007654280401730cba7180401710cba51804017a0765418040178076540804016e0a9830804017407651080401af0a931080401ad0a831080401ab08731080401a907631080401a70a531080401a508531080401a40a921080401a20a821080401a00a7210804017e087210804017c096210804017a07621080401780a521080401760952108040174085210804017207521080401701710b3210804016e16f0a3210804016c16d093210804016a16b08321080401681690732108040166167063210804016416505321080404803fb71010059003fb6d010058803b6e9810058003b6e901) (cond (Nat.blt j 3) 0x10039772d88641003ef6e98864100cfbee58864100cf36e588641003daea58864100b9ee618864100cacc8a61d8864100cd2e594864100dcbfb50864100dc3f6d0864100db82c772d0864100db36e90864100dabb650864100da37250864100d9b6e50864100d90382ea50864100d8b6e10864100d82ea10864100cfb6610864100cf2e610864100ceb6dd0864100ce365d0864100cdae5d0864100cd0b8261d0864100ccbf990864100cc3f590864100cbbb590864100cb3ed90864100cab6d90864100ca028ee990864100c98b9ae590864100c93f550864100c8bb550864100c837150864100bfbed50864100bf36d50864100beae550864100be26150864100bdbd950864100bd35950864100bcad950864100ac13dcb96090402a327ab987609040278d987509040276b987409040064ba952090402772d8424100a936e58424100ba43fb6ea01009e83fb2ea01009e06c43b72ea0100b8c3fb6e60100b843fb6e201006ac3b72a20100af43b6ea201009b83f2ea201009b03b2ea2010068c3b72620100ad43b6e6201009a43faa62010099c3b6a6201009943b2a62010021bf009888fc32ea620100aa83fb6de0100aa03b6e9e01008e43f2e9e01008dc3b2e9e0100a883b6e5e0100a803b6e1e01008c432ea1e01009f03fb6da01009e83b6e9601008ac3f2e9601009d83b6e5601 0x1011cc7db72e59641008b76ea59641010ef7261d241010e76e61d241007bbf72d9241011a7f6e592410119c7ab72e59241008876ea5924100fd36e5d9241010db6e1d9241010d2ea1d9241010c90a7661d9241010c109ee61d9241006f372e55241007cf6ea55241006e372e15241006db72dd524100ff7661d524100feee61d5241006c372d95241010af6e59524100796ea59524100edae6195241010946a372e58a41006ff6ea58a4100ecb6e5d8a4100fd36e1d8a4100fcaea1d8a4100fc0f9f661d8a4100fb8f96e61d8a4100f8ee61d4a41005e372d90a4100bac6bf6ea4ca4100baf72a0ca4100ba76ea0ca4100b9f6e60ca4100b9f6e5cca4100b94ed7661cca4100b8cecee61cca4100227f00b88ee4ec261d8ca4100b8ae614ca4100b82e5d4ca4100af8eaa61d4ca4100af3b594ca4100aeb6d94ca4100ae0ee2e594ca41004e7f72d864100ed3f6e5864100ec84d772e58641005b36ea5864100cff6e5d864100e876e1d864100dfeea1d864100df4dd3661d864100decdcae61d86410049f72d9464100e8b6e59464100cbee61946410048772d9064100df36e59064100dbcd9a61d9064100de2e595064100ddb6e58c64100ecee5d0c64100ec4cfa61d0c64100ebff590c64100eb7b590c64100eaf6d90c6410049b6ea4864100492ea5c864100ccb661c864100cc2e61c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x1015c61d658ac1011fd5be1ce58ac10128614e58ac1011fdd4e58ac10178e10e58ac101785d0e58ac1016fd50e58ac1015b158e1da50ac1015861d650ac1011bd4fe1ce50ac1011ae0e5d4a81014ee1e594a810119e0e594a810119dce594a810118e0e5d0a81014ce1e590a81010fe0e590a81010fdce590a81010ee0e550a81010edce550a810168d50e18ac1016850e1d4a81010e54e1d0a81010dd4e190a81015ed50dd8ac1014e15e50dd94a81010c54dd90a8100acb2d7586c1015b590b546c1015ae90ad86c1015a650ad86c10159e10ad46c1013c61ca586c10158e10a586c101585d0a586c1014fd50a586c1014f50a594681014ed509d86c1013f94e10dd94681013f14dd09d94681014d10dd90681014cd09d50681014d14e884281014c9ce484281014c14e484281014b94e084281014b14dc842810139ffb2e5a41013949a3f72e5a41009fff6ea5a41010fbfb2e1a410118bfb2dda4101180983f72dda41011b3fb65da41011abfb25da41011a3f6e5da41011988e372e5da4101193faa5da410118b72a5da41011809af6ea5da410128bfb61da4101283f6e1da41011f88b372e1da41011f3f2a1da41011ebb2a1da41011e372a1da41011db6ea1da41011d11afb661da41011c91a7b261da41011c119f7261da41011b91976e61da41007ebf72d9641011d7f6e59641 0x1016ce8f254a81016d60f254a81016be8f214a81016b68f1d4a81016ae8f194a81016a68f250a81016ae0f250a81016968f210a810168e8f1d0a8101696a0ee4ac1019d661ed8ac1015fd18ea4ed8ac1015fea0ed8ac1015f660ed8ac1015f69ced8ac1015ee5ced8ac1015f694ed8ac1015ee54ed8ac1015e614ed8ac1015ddd4ed8ac101aee90ed8ac101ae650ed8ac101ade10ed8ac101ad5d0ed8ac101acd50ed8ac101596a0ed4ac10158e60ed4ac1018ce61ed0ac1014f5086a4ed0ac1014f6a0ed0ac1014ee60ed0ac1014ee9ced0ac1014e65ced0ac1014c68ee60a81014be8ee5ca81014b68ee1ca81014ae8ee54a81014a68ee14a810149e8edd4a810149e4edd4a810148e8ed94a81014868ee50a810148e0ee50a81013f68ee10a81013ee8edd0a81013ee4edd0a81013ee0edd0a81017fe5ad90a81013ce8ed90a81013ce4ed90a81013ce0ed90a81013be4ed50a81013be0ed50a81013cdd4e98ac1018ddd0e98ac1017921da90ac10139e0ea5ca81013ad4ea1ca81018bd0ea1ca81013860ea58a8101385cea58a810138d4ea58a81012ee0ea54a81012edcea54a81012de0e9d4a81018850e9d4a81012ce0e994a81012c60ea50a81012c5cea50a81012cd4ea10a81017dd0ea10a81012a60e9d0a81012b54e9d0a810129dce990a810128e0e950a810128dce950a81) (cond (Nat.blt j 7) 0x407ea87ca96a0407f3b96fd5b040574dcbf65b0407efb96ed5b04072087edc5a040060cb23b6d681001830a8edb5a040060ba63b6d68100182ca7edb5a040060aa1fb6d68101eb661f6d6c10158b2e7596c1015e6ea7596c1014fb2e3596c1014f32df596c101e8e61f596c1014e32db596c101eb61f2e9681015b6a5ed96c101dee61ed96c101fd21fb6d28101dde61f6d2c1014b32d75d2c1014ab2e7592c101586ea7592c10149b2e3592c1014932df592c101dae61f592c1014832d7592c1013fb2df552c101d9661f552c101ddee5b552c101d8661f2d2c101cfe61f152c101dae172e9281014aea5ed92c101ce661ed92c101cde61ed52c101496a6dd528101cf21daa52c101cc61d6592c101cbe1e595281018dee8f58ac1018dee4f58ac1018df20f58ac1018d6e0f58ac1018d69cf58ac1018ce5cf58ac1018d694f58ac1018ce54f58ac1018c614f58ac101dd650f58ac101dcdd0f58ac101dc550f58ac10188e60f54ac1017eecf660a81017e6cf61ca81017decf614a81017d6cf590a8101be57e60f2e8a81017ce8f2e4a81017d60f2e4a81017ce0f2a4a81017b68f2e0a81017ae8f260a81017a68f2dca81017ae0f2dca81017968f25ca810179e0f25ca81017868f21ca81016fe8f2d8a81016f68f258a81016fe0f258a81016e68f218a81016de8f1d8a81016d68f2d4a81 (cond (Nat.blt j 8) 0x107b2b12d23d5b03fb66201bad984a04bacf957e8b86e9f592c116400a7426043f2e1e017a8b87d64b07b65c86410a8742804f86e365d281010fc18ee7a100a84240402a1c901ba8d64b04dd97bc0061b198118c3f2e6201529009761305eed8e81ad19d1cc182c6386664396bf5ae6f927f6a9660829641a060a59468153a5342bb2ab5eaba5d64b044e0029509810a8741805e8018e7ed6521904ebc3f6ea3596c127c0a87548050a4edc3f2e16010a8542806e17592c10018f4caedb9a040063c999eebb6e6810018f0caedb8a0407baa9edc7a040063b2a7b6de810018eac8edb7a040063a2a3b6de8100187fcb9fe6b040061f7ae7f5ac100187bdb9fd6b040061e72e7f5ac1018ceea7f5ac1001826b97fd6b0400609365fedac1001866d87fb6b040061bf2e7b5ac1018a6ea7b5ac101fa32e3b5ac101fb32dfb5ac101fe325fb5ac101fdae5fb5ac101fd2a5fb5ac1001836c87ed6b040060d2e1fb5ac1001832a87ed6b040060c01827987ed6b04076c060ba1fb71a8100187ec9edb6a040061f2a7b6da8100187ac8edb6a040061e2a3b6da81001876c7edb6a040061d29fb6da81001872060821fb6da8101ffa1fb29a8101ff21fb25a8101edb25f6dac101ed2a5f6dac101fdb21f6dac101fd2a1f6dac101fc9fa661f6dac101eb2a5f2dac101fbaa1f2dac101fb1f8e61f2dac1 0x539d39432a1ce01061f72bfb66810fca73805b9d3a81eb2ffb66812d49418650feb98805cb029d90a0142f3fb517913edad06a4b1a9ffb5a81cbfed6a043e9d4201a7cb65a05688b53116d7e7280215fc929f994c005766b84b96be4e1725062a9b801c819d500d9647059ad7ad8bca3e606725c0cb983805c3f34f7b87d54b056ed3c90981d9042012ae1f596c100ed655055e3b55042410a9653805ef549c056d06385abd2c1bf018a106978c5e3007643005e6627692290674e94bd0b10097643041c0fa8fa07b0ff81dc03660c812290a8753807b59042410fed83807b61d5241d87e65b041d504201fe654190406a44a56aa4ad6ac73f225064e97a85624095d108c18ee7c1c9e84193833d4210080cb98480432e10e013a601a814cda99cec88419365e637f00a873005dd1b0656ec061c59392811c92a1a9cdc0db802a1088177b7756eeb6616810697e237e06a7ea1c032e61010cb87380432e14e01570641b8a3e93a10690cb974806e5f596c1068301acffc07321f8419fd59d1901e8fd214a586c16261f3115d87e64b0432e1ca0130006295cb87c9c6e00619403b659416724732d19530a8743804fc8f82eb65d2817ff99486417f65f996c10a9754804fd018216e5d281d85e64b0432e14a01cbfed8a04066e4717eb66a6686707296ef6ab67640abd6f91a4183c5384a3435)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x100d64300460a96428049b91c158802a5cc0126f06094a006542306e9f596c106a01da8800dba95054d418f8063f90dc1877fed621904036588c14395675652353e50af00d543305fd02bc182a00dba85041dbfb5952410178dcb1c998c98062f9dc430ac42587a963a05690009dc418f6282f82cdc916cd67ef2dca9cb169c38c186f6b866a4613bf56101dc018f5242f42c9577c064edec0196b7234f67ee3b85b22818bb72972b7620cb874805694186d6683bd4274235335f453f0a20a94374a143f31ad818690f60e260392e365d681061c92890903c0fd07981bc2f4f8818bfed952190432dd0a010cb753806df655281b75d64b051fca00d774064cdea019636fb4ee7e63b05aa00a983004187f0feba88042c9bfc18bb5a04fc67d00d9855041863658f8ecd4a57a94d44b50b50d5ab07ecd008742604d060f81868db97219043941f8f1e11bb477975d64b04ed821d082010875428076e548641d9542090432e55201002a018746f54f845bbd3c18062c57a55d93c9006e0cb9858059c850af07e0076420059dd0f01d44a9a86617592c1008542604183c0ba1b60bb0bc0be47201ba95f535a306c4ed4eb2018a424a6f0571060d58c028cb061bd3ccc7375fa1f31ed1da899f83fb596011263832e5d601a7cb64a04fa83e9d0e0170a537064a9dfc29d50a016b301b915dcd57d066 0x401d0c081065f819a470bc41ddf9819fe69d9ae5f592c10699dbdd2e950d842c12c92730653355632800aa0747e35c1a656f54ae065edd9c294bc1eeea1ed92c10ec0668182ed4ab76a2eb762067b1cf002a5d44100a752204029d490100a754404398a00a95260418ee28c352c818ea7a7fed610905496e4b586c13f216687b954a045fc9a76e7d96c1063001fca9dcc818670618c1dc582e9f58ac100a8751042f829d50e010a742080418e500ba85407d9508241542610b05298bd01d9deeeb6552810e84f9ed9f65b044a32fb6628101ed58d81d1e0659418818c036e9841065a81a22063061cdb00d96530452b600d964304036990c100db64104198ac51acfe42c01869060cc19c063006e064fd859971d067f5e061b819650bdfed641905e6e20607d2851fc18e56818fb060c5ecddf8ed4ec43b6a0e01a87d65b04f942a1cc2010ad0d6a88c94a5906813bb001a1af5e8419ab0f60f20b80cb9738043c92a53fc2e96945943b29ce0126e4b506c1fed41090549904281739520a0429d48201b95d42b069f2e568100ba8ba0182a0feca380721f596c1ecfdb8a043b21ce01019772602b4186d27dfed5409055b09a02a11e805c192822f27300db65304036d9541720501861017d9406497fb58c64100db6330419e100b643004183100ed64505a94036d08c1371064981f8036508c1) (cond (Nat.blt j 12) 0x4183506452442c0711a713a0ecb75804187f1bf6f05bb061dc7e47a42fd0a4ebc2a14c201537610a056dc1dedcb586c1003dc19e8067b9ea81a680e1060c02901ab27b47b00f27622ff06c4fb2ffb5946410f516a064b8cebfb544241629627fed9659045f82b85fc6e018e21c5060941b02ac4dd6b32bb66281b92d51b04df0df82d818be0b8c87d64b042e003361b100ba8300539c0063a018344b062400182f0ed0b7060981e81aa87384f17ae32f0e87a600dba9104a06398183217300a8732052b4cc4ad402ea0d4187a954a07fb6a5a416bf5ac066953d95c05cc31d50e014e71ab1b80638caecce42b80321cc81c7eda5a042ac3fb1ce010038c19b4066e81c8c9c2b5ff01c01a7e72e4e5064ed39c2f8cacd7a432577c7a06ac06891be01a323e938f0639418bf0653297f46c4983aa1ce0164a16d1a6062c0780b00b9830051cc1f01d5082015262ea36e57592c106284284e9dad1684afc5bd0f4eb50a58428172d4b586c127f27b0fea738046d3abf72281c85d64b0401632bd6ae43953d002e0289fc4195dc41a730b37237792fa066a419af0672fc6ed00db62304ef4029d0c01062e19fc029d4c01062c57312e5dc8bedf98d0f806c06898a0608c6cc1c329f596c1061d8709e854f01d9aa400b30b954380402550c812790cb9438041a8ce9cc55a1ce5082813983400ae6e3 0x45a42e11b81e0488182709ac1ab94c94b819b0064f81b59d07a4006a907996bd78c5e47a0193ddba874904016b068f019b91660b556f0750087544041ae7169069841abb064b818be061ed1d11b019ac06b0fe0608c4ec035909c138d3b500b87300419602431e3068067009764105a9c0061bc598192a3b21d9d00372e1c13af061d802ea1cc16ac559899801906d819b01d41211f032e1750ac1066e41812e4cc4fdc19256675da6c21b35a57124b165601a898d1ca5906814af00580192a061e402e60c416ab47f064cdf1b1066ac8e4021d4c811b90fb48193c1998840648019b43f26dac92d0013d0648539c02d90801062c1198197e061b50f8192a062e11a8193a2419f2062a018754a66a84a2985b42b051ec3b65ce01686b0192e064b019b0066986d43dc8d1734e4b063e2e8328063f19d8fc8fbadcb506c123b23f0a97538043faa0e01dc9754907abf72681004d01865063e198802e60c81575673671fed96490511ad0c87538059e6a1ed0ac11a2065f03b4947ea8cb97a065cb506c10eca83804032a0c81c8ed97a07b3f6ea810fec8380406e4db9754904025d4c0153c0cb95380549d90681b95d62b041977014a94dd9068113f665001a37120066b819f1065b83ec1a818314220b57b306391289490a0087546041a6e069c0036d90c1324a87d64b06a17592c133613f177)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x4187324a060c4b0feca880729fb52c1ca9ed6b04329d4e010ca9758056fc0063e018f71b65ba7955c1a7b066c0193c0648018fc0e9064888f5057858bb8036e99417693f91e16f75bd5f7061c93061b0035908c1060a491c291e68bea1f2d9281060d3b2ff5ac15a40aa0feca78072a7b52c143e0ca953805fb19a40063c019a8063d0d20384fc835765707625b22351ba6f05f03018652be7665818f82e63c18fa5b0181a261078a1f2e568101bf0dd97d0187f005c839bb3eea2810e70018eb5ab0688418ef0668d5adbacfad12e30feba7805cf16b08bc6d17a86060fcac82ecfb0700a9732048063cc4061e831d50a015eec7eb95a05bd46e55b405a8065f82e818ea30db8b0bc0be5b20018e55a72c18ed2bf22e00ba97504192800a9752056a418e7065ed58d9942d0f94ae42dc02ea5dc1063b21fb592813a100d6545049883a1d4e01875a94b055b8d99ff42d21f2e52815a91620b60b51610b8c7ed65a040179060b028d0007542304606798e2c772c7bf065c818fe53a57852c76f26906808753080419730a700a9530058b01962539610a04ff43cee8b586c1005cc1a64069a85bc5b81b2e0678d3edc8568c1ae7062b1fd0017207c060941ae3067815d85b483b8064e8537a2330a300a8743055ac193f1ec065b48d55e47f2eb65d6810fcfed9749040062c05b84168068fc19bc 0x10659cdbc3bc7fc1ab31ba3ad064f9dc59ed99d99419f9067dc1a712ff369eafdb9a043e03b7f6d906417273b10e306795cfd2ec3bc3b80065907f01ab0106dc193b43c0638c18bf7b487c964a04ea4dc4ec49f019386293a30ec9758040065847e41aad064f01938439064c029cd9588ce06e8558d6fc187840192e206661062f818bc062ea1f2992813a2ca9db6b07b2bedac10eca97804006aa01937a96db4b04b061c019380f0007e0187142a5fc6c3c003fb21014b90fe873804d98fc018b31e8638061ac90018fe1f507b07d33b0f75f906ba1372300db94505c809908b17e9006494800a85340402a1cd015365b2a85b64b0478c186a061a018ae0619aa1f2d2c1632063ff72a59241064b839920e7c96ed4b052c002418fe6fb23d281ae0075333103268165062abfb2d924162e37a72a0e00e301be488d7c41a2f201abe06cf17cc3a88a5fe058198418a8062899680063cdbe08897c086f63438803fb20813290be00fca850528803fb29810b133100a8754049843b57b9a908907d80063b9bcc7f57ad7a49bc9c08d43b2e620100dcb9705bbc1ab606b3290e507a381b34dba7549047066c8781ba36ea152412a572723c0e85e963767f1ff061f818783231f13c8a003b2d8c13c03fad9410fec988042d81873c97e64b051dc01bc6b4069b87064061bddc96d15f09f5bf97f81879) (cond (Nat.blt j 16) 0x404600f756023417e2b300a875306a1ed96c1266065fc006bc59c43d4ecc6a06a8a66f06b941bae00963250419a54647e44a8b98521904422f365068fc32a58e0108f881bb106898394193f008d44064d1a8c1a757e7001b7f0097623054b549d4d548cefd08d69f6d948641064c418bf67e069ca5972d2c1001b79066999a0026188c10eb3c8a84cd9acc2a13a500eba9504406bd81aee065ec3b65d601065f9eb51edadc18fe063f0facf94ed4dd7b3f662810aa52433a224008fc39cb12f667663226209f4e841b2a06ec01b3276d2777a31b46656b5063d82b01920063f0dc418b4ecfb98a045476a87ed4b061ea592810a600eca860428c076827d075caeb98a04581bdc9a47f53c4006dbc3801ba706ccc182d77837006ce5af0ac41a20064fc03b2e1015b76adec8fd6b050e818ed00193e06db01aa30bd063a0707306176106cc01b2e77572736d061e8ab819fd064f16dd68c50702b063d6ab56513b43b063b3b27f5ac10ec9858054639dc97219044e5bc000b93690659819f906ca86a6a1ed8ac1060e41a7c0ef002dcdd43981a7d065a1ded1a5139a94aa8de43e4b1403fb2901126caea83a04032a0c0100196d0b33750f522506ae4782a1f6d2c10658d19020fe3b8766061bc352e762067f03d80065ac1962223323120067f418a056f001b25061b7fb25924152b0ec9838040 (cond (Nat.blt j 17) 0x450fe983804e00fec940403b260c100d1b95a307e6e50eb0ec4a547b16916387ed65a04906bb10b90f0a9db881b3812b726093e98983a402bf06ed8dcc19e63fb00cb832044c819f700cb98004bc41839db95419043fd6a1bd8ff018371948641076615d4193087cb65a049dc18049cce89d19a01a418e3120278a87c65b049e09c002b8066ac197f0668d3f13b13d019ef0fb00c98320419f0dc9651904e06bb8197b1e24e67306f8004f419bc3f30726b71206b906c8d08419683fb00ec986041b7f0c87308047b87c0032dcd8106606e9c1ba57e0366322301abe069c03b5952014f500db65704197b1c9d329fb5ac10ca74280424660762f1101a7e066fd9b9f9002ad06a6af06c943e1ac4c065c94aee9f552c11ba066f4bbea1ed52c100aa818af06b884c8193d56a5a4c96ed5b071fb59281065b46d12e1c89ba802a77b52f706df0cec1b7a066b8f8ccc8fbc1aff0608db84189800d65230403594941652d41b07f5948641065dbfb5486416e82403b29d0126500cba30054e15c032e12604e2c75ed4b0418aa23c23d009f81b7164980ba8ac95a3257b52c1063c88e803590841b97d42b058948d418a423a2390092bb0f5ca7ed5b06e9fb56c10caec6b8180af4e8b2bfae281031fad9681221ea5968106694a842f1f90dfbfad886410e50ef57f01fa0680ad44ba87549042c019a2 0x10f73a54e8067dc0181a6c070983c01bc1adcd41bab17e7371bb0c20a35770a4067f82a41b2306991bcc1869003901a250689cca83941a630038c1c62070901b3d777062b5dac3b03901b21069885c018a13291ac6f70af071e0d96e9ff5ac1ec7fd6b0468c69407321b606df03ac1a81992060e8032e61813b847506fa03b61ce0145cb81ba406fb418e6524062915a19c98c003aea14106f841981bb70ed96280419a1fdb6219041a665254795eb06bd721f6d2c12ef47c0e900fd96504906cccda018a7965db4b069f2196810c8652804289a43a102c4aeb6a7edac1ecfda8a040364237ecafd8b04aec0067d019e8563d96fb5b040068984ec1a34068d92b58841962001ba07201a44683403ae61810eb8738042dc19cb845b82bcc5922834f2536067bc19e553ec96db5b040068c44d41beb00db9550419e287cb54a07b2fd96c1ecbfd5b0419e5066de1ed95281523fecb65905cd058019af001b75068cc03b2e4010af06df1bd05e10f1d2b71760ad1640a50ec963804b1dbc41b6706bedcd447290c1a2812c06f888c42a9612413e00b96410419a5730001af9dc9654905c982a5bb81b646f00629939018640ee0a7fb6521904cb0dc8a811c7727edac1070cd1c91908a48bc8c003390608d3854941b7f0ed9838051c92b819b306bd01862fdb6549051dfb3f6e6810e1005b50c511bd))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x12be0a22e0001cb9401a350075421041d2906fc419ec06ae81a7e22a2385795bd069b0db41a7606cfd3ec3a9d020156606bb01cf1009762704025d4901072f41a6d97b854a04036e1541069948913a01c3200ed986041c01af3069a21f655281073fc19bf52a06ac4ef4ae4ac11e0afccd7abf66281a7c954a069f21528100fd95507727ed6c1531068e0aeccf321f552c1007ec1be17771be130072d1dd41beb381c6c065a018a74ab066e108d6dc1b3b6791636e7063b4ac9bb427fb06998653b07a2f3001a7b4aa06ce81cb30659d089b981a79062c96d00372e541061f41833071b0ec830ef13e185b3725486417b66e2062f80b8ed65a04700ecb8604cd000719d1e84e69fb25681a8ec95a04abd18babf2e281062ec032da7ed65a04ab4ab00071ec48dda01bbe76a06ed04907b82881f81a8187206b6803b2e5013f000fecb5052b01bff0ed8628056069f112c1b6f7a9062fddf4332a1b787c965a04a904f04bc19f97a4009dce901a7a10243f3272fc061fcc8d68ce8803b31c2f8e8403f619413217c0071cc1a7706da818ba009865307fae55241fdb95490448cc84bd8ebb6e1d52410b837b12558073d1c9e0c069c81ba70f607507174186534f91e071e87841a28195f41a2c068a8eb327b59681a8ed65a042a150e017642b687c954a04ad8bf0bec0069b41c7906199d2fb2fa 0x400c1d65002075980079301a3606c902066ac00782c1d6f068bd5e81b213c1a3506c8d8901a39064d81b3607280198c0fa8738050b0ca0bfc1ca84e33a40919019b0060fc6a41aaa06a981aa44fd1e95733b053d1aa6ad3ad00fa01bf4241a3306c841968075b41a2d57806bfcd071f81960065e10a41c60a7c965a0419b6067d81a3a0a865380519aa3b65a81a8ec96a054ea58b506c10bb3a00fea8fec6a04e9b197b52c16b3001d7b070c1da0196e7f0074d01af9069840641aa00c1c2f007642405fb97f81a61001aff5c1a7e641be906b075881a28068981a2a06888edc1af656d56b06bb8192906bd01aec060cf7258864134e8d5b92db72bee6c12212af09bfc8fc3014d94e82c83d404b306bc81939166065a419a8070c43a194e01068ade9b7299524100eca64054d03b194e011e0e8fdc6a07a3f29a81c65db4b072bf6e681068a0006bc8ec0a069c5e067ec1ae9063f01826301bbc064c0ea81af60719819fd2384fa074d53d85d83f21ce0127f4a913e13c00ca96404197d066f432994e010c86538050b148323aa5a810a3b62d41b0469cd9f23fa9a81a65ed4b040540259090116b0758419f3001ae74c1d2a068e0522e074b48f01bf5067c019f2067a8dfc1afd06af81c33069c95f57841ae2069e81a70069b81b613714fd114b54ccaf41ab4da9fb5b072a76d6c153536a) (cond (Nat.blt j 21) 0x1069f0e84036d894112e5e643157c254c06a0cb41c2a27932e77c7745766f86f000db42104036d4841069cc1aa927e0ca97380499819fa061dc9f01af0a75b64b049072a86c46a8186c1ed97b654a058a4a2f5950c241060f83e432a552016fb06cb800644f406d9c19bc071f81a735bc06cf56f81b65356a8498021d0901071e4a06de41b6c2733215b9168076bdfb5f9f72a5964123e1fb06198186e22d06ba65d6d92c10075426041ca21e5622a9cb65a0421d50e01087520805fb41835dc95209043b25520101a06cf419b2071d01b70076a41a71069a56d01b3b069256c8406ad4321d0a010e87428056d01a53f09a0006ce819af071c41da60699865af06cc01d325b106ce01981d26069b81d2c00a97420432a5d201413e49943b29d201139ca7db6b043d40074cd206cd419aa071b01da1069856b01b3306107484aa81f819bc067f41b6843f33b4ef4e24b1072ec1db5062b0025d084106ab0186f4f5068f81a22069e8c261725d281143c84d4ef9ad95803fb2120100c9840041aa3433071b81a6ba8c965a042d93bd3b418a3001b7e56c00a8654042a1952014ec06ba40241d2a0754e6076b01ca906cfd2e41aa40ed974807f65c864106ca8197f071841d76068d96841b28581cf60ec9748041a33066c10cc1caf4ea27e06da8212b0e857a5761b13b700ecc3fb216016aa534 0x41a3106a901b7c06fbc1d702a0276065dc197f00fdb65046f002a5d1010a97408042a5d0a010a97438041bfa6760a943080401d900014b57b47aa437610a07f6d9024106cc41c2e071e3f6d84241985b64b04beff6dc8641282070e5cadcbc196106594d8c9c819a300197aca8d65b055ac58018e7001b7d06ed82a91b81ba506eb41be0070f80372e4c10098740041b2306a941afd066063814e01c5c072f81c705e06ddd92774071981c64073a15b0d998801976070d100ea8428043aa14e0133a263341819a0426b064f84b1ca3fb2d8641972b61b04006585db41ca7074d81979339064dc19a9068faa32dd68193b641a05d4ad86c1fdc6419042a5d4a01975c64b04181e87d950c241a8cb54a057ec0070d85cc197412033023f065c0006e941e41e118c1baf06bd14a50f41b7431d941b7c767070dd4f4cdc1967070957c418b1071e40214c081073e1da8ca41c60985b62b041cb717a541cad47306fbc02e5d041067b81cb0069841c2a5aa56643b14343f09bd0ca0da4ef8da0fa51a11cd1a8fd10c52c8ff4043f07466562d3f37b733c010f81c6497d654a05ae4da12c59a41c756f136914043c5625a663462ca87ed5b0419b5068fbb5bf56c1071981c7206bf4d9999adcb546c16ed001b7a06e43806e901ae95d6d13f81d69301ca4069ac21d0c20155406dc019e50729d0c41b7d)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x13bc6bb32862577f0c9754804ef01936c8eb65a0432150e01001b81e63063fc1e780be062841d2f06c999c41bf86256330e3061ec6e56ecac0c9c3c87f004e03eb4bf0a7534073e01970073b01ba33ec06191bb02a1dd00070842f01d2d4b9071a41bf8071b419eb66f1e306c91ac41e61073d41cb17f17f307f6b7101d3509fdc750ea419a93ab003d01bf766e6b06b6075d02ec1d2c067a87887dc1b232070738a63595281000210c0817c02a10cc107894006fedddc1bf206ae92cc1c637c806ee81935001bfa0ee067881bf1078074b92c81be97ba58e89ed81d247bc072a8194021d0c81681cbb5fb5b95b70900c7d59dc7d004b60ec76a30d3bf4e006d8d0d13a53a10fc04b506fb81ab6071fdaeda8c18391c196106194215082016be427610a05ded0c4fdc006fd01bbb4b2066f01beb072074a01bfe075fc19b07627b6069801d2206acd2b01be3071f1fa98071980372ddc1199fca06ee07bd7bc7b92b10bd9c5cacfd5de5abc192906184193da8b754a0662dd528100a8426041cb8073d8192eb82d61b041c3d001c6098cb75a06632dd281db75219041cad063d4006fd01d75066981be1068d81aa9071c819706760ecb84805ffdef771d48641072aa631d5281063dc1931170060d6a3b2d6816ae001be547d06ed1e941bbc7a7071dd5f4ddde841cef071d41c317b7072ad0 0x44841d72070f41ab20b106da51b9ad13fc63676640c9742804325d0e0153b065d81bbf0ab0d8074d032d9520107b88af0006ab90440071853fc3f01d6d06d91abc1c364694fa1f7070e0306b901aad0ac4f93f623a070f83c803b2610112f6aa07ad54dd32ed601bbb1018b82fb3e866838f001e321311334fd0fa075acaec1c36078e01cfb072dc1c7f065b4196b3019675f706ee81eb40a95438041b3f0c1b614666ac85cb64a053d8ba44b48d801304fa070cc196807ac41b3d06ae8021d4c01071941de6067dc1afa071c41825060a418270a95308041c7c00cb852043b2e1601071c819b23fe06e8c24ba1287a647406a008c019bd0ec953806572dd281003bc1d60070f81dbf1ea067b81820071b801275a6065956dc19a55e707ac9ba4ab00008754304196132a1ba004901c275b4065f81af55e107a9c1b3107b076f43c17a01a7c52706ab90b41da40fd072999e19c03e41ba90ed9858043d18841ab20ff0ec853804ab40070b41e220e8074e41b30078101c24069e53941d795e76356790d280ed4efcf819cc65e51e3279072fc1c6d3e2064b4f8c1ba86310741db8c90c87548049064f00078801c2b06fe03981d3706cb99e538c1d77070981d8025d91c1070841a765e4079a81926064a81e7f201c680708c3aa5d20100feba4059a81b25066f09d06f81ba3070941bc02d95141) (cond (Nat.blt j 25) 0x41af252907180c060c41c68060cc1d236294234c3bc1da5060b41d7b074841cf941af41a33073c4b0969c19bd0619c1b6a06cc81ce315c9c19fd32a068ec29019f93fb3f967907006da01c40071c059058d4b94a01c3f2c18300719c1832074898a1088f068c81cf0483b81da4060b01d7a074802ec1cf80780b1074c99c98c01a2206f3f80d2b10ddf89bf018a60a042b0075433053847e01e5bac0071b85894b01d81d30077881c65241830265073d94981c3d060b81d20626420341a30073b8182a075e01cfe0b90af62e67006d070076e9385389006bc41d620eb0ec076881cb6060f81cba061801c41b2d4344a2125066e01e41e818b00ee7e05343f4154d844fd4e9001c6d161073d48060ac1d650e1062dcf071903ad4941c3c060b4182f073fd894ffcc068bc1ced7f906bc01d610ea076841db94e0072d4183d072e4183f070060a41d77077849901b2c2fe3f567563106f901b01b53849d508db9c50b14330064103041d021504201074b41d54c41b76dd5064147e121001c69527521070e04060a41c60060ac1cfb6213fb201a2b073a4b073c41825075cc1a01a5ee5ad439c1d7d072d41c284a5066950c0026109817ba072001c674ff070d81827070f81829073e57fcfe41a290739dacc1caf060dc1d3b072cc183906a0608c1d7106c982c81c7111ef42ac2e01c26014908 (cond (Nat.blt j 26) 0x1075895881aa41c193a0ca5438041d7966e015f002ea1c41063ac193707be81d3f075dd4feeb61d68166b069d032950a01caed85a040074fc28818e7069d401ab75c5c1a2807ccc1be107c9c1f2f62a0c197c00b9852056b42a5ab41bb6074f428018e5069cc006cdc6a9a1a96d507c841a2607cc41bbf066818a068c8070845065e018401d50dc15eb061075c4490026151416bc28506ea425fe068e12e81d3a018498ad9a81a63069854dceb82981a3918006ccd51a55c1a2207cb41bbb065f17a01bab85a974a04dfc1a670728005068d540a48f068801f2b06ee47065d01efb065e98885f4036e5dc106fe81efe07c98427f07017e079d0288cf08fe172dd28100ecb75041d333a8062e41a3d00b6aa337171079941fd7dccb59f00150071c0eb1a85aa57d9aaccc002445a03360798da80cd41c6f009079f002618cc1009069c40241c6d00dcb6704020500da9670401c1a6e00606c841b70005072811cc0101c6637b003078bc0081e30001c7c0718d4d04dc39c1de8071dc500dcb63041e2a07585af5ba42f01cc1c70066b5aac1b0025949410a96548041b40071e05a85b14d81dec13322d076914c01c670e3071bda06bec1d7a4c183a060e01d2826f2002195001008754004021d51c10bc56d985b74b0402d9094100b64270418680b35e567463252b4e452f5213e83f43eb001c71 0x17be0f1066b2172e5281070f0007f07e1f05ba48d06ae1999acc1da83325f592c121efd2f119c1e275b40c87438059b42941bad7b8068f819361ac5ea078913ed4d845e05e26be6bc1690ed3e84ff073a41da400dba7504183f07795190029c8441001e87ac1d0036984c11a807880c1c1ab26606ad076892dd3f81df8669753a61b0418e3074e41d374e44bc0739018673e3075d4f06adc00cb743804193700cb976041a3606e9400741e50705af0761c2e1d0e0106ab18e9a9c1d7c47c0f8076c8026150414ef4b06620b97438044bc025d0d01067a41ba4069f4036e5d4106a892981c37072ed295a3ba192c41aac4b2069915b94a01834529006fc1b6c1be07006e06a5a907707607ce98841a3b5c1f6207d981bfa06fd019fb066d419b1681ee20749c2b94116901be2074bd3cc18e1074f460769c02a14c815d7881da4098d13c01d6c439075c01a74534001b01b6a1bc1bd5a706e601d41f3807d801a3907d901bf207406fe019f9066cc1d2507b802b125a25ff06f8002a1d401074b13c018be074e834ad0ca85380539d363f67e541b7e069dda8d2b52855a548c1a3f060bd49000690655a44ee066a9fe818b25bc074801b79069d9e901a26068b2a2e5d281341a63201aa100db871041a7c15fa018fe073da96e5d28124029508810a542080480f24e25630779d3f4182f0f3001efd)))) (cond (Nat.blt j 31) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1071e998019e93a7ca9d64b041d374ef43b4f0c9eb64a0418ed002076c0022922b0bc0b606d081a650698c1fb00718019fb62d06fa81ae7069ec1a8022a0b30b90bb06c75aa5300eda6505cf5ce46904a024f64f84235a8074a01d2472b7f56419e3071d002280b90b706a6d1738127060a04f1a9dcf0600db64704407a8c1ae906bdc1c6c06bd41de10749819a900a84230419aa079817fc1c3b078f13066c0025c84c1072b01ca6070b03d50f939d0d4187d437008888902bc2d42cc1984e1a8cd7380ea8438045f967330b906da42ec1db1073f81b773fd071d01e3d072a97f01c38078e4916a16d0ac107988363c429423068b81a2642106ca8e9ea32d96814e24bf001ee34a906fcc00ae1ff0b006148872f67e73317a073e8fe41ca606dcc1e39070d05a85b94b042d81c61070fc032e5141a85cb4b04ff52e92f405e50a80a1073d81f67064a419a50689c1c3e5b7a96cb4b041c3900dca9204fa90992ecfd818a5007d87e029d7882a01e2668361d0e016760af0ae0ad46f5e0078bd6f14ac6071e95d56c91e52985076bc036e1dc10c1da447b00ba83104006b901dae07d80197e068801b20007cc2881f828d49c2ac2a92ac1829067fd2856ec1aff076b4197d007c828428028d1a943c1aba668159c42a52fdad41daa3845312df8835fa4ae0679185e43ec5e6076b01ced6e0 0x43a43c898c3d01d3e065a4192f1f81fa501fe8071e01c7207c99ac41a37068c50f1eecf072d19a01ea33ac63c079e419ed577628401f6007ebc1d73091c14951cddb418ef37f4750639ce941c6c0699c8bd1dcfa01a39068d44b4f807dd1d87f08981a3b1fe6632f6661063e402620ed603983c03c43cc1d3d064b93181ce30ec8638041f3a07f981c76071c01f246af068d41a2f43a7b9341cb266607a858e81e77074e86067acc8c1fad2e85222fd735075a9edc032a58c1207fc19e43f706990fe50acf941a3224ef48883b1d4e01223067bdd72d9281348848068d8023d0e84c3b03b81d38064a4e07f881c72071b01f206ab068c41a2b4367b5241cae662079f58d81e73074d83b2d920106798bf8192207ea01d6c318ae5068107ee062e24fcfeb9219041d637b0dca9619047e019bd068f58ccef9984ed87edd4a586c1067a019ec6361f10eb9548047e81a2f002e88d8384c6200bc0e50e7074c4193c064887ac7b4707eec1c6b071941ef96a4068a81a2442f7ae0ca8438041ca663a079d4df98b81e6b066fd5a57e802a18d0107cc41fa0075911853d9191cf818e0370466062e0dd81c3d068e11a0ee41a260fe3b14674a11edba7521904b987d87dc18e9068af6e548241632017ec3803882f02dc1d2c063f402d9090107ed41c3f0719419fe4297a8074a55917d4bcae7b59281) (cond (Nat.blt j 30) 0x41b7c06ce819b6a8b975a05ca594681069b81955c419bc5fc060b94d81ab276a068670a8b954a048f81a73001bc4959901c04ac1e283019ee07ffc1caf069a83801ef2497e58fea1758ac107ae41cfc075d01a676a60718032a0c201072cc1e7e6e66b2069b01906a0556da8d654a046069dd9fea365d6810b706cb06e06c41ab206bb05fc1aa6c8ed95a0568418b353b003fc9d18f8490495ab81aee839651a048ec1a7b56a5b25335f7062b4012363c078804067981ff70729c1a64637073d41eea297c41d6d17863b3ef6ea52c5f600cb97405cfc18ab663665531234069a47daa36552815e5003f89b49bc1943e83fc9b84818e41dfd073d8927c0c8b48dc1ea967407a941eaf0706a9069ec1c64061a41b77528536069bc219dfd4bd8d018a9062d57cc1e3f6e7638009b83f49b01909b43e43fc3d18e1aa01cf50086422059c81ead069e41c62534069b418674741c8ac1ea36fd7e506ced4a72dbb52c146b077e1999b901cab479063b8035508c1775079858d00094a14a54ad4b006330f82682690fa075901977064d47f87fc1ca8101cf000db645054d401d9088127462222f07a85ddc1c7c06d003dd8c03c49983d5c07584193257a5c1feb071ec1c7562b068d01f2943f6b4070b5ef81a3a481cb766b07a98477607906a90facf8c59c0321d50106aec32150a010039c3b9962d 0x57e00250c0815e80749c1aec065e81b32c9d754a0425d50e01752d61b057e5884016906aa9cc1bf55d001681656a10ad141e65069068ac283c073b01aa507ce5167c063ac0321cc01079d81d39581cf107fd81c7506dc86067b81ffd063881af2c75d64b04667e22a36a07986a325d681065b81f400a90a0f01ef3008542404016067b13f0a62b1078fc18c1a250a0d8b67606db419e9c97d62b046dc1bae074cc187a067d81b245a50618819ec0778002ea5c41071b81d705e33ca07cc41cea07c9c19d8b9ca41e019ed067bc18650619d9f518c1b3919cb898c3a47f1dfd8bedf59528106bf9aa836ab542960b0406765e567f5ec952d61b057cc00a06740a09419ac0a0b41e2806bd8326e1ff529610a041e355f10649d5f006376e5064b9dc18d8012d1372a707d1381c03b2a041173078d18067e8282b072ec1ce17247ba7b67b07637367251a10a0a41ae4069f06b41b240075422049f82830123073f0407191e9c1af10ecb7480419be00cb87104013113312d4274a96f967c7ae6fa064910d0fa81d3f63016c4bb004c84b0a844c01dc1e2f4c19f50a0981cb6069bc1d7c00cba8105ab50d01c6709e89ec1bb82cc1a7406af81b01cf16a507b81094ff4685c06bd9d004c01d19a41e2d4419f30a0901cb4069bc3941a6d6ac07bdd75fe075e81d226641ea1f58ac107af81eb4141c3d)) (cond (Nat.blt j 33) (cond (Nat.blt j 32) 0x1074065e99917bdfb16c03e82881af42bf2b50680ea752807abf71e81003bc1ea70ab069b4287e074d01df407d0b9754804eb41b3400689b84bdc6a01ea50a9069ac1d7a382bc1efd731097b01b710a57a706bfc1bf36360ae5b3006845e869cd07a902a01a6a0a1ec1d2b76406ba83b210e0106b8c1f6d0ad674077c01e251432a18e017215b25b307d00dca80042a82fc1ff06735b5223481badfeca76905be81ae45252ab2b506ba89dc1e18f4017c0e60e76bb7c6881e7f0a306994287607499cfc1ae572b075d01d2c077b07072d1da40261d44106bc08265638079f18065918e4286d00952110432e506010cb951806e75d52815f806d881afc00badd8969c1ae176a005d5ad05ecba81e7807c068f8286f073fc2881ef0077941a81901d6d6af51ce01dc1abe5bf201db709d89d856981ae0769005d02fd717a72306ba5bc41cac62812a527610a041af022a2201ff06cf8025d5081222063bdb9c2a10c2010a9420805b8c1d30439520a057fc016e6ad0b9741ec1ee9079c41d41a370759828686a8341c16e1cc418c1f65073f81dbe06cc43238101e6fc8d654a0419a4005c05c8b859d81fee43e73977173806cc4007f842d45ac2d85c45b8e6aa72e06cb9ce9de1a9418f20cb930805be41f61073d01cfa234079ac197706684806aff2365d68106dd01ab23b65281063ec18ff5a3 0x401e51d307b883981aa80a2e41d690ec078bc1e641a4061a018ac06ff03aa0c201075893b81f69141c3106fbc1835069ac9dc2e01a330748098c4c52c2a2d9528108bd41b2a2ed0b806390007f101bff07af43073c01bed643e819eb06ef43a5006195794282c07afc38c1aa507984ba9763a9ff5ac107c076c401241ba1e007d081bf90e73818635e353307af43841aa30a2d01d6406bfcaa818a7078a9da54d819418375684281702ae069cd2b09c51dc1e01b2f006c81f06f4cb86fcd06507e983981ebc0e006a8828b30758c1afc77f0eda738041f35078a01e3d69ce97ac2d8390282a07e9d1a4021cc08106f981822070a01ce9060b9e8dcd1ac01b2206bf9ce59468106cc5ce5842810ca7438054f3f6d9464147027aa7d654a069d2d86c12bf4a3087410804ba021d50601f654109041afb66e7230190ba302157817841f7c5e406eb001b21b006f3210f76eb2c1bff07abc2cc1a750769018eb0699c1b755f6073801bbd243a81a61062e41a390a299b998d41d3606bbd86b2074f1ef9e807f1f8428a40688dac01b6d079fc1eb70a872080419a0729610a057c999c01af1a506c6e8201bfc07ab02c01a720768418e8069901b725f3072f41bba1839c1a3e062d818b0068e81baa0a28db8c037188c1074c81f750b567c077e01e2da87c62b059f01bea07cc81ea806cc8b8019b6) (cond (Nat.blt j 34) 0x4193b06be41aff06ca41bfd074c0976d076e84e1dbc1b6733276375cb94a07b3f6de810ec75280401fc35316159f8dd95fb81aef26607c941c3b007d4da931f948c0b81fb5541418fe7a4189075fd5c5fa45f43a1d0e01070dc1c391760a180187947407c8c1df006bb41af306be5d8c5941d2a767771075c1d4e586c176806d80cac25a142412b12a018a55dc19bf579007c42d1e8024ae0c03651f64028b906e8c1b6907dfdf901c65075e81c3506bbc1eff007bc60b21f51f33cd9070cb9728044fc1d6a76b7ba56a4e80065213041d7706cc01e01b3806cd1dbc5d41c3216f061c81efc077a41aec0748c1bb273e098915c819ba57400283857a3fd22b472123d6542090448dcf4033f0a3801f752fd007a4933e1341ef187b42b0791de01ce40098731041cad56473706b841ef7070b5da82a1d02017ec7bb237db97409041b790b77be4e04a30ba061965f2d968156757300406fec00c1fb40029428e400cd84b079478479c2906f01ee40e806aa828bb075c41d6b06c901b5b9d524307fbdfcdf99ed48c5fd9ee428b906dd01b2c0b24bb467094f41b02d5eb8186047e56356f004ac794798cd478c28c27e551ecc1ee30e706aa428ba075a9ed01b2b32e1b3076b01d702307f506c8c1b1b981baf07490ef81b21069d41b737f20a2e01bf1060dc1a6d078982c93b818ed33047d4ec (cond (Nat.blt j 35) 0x10cf06307c00329c07a002181a5ee800833a800307406ef001465588401547e20052decc0144b9a1a90053bf1f2005067071a00141a41b3b0040a462600406706cec014900407ca400c1f380020a190064d401946b1a3130677a05c1e0490284186177806de01b6a070985fc7d42fc1bf2070b02150c2012be06df4c947fdbf41faf972d61b04029484410f662a07da41a25001d1d45e3b238c2c18ddf01f41faa07dd81f321e7067a802a5d00106cc41c211e47adc8eda7a05af59c9be01a226270022600fd7ad002481b3e004078065840148f41df70050a2b018630087746ffb594a41007301b62007072075a00181c41c3400576f2326a800506623577e0057c0141b4196e005441b2b00406806c9000c28eb0033c1e2100307cdc00c19cc1a9002066071ac037a245c0a2c70c195d902ea1ce01679060a5fe09d0183976107cf41bf306dbc1b6566e73b7b6064cc1b2f7ee07d95bbdfe41c2f00207ca800818819a70047601dcec00c1801da600406d8800c1fab0020a1cd3d80097a400a1c5b1fe48dc05982f820a0d41d2f072f01c2c061c81bbc4f407c881e6f079841aaa06aa01c6073852906081fbc9ac183006f801bae7ad36b4b8527007e9136f688802f5ea55d818772ce281daa07690192306cf457e6777342941b6506d845addf0688719d841d76070fc5f0187f47a077c01f29 0x40083281f80))))))

theorem ok : empty (outer blk 36 700 37 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 36 700 37 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001d0032ea101001c8032ea081002c003aa6101002b8032a6081002b0032a6001001a8032e9c81002ac03661d41002a402a61c41004b803b6d90100188032e9981003d4036e5941003cc036e58c1003c4036e5841003bc032e5941003b402ea59c100700db86504014032e194100300ba8620402c39402e6184100b0e300b976104006100c87630407c02a1d8c101d00a87610406c1a40261d9410190670098763040000005f04032e950101f00a98520400600098757040780261d54101c00987530407c029d950101800987470400a800b96470400a600b96450400a400b9643040000000f04021d90c100a00a98360402002a60d0100600a98320403001d94d810000000fc100a9822040000001f040261c9c1001c402e589410000000bc100765220400a000e432504007e00d432504007c00c432504007a00b432504007800a4325040076009432504007400843250400720074325040070006432504006e006432104006c005432504006500d421304006300b421304006100942130407c019084c101d00642110406c0150844101c00832120406801cc84810180073210040593004321004000000af0402e580c100b006420304025100432070402401904141007006410104020014840c10061001084141004000009f04010840c100000033c100000bf040000007f0400001bc1 0x10cba7580402770fedb480402750edba480402730edb9480401a70cba84804026f0edb74804026d0edb64804026b0fedb380402690edba3804017d0fcba380400f40edc9380402630edb9380402610edb8380401750cba8380401b30ea98380401b10ca98380400e80edc7380402370edb73804016b0cba7380400e20edc6380402310edb5380401650cba5380401a30a9853804022b0edb43804013f0cba43804017d0a984380401a307654380401390fcba280401370cba8280401750ea98280401730ca98280401fb0edb72804012f0cba7280401f70edb62804012b0cba5280401f30edb4280401270cba4280401650a9842804016b07654280401610a98518040167076541804013d0a983180400fb0cba2180401390a9821804013f07652180401bc0cb32180401ba0ea32180401b80ca32180401b60e932180401b40b932180401b20a932180401b00f832180401ae0e832180401ac0a832180401aa0b732180401a80a732180401a609732180401a408732180401a209632180401a0076321804017e0a5321804017c095321804017a085321804017807532180402003fb7101005dc03fb6d0100400edca6040000004f0403b72881005c003b6e9010029003f2e9010028803b2e9010028003b2e801001f80372e8010059803b6e5010059003b6e481001e0032ea5810058003b6e101) (cond (Nat.blt j 3) 0x403a20abdcb21090403a0dba210904037edb9210904037cb98210904037aba72109040378b972109040376fd62109040374ed62109040372fb62109040370db6210904036e33db96210904036cb95210904036ad652109040368366fe42109040366364fd42109040364362ed42109040362360dc4210904036033efb4210904033e33cdb4210904033c33aba4210904033a338d942109040338336b9421090403363349842109040334332b742109040332330974210904033032ef64210904032e32ce64210904032c32ad64210904032a328b6421090403283269642109040326324f542109040324322d542109040322320b5421090403202fe65421090401b10fedca80403200fedba80402340fecba80402321ab0edcba80402fa0fedb980402f80fedb880401a50edca880402f40edba880402280fcba880402260ecba8804017d0edc9880402ec0edb9880402600fea98804023e0eda98804023c0eca9880400878c02391f90cba9880402e10fedb7804016e0edca780402bd0edba780401f10fcba780401ef0ecba780402b70edb9780401640edc8780401e90cba8780402b10fedb680402af0fedb5804013c0edca580402ab0edba580401bf0fcba580401bd0ecba580402a50edb9580401320edc8580401b70cba8580401f50ea98580401f30ca985804027b0edb7580401af 0x100fa7b2a5da4100f9f72a5da4100f947c36ea5da4100fec6d772e1da4100fe7b2a1da4100fdf72a1da4100fd7aea1da4100fcf6ea1da4100fc4fffb661da4100fbcff7b261da4100fb4fef7261da4100facfe76e61da41011a468f72e5964100687f72d924101197f6e592410118c5f772e59241006d36ea5924100dec5e772e1924100e976e5d924100e8c6baea5d924100ee7721d924100edf6e1d924100ed6ea1d924100eccf87661d924100ec4efee61d9241005a772dd524100682ea5d524100ee7661d524100edee61d52410058772d95241010976e59524100da6e6195241010844ef72e58e4100d9f6e5d8e4100df4eaee61d8e4100ea6e61d4e4100fe44cf72e58a4100fdf6e594a4100fd76e58ca4100fcee594ca4100dc4dfee61d8641004a7f72d824100fb7fae5824100faff6e5824100fa448f72e58241004eb6ea5824100cb76e5d824100d8f6e1d824100d86ea1d824100cfcdb7661d824100cf4daee61d8241003d772d9424100ee76e594241004aaea594241003bf72d9024100ecf6e59024100bdee619024100cbccf661d9024100ceee61cc24100ebffb50c24100eb76e50c24100e9f6e588241003df6e98424100ec7fb50424100ebfb650424100eb76dd0424100eaee9d0424100ea7b590424100e9cde6e590424100e976d50424100e9bfb48424100e93f6c84241)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x61da50ec10158e1d650ec1015861e594e81014fe1e590e81014f61e550e8100b9f2e750ac100b972df50ac1014de61f50ac10169ee5b50ac1016e650ed8ac1016ddd0ed8ac100bd2a5ed0ac1014b661ed0ac100bc2a56d0ac100bbaa4ed0ac100bb2a6d90a81016ad0ea58a81016a50ea50a81014861d658ac1013fe1ce58ac10168e10e58ac101685d0e58ac1013e61d650ac1013de1ce50ac1012b618e50ac1013ce1e594a81015dd0e5d0a81013be1e590a81015cd0e590a81013ae1e550a81015bd0e1d0a81015b550d90ac1014dee5b506c1014ca10e986c1013861ce586c1012fe1e588681012f61e548681014fd2ee1e4c8681014f6164c8681014edd64c8681014e5ca4c8681014ce106d82c1014d1c86d82c1014c94c1086d82c1014c0869d0281014b886990281014b0869502810129e1d2582c101496106582c10148dd06582c101485506582c10148a086582c101481c86582c1013f9486582c1013f13e9086582c1013e886590281013e1486182c1013d93d1086182c1013d086190281013c886150281013b5505d82c1013b9485d82c1013b13a9085d82c1011b13a885d94281013a085d902810139885d5028101391389085942c101389485902c1013812f9085842c1012b7fb2e5a4100fcffb65da4100fc7fb25da4100fbff6e5da4100fb46ff72e5da4100faffaa5da41 0x406edcb9fe6b04066b87fed6a04066987fdb6a0406e7cb9ed6b040623cb7ed6b04062bc97ed6b040629b97ed6b040627a97ed6b04063dc87ed6b04063ba87ed6b040639667987ed6b0405ffc97eb6b040635a87eb6b0406e8caedb6a0406e6c9edb6a0406e4c8edb6a0406e2a8edb6a0406e0c7edb6a0406bea7edb6a0406bc62787edb6a04062587ecb6a0405ebc97db6b0405e9a97db6b0405ff62d987db6b0405fda87d96b0405e3a97cb6b0405f9a87cb6b0405f7625987cb6b0405f587ca96a0403adcb9d65b0403e4ba9d65b0403a9cb8d65b0403a7cb7d65b0405f9987d65b0403a3cbd975a0403baa97b65b0405f3987b65b040663b96fd4b04037bdcbf64b04063fb96ed4b040672caedb4a040670c9edb4a04066ea9edb4a04066ca8edb4a04066aa6edb4a04066886edb4a04036bcb9d64b0403a2ba9d64b040367cb8d64b040365cb7d64b0405b7987d64b040361cb9d54b04033fcb6d54b040623b96d54b040374a97b64b0405ad987b64b040370a95b64b04036ea97b54b0405a7987b54b0405a5875964b0405a3879654a04032dcb9d43b040364ba9d43b04057d987d43b0405edb96d43b040579987b63b04033ca95b63b04033aa97b43b040573987b43b040336a95b43b040334a9b973a040332a9b753a040330a9b743a04032ea9b643a040567875963b040537565) (cond (Nat.blt j 7) 0x1ba8d42b041bd4ea086816290cb531806d4f50ac1b5d983a058e81bc7ad29528c02a1d48116e694ee9ee50e816d8a1c2356ad761ce8101b85b8ccccecde2e14b13290611a74ad2b173a009860304ad8ce0e893fdaa803b659413290623c79468d8d029d50a010650c8e01dc02a1c8812e35b407a1404a8592b12d13ad1f11e803595141ba8d64b06e9f596c1ba8d65b055cc2a150a0173a842a06e17592c15f80cb853806df614e8133617992c101acce8ce2b144ca4b4a14a9bad875a0402a1d5010a8752804ab02a148601859642a051b11aae1f592c1d87e64b0432e1d601cbfed8a0406a94772e547d2f75fe47947547f4b66295745304ee4bc4a50fcb98804fc8bb8de0da0bf8be01e83f2886010097603049d32b650a812a30a97428042a1d0a0116746d5c3fb66201bad983a06eb66168100ed94505095bb97ba7d43b06ea350ec15ea5e05bc853962b06dcf50ac1b83d42b060e590a81839652a060e550a810fcb738043f2e0e0143100d64210403594941239d97e64b042f82f02dd506010b85308044c8abad975a05d4e582c1019b4025d90c10fc00ed645050a4fc478dae82a1c8601ba5d43b056d94dd90a810a8753804bd42d49afb595024101ccb2bb6e68101cc32bb6e28101cbb2bb6de8101cb327b6de8101caaa7b6de8101ca323b6de8101c9aa3b6de8101c919f663b6de81 (cond (Nat.blt j 8) 0x138036e50410ef4f353b7bc2356a6b93d42b04032e4d0167ab3d642a052a13f0e9861cee085602ba06cb87d42b04f52f66a0065413043087541804f0710fe12236b014e94d0e89f8de9801d90c010a9743804a52a6653f83b200cb98405ab909c02590c010cb9438053ccac418d453756edb87549076e5d524100cb97404806c40196dd750ac1463087521804d9001f1b97d54b04c100155d9c841e549cdd54b54bd48cfb41921ea596810623b00f328cf032e5ce0142e5f50ac101cd55c9bf41d42b548cdc54ad094eac4842c03a8ccc2c8195b95889791689ddddcdce8bf5141ec82f6e3590a8123c859643a0402e0c90100ed643059e1a8803f99141739642a043a12c540a9753805def65f90ac1d97e54b0765f996c1ed975490403950cc10a97218057c4cb3f995024101c99c913f0fd8bd166b65f37682ee0cb821806e3650a810a64aa43c0632f80cb8428054f95c16c93c4cfc1f8c84281de8dccf8c1ed4c13852fc2c06b42ca16a50e8187a943a060ea5068167106b6670cb87380432e0c601b8d975a06e365ce81753962b05ce594a81b8d753a0429ee3595281b87d65b0538421d50a01b75d64b075d7992c10cb7538072ffb5e8101bbdbc4f84afdda01b0bbd03673390694bf4e753033706f3c02ea15416f25e95af00a852204b8432d48601b5d982a06d7650a812b406e47273b 0x4717000b060c4c5a842212c38d7c32e60e011324395a13ef5a9b87d54b055e1acd198513a2ba0a06ed6f972300f87340428c5a85fe1ffb528107a0a353607bb97d65b041c42a05a8ecc0204b50d049870fed97805c91684fed157b3e94b34252273af0a96528054c829458ced01dc1d41c4e975d42b040104a5c855f8fe0e2ba322530224015f4fdc4843cbfed9a0419849dbfcc0d72382b856652e320222015ecfd55d41cc194f494eca0618418265695653ad4b946b2314a71432e1d2010fc542a09a8a989a15c1be439c4ac3a57861ea58e8187a942a051d8dc801818225e076b0e3060b13e40358c9415763a84a257056022c466060f12d0fc01b8180a5360a03be5785af4780f6b87d63b04dfc3fdba03f8f9ee5f592c15ed06306a0cb9758042984b42a02a55a42a82ac2b4295bc01f847f647136d015c8fb01a8971bd43fae620156b5737fa11bc1bb9ba81adec128cfd47dd2b548ca85fb03cc9a44d4ffd585a963a043fae960137d1325e83bf015b8fa019832e6120152d5d5bc3753842b044c43b8fe807f456b3e50630cb98580545b373e0b656456c5ed7b66e143a556294a03e214e50ac14fb0e07e42a7b85d42b0476bbb87d43b049ec32e1ca010cb8718051dcfa489cbe61ea58a815364e65ab6714242762e4653d62b04ddc2d838405ab7360ae5f169589795fadeb9ae50c8d)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x43fb21e01c8ed95a0723b59681953d62b07fb588241016f068032a14e011a1c85d64b047d03b214e010feca7807b3f66281ecfdb8a0403f651414ff00d942204ff805ed1735f9062b818b85ab009632504366900dba85045d06845d468c5dccb45e1e806c805ea2b65ee00a8743061ea59281ba7d64b053edb88fdc18a073a942a044a1dbc006a062c168c32e5d2013725be0a80f00e90629c18a55e66a75a000b632505fb578d79c68c321d0a0106ea8cb97a05da9ce550a81b95d64b0432e54a0187cb95a044aa5d7592c14c491dbc02150d011d6bcfae172e5281fed9609053a493834614ed66885a964a0405f32ea16d8ec120068187a53b5b15b5061b8d00d942004036e51413003b649415a0c8ed97a0418661d7b6a16d0ec10eca85804032a1481ecfdbaa043fb21601009dd0cc3b18e805a65aa5ac0fa0f814ee8ee032e50a010b0db9f64b04710575a942a057e89cc05a65a85aa4b614329d4e01a75b64b05d6a592815f64b7016f069003729d410feca88071d7592c1ecfdb7a043b1d4e01016c96b10b0fe84d98484f574b80cb981804eec183813a166359068126c0fed64805c0619850a5531722973d62b0405a73f54c4e12ccedc4d818345ad427131481910fcd577183e1d0a01008743404695bf85b41f54f55f41826973d42b05ade61750ec107f7260a016e0ae0a80703b9 0x46902d47859c98e802d94941237142dc3bc32a10a014a6a8b654a056a5ac406a80f9154896a85f52d0742c2331764f2b9d654a0439ffb59424144aa806a50f666d794844f84840372e5c14fe064d57d99c0196c67c1f648036e5d415a51321234af0c97428060e5d0a81097542804192922b00d742005fb129c6e6165d0e814e800ed72505ff1a954e5d0a81a8b743a06a2dd4e810633360a80a954180432550601a9cb75a05ab42dc3fb2620127ac9ed75a041add4f58ac1019ad8ecc4ef12c13f06480192a5fd07463f6610cb9728045a81e81c99e9c1c4bc8dc32a1ca011f3064c10c4025c84c123c07d5ea6002e4c9417f07ee7ea85cb93a04b37c6e75721f592c106a4c066407463a4e813812506c674583f018fb6341418f90648d7d81b58e0fd947ed7e737a00a5434047bc2a1d46010ca8758047ad09c8d43015902b51902b006334e31331eb1e90ecb988047b58b818fd2428188018e718da5cb43a06972e4e81cbfd64a06e4f58ac15e401eecbf64b04687cb42a04087cb94a06972e52810ec8758043fb296015c00aa6250670cb9538058c01818992d04903c58660a87b64b04bd439c6a5b98182d063b978589c5ac7a87fc6c0c9c19c6999fa9f2e568136a32e5681a85b64b043b2a1e010c854280435f042e00d9545041954b440710c00a1063856897e018f807406907506b070) (cond (Nat.blt j 12) 0x48f42ba62dd4e810ae0af00192f064b5ce85c819b26736b35356ed067a58bc1c57fd58cedcaa89b93f5f00ba943054b148819a51390ff2ab0a20669c4ec3f93c82915062c0c803d81ecf0722ac061d55b849df9c4595d0032a0d017b2061828ee50a810019a200a943205fbddddc908a49c048aeb595281061e802a1d4410ca741805bc54ea50a81231caed97a0419a67e4128ba5d64b042e5d4e010ca5438042872bb5d6810018a24ee6be3b03e4caed98a04036609010ed98580534e50ef0ca821805bdaa2e50a810018fa725063e1bb17a88e53b9fe52f14b8a2754f82774be4e8065c548018e45f86b83a262a2e50e81060e20ee50a817a51d46e223c33e0b95428052f4a233060e919dcee50a811003fb29010fea83804b3a426807a200063cdbf9b95e800372e1c15e252600ba973049b13bc9b92d5abdacd3f43b2dce010ecb83804ced4b49fc73b137f0750a70bd0018a87230bb4fa007bc3b21ce01cbed98a042e5aec00b874180499d49c7cd4bc91f472c0eca5b943a06a2e5d681060d08bd4e1d0a8123023100ea4f2630ea84180430018756e11224ef00494b82a3b65e813a5f595281013956fd4b4196867f76063963b67967d12d16742906a34035950013a200874360418240d6c469084bb3db948e9ff0bed3e402a10d015ba6b61807e0065a02a59520137e52816266e 0x17018fe7b1068a5d8018216fa067fc5f1e891b818e775e73e67c57e43a4fe0619d698f899f9676a3f42ab066724061bc18317ef7a406a06742e063c6632dd68106c2ab98c753a043a9d4e011bdeafdb7a07abf71e8100fdb45059901875532001a227397fa6f306b7b0067e05d5ded19c18e0703b25ce0135e8019200ed9738059cd5d50c53d4183e067c95f5cc5cd5ddc3b2616010ec9828043b260e0100dc9770725f592c165c983b62b04bb818e20ea853804ff818af5aa3ae76866ea8c743a06a32dd68110f83b1fd92c169cdc3806bc6b407771af79db99a15a9cb10993a81833067d5fb5b99e8c19eb16843a062ccf215c9ca8ca01922410902f440b92b036298b654a043a3f6d9424117c01dd06b1ca5b32576b665567067c9fa9b8de8019e8165437062c0c35085ee90062e838114257e46fb2018ff1418e776f0688c97334841316bdc9ed65a0403f6d9410e4179006a5dc5800dba950418e3776067b9c95f99afc19e4161767433062b29ced8ac10eda73805c85da5ef9bd4bfc32a50a01a9d654a05cac03b7280100dca97058ed4f5dda5ced8ac10ca973804fd42bb25f596c10afa75d64b05eb2616d8ec1062ac2c432a54e013f50c9542804182998b742a05fa818ed6bb00d74220403f5d141066e19e42a42adbbc416f753b62b042cde9c2cb6dfd92c10b016500bcbb2bf5ec1)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x13b23ac0fe985804ae82b819c1938008a440fec958045881e83c42ddf9db8578de951fd58c18ac061997acd132101edebd0e4bc01a7f1ad363069901a6e73f1e14b3064b018707a3067fc3c818fe3ad18bc4547395cb73a04bc8193306401fb88981e03bc5f08882d5f95afd785e8d1f558418aa061917a4b13000db653041e1eb10d8bb41a7c1aa069adcf1fe41a611be4b0064a42941a3d36007e7bc061b5e818b083aa2eeb73d62b045067ec1920063e81c64edd0a81a5c983a051b4192c0720fa32706282616d92c101fa1efdae56ec1a380797b7135a8cb73a051a800e8604cea325ce8146837c06d2e6001b82adeedad56ddde51cccdc1a62060e9ccc18344ed7773b74841361f80e5c9ed64a06a3250e810e401ea1f84f0a87b86b25b4776470008742204cccecc3aa10a010707e5068f4183572e068cc6c128818fb0710690eca73805cdc1f81fc1a2e7ea00dcb93056e1a00ecb9405787b3f6e6811215c03f6dd4106697b654a0418a906085089de1598ae7fb2d82411ea32d9281a7cb64a04325d4e011ba85a743a041d818fa001e9ea9a91699da1188c98e99498186f068c418297227bf0689c6911d818ef06b72c5ae7665f43ea6a678ff1dc8ace5d6d92c120e84c909e802e5d0c14341818f785a973a043faa1601eafdb9a07abf72681259b0187d53a002f01b818620c07ab072 0x198cb42a040664062850e81a36068d018a9125064c41de4f1d0a81dc7f64b05b811b818ab5ae73cb42a040069f5ed0187576e7780e67f66f04ae5f23720a91419330c2910d18d818a5060d420619cb281c83841ec1961063bd65ac6606be073008d9ec4394187e7f56ef5f1101a2d064b144a17b34ad3710a80eca838058d01833069ec187376c064c4288a570062e57e1a13f442a1ef1198bf41aac1ba7760bd0be069c47b938019390642fe4818cc82972dce8107e064f81c407fb233201aaa606e0295dd0389fc9bb17b82ec2f01a6b069bc1a797b0061c5da87b12f819370ac7ea7ae068b85a11f8406240186632dce814c1dc03b2a08101fe0289dc42fdfbdba57ac2e02e41a767ad061b9d9c1824069b07a52ec19340b04a736b0a97e77ab0618040c2e8193e1f60b41fd060f10b54ea9fd7b041a8da41cc1ec18e706b5a46b6008b820bd7ed6e75e97ab4a53693b30c1822569062c8186c5f14c4e0a0a17b543f2f60652be0626215fb06c07301fd48b42f1fb1b997a1ea9290da0ec8183d060855a018b1061ad7c1213724281ed10f8bd4190299f901a69069cdd90799fb819ceb87ccaf4193b0b701fd08b1ea42ec18207eb6e55e74a3567062c0186a5ef444d8807f7b343d2f406306a8c6c41f81a64069a01a727631e54b7064c0295f8de9c8a03d5fb4716600fec94043160311d88) (cond (Nat.blt j 16) 0x17ff7ef2819ff1e00689418a81a500b9752041a3b06af5fd018b57ae062cd5a9ec1fc801d50d8106698ee0df8cfaa1ed96c11f2a8cb65a04de6172d928137a1fc1ff0018e6105fc02e5cc8163472e06ab41ab77ee062bdea08a85d802d94d41334533065d00060dc9bc1ab57ec062b5e9818ab5627e206aac8a18c9fa83a01863060b819aa4fa4e6060c819730c1e0ea83bc18f33f40791c606b72a0e31790a10609024260ee0f03a90bb3e80b526b07d0018367eb062b18c4182d06ad1e9418aa56106aa889d3e4021d0c01063c4510385ca01861065c43b418a57bc0e67e0063e461d3885ecfb2632d8a81a9cb64a04694183023a002f51edfc4cc80060c438819a4060dc1aaf7e60629de801aa5222060a13d0196d0e30e4060f43a418a17b806295ef018797e07e40a00ec307063d418b7061d43aa50a010ea9738042d03ad2f01963065d45d43c48f82a0f90182cca9d64b05feea31d4e8126200dc9750429c1821200060ac6061fded9f8018224ba37e3e806aa418a177a060dc1a7f1fc4ee0659c38c2f018310bd7fa061cdee9ef8f9032a5d60137c00a973604bc4ee819370eb12a065bc196b2270e522e660060fe9725ce8162d0ac0a807c184009832704006098187a7b17bb7fd4b53793e30b77f5061b81a7a06a90187c7751f77ff0783bf2242ee065b03a0043c6e44725b2 (cond (Nat.blt j 17) 0x654f50ac123523b2370019c18a6063d0182b0ca7428069ed95281060f4186d06bf1fbc1a078d606a896f418e60600659850a0060cc6dcfc49c019ba06243918df8a98ca0ab87e0ab419e43790019c182c068f07f4f08a9030018dd0698418e40661e1781a78063c01827060bd3ec98d326e4b513076363f00d43006270183a068e81af97ec063bc1947813069fd6e818e374196300b972204182507c060bc18a0061a431b33ed26c066d9e435009732104de4a84c8caa47ccaa019bf374001881a3710a7d9060dc1aee060a403995141068f018bf1bc641a730793f906bac1af57e823f060a8182c588a08c0856c066fcfc4edc60ca8738048d48a88b15d48c09ac8c889802ad060a818eb068c81824270ed9f64b058dc036e50c127e010972a3996c13b03ae00eec7bce42301640182e068b990638dfe818b707106b8c1aed0609018e57be260060881826061b2a72d8e81065f0be2a72d96810a9542804984320a808b87e92847f87c0efce8819ae2d48c4b8321d4e0101ffd844b068bc1ae87bb062f941af00b9742041a6d5a8062c4b0699419e423000dba750468418f606691cea58a81235dca9609058a407f43c1a241e527b068a818ad1aa1c18b97f006ae41ae37fa062eded08d9ed9ff01834153f1d72d92813af27b00db87504cf889c19a91f026087cb64a051dced402032d95201 0x12ec4613b02a8067ecac8007e0b660a6f72360fd66106bf0186323c23424aec18b1a9cb43a0419e133d06199ab9ea019271f806b060f9f06adc183c3663a663c07a06288790fb01872062e418fb07506abc1b2706cc41868064a418222a40609019ef067ae1f2e4e81a87b63b069f2e4e81062f899418b40eca758072a3596c1a75b43b04fa819f526d42726e3ed2713ec010081d9bbc8b83d41b3866f33f063d07c41b81aa86a77a106ca8186106489fec19205b7060fd4ac194193a27a067a0bad5949cc006ca5ff018ff0751f006306abd7a81834241a3c060f8552a064068e8193926d0971a21e93e5062ec9d479019e727906566e77200b88183d114a4186f063c81d07bc1b01aa6065c9106b908068ec1b28060fc19207f9063f96d419360ac6a5060e5dbd49d1c59b599c7b01af65e31aa0659019e61772e937f271062e86d4ed5700a821206eb650a81066980064cc183a062b4276c52466a06bcc69cee019bf0019320701eb06e6a177b063e81831060e4183d0cae89a08d09e4fe54fc186506bf0253d3bc23827b5a527a067880063b41bc7a819c29c1b237f64342233a062a0679ccbc8a4006e41b9ccdc1873062a81ac18ec1e906606a80036e5dc1068d018f7060b82941af706c85fd09ac1836060e10e05e8518186206be4423400ca872053348ed5dd68419ea2773fc232261))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x13f3141ae75a0854960b042dd50a016e05280cb72180400b87528041e9ad4efcfb14a400638c18aa06ae018765607a86a606cbc4063ec7c41a2553b942a04506d801833257fd0c9ad50d46067d8780196442b3b91e623d72757b06284fed3f47859f559cc0e443d6eb1e7434061c418791ed1be1e80ecb5380435225264663bc5780770018e00629c1ab52f80c1b3e060c475fd7a54306b3433061cda8d4f44067d06f819624293b71e423b7255793f9061fd9d55946a0ab8196e6e91e543206cb0186f061dcab4fed9bcfd819be577641d81b47ac6f018fcd97f64b047b51981a213ba001ab1062f81ab32f6061c41b3c060bc55fb7a342e6b14316a153b00a87340419f11bb064fd098ed14f99c95881a0694aac196b06ca4fc5a98186c068b46d01ab2b650e81067928ee10a81064d4aa1466a066e40062e8bc9dfd9f41b260bc06bf95d419e6061b54dc6884061a4025cc801067d419f1067bc1af35783ae3eab7d943a059d418e8062f8780194f8c6bc6c80061a8196334277c5346b867a063841b231b73e8067bc031a07d064a82807ec1b81aba060fc18fe078065881f9ac5eadbe41861065f81b2a06cd0186b064b018252a70609c1865061a4da48e08d8188ea48f83fcbb198d9858fcb062f018a52bd1e7061d435f31680b72aa00b8732043e0193f2aa0732672793eb1bf2ea23e 0x1322a5b743a056981832128064e5ce8ca032a146010c18f94b3985b43b041967007062cdd8cdd8e82165d06810018ed062cc19741320e206aec036594c149fa9bc0bbc19c3fc1b7106dec186c2ee06d068e51e04061b818ac062c0ed4036e5d013bb3732ef00b9736049ec8d8cec18ba2fe3fb3fc3fe3f6069849d4be0c8c006bbc1aed063e8cc9bd418a9062b41ab97bf73f7235777ed46a42e6bd1ff6ed6e306d991b019ee6b36b140f1c29c3065d018e91e41f722b068801a2e062e50cc03aa0d011f7225065ec0063e01aed3300629def51a1badc847f51a8500d974107b5fd92c10a3301ae5062a55cc6f9ae5d2e406691abc3e11e1bc4b8dcc47948a729fb5ac11e0237001ae9063d0cb0a2418a75711bc7b96b76cb8819a200ba87105c9802a5088106791189b95bec7dd1901b3e6ed06ac5f9418a7065a01aaf00d9745043b650a014252320d0acbe41a46f402a1d4c1068d419ed062b86fcfbc19a31e14766a20c006b8c1ae14226b73e16b106ce90f9b841926062f47f07ac2c81a30068887f87b10b8197042d3e73ec3e0062b4efcfb9aedd52582c10018a127d2b6062ec006b8018b232306da4183c498a1ec1ab81b3743b6be061f95a1cc15061e818a243e3d69019ff062a90907a5498196d1ea1ef4346a62663e252a0b8541804b064887e01a2c24197c21bb41dedf650a81) (cond (Nat.blt j 21) 0x1060a5c9400680ab16306ed41bbf063d819b7062c0cc819300b1060b81a7d7344bc06ec5e067e442c036e510136b0ec009742004188ffc0376073064b4182b7316b1067e85fc1bb206ef018f3066d018ad32f0ae069e81942a1ce418f12a047753100b6540045fc9f018301e998cb64a055c41929157be5f2d9281081801830276001bb8063bc19b0062a418ed1f21f31b808ec004ea17f36d009f92a948dd9caa8193533f00dbc18e606498182472a06e9c2844e41bab06ed418ec066b418a63280a7069cd2c94067bcf803901b1aa819f316b0fb693267067b4300754230418f5125277064b4072806e941924701fc18e843543618506d901a690698c35b800b9741045a89ec19b437777701c9818e6063a091bb72447047a16b859742a0419293a8009f85ad6d0036872306e8018ff5c1e84c92c818bf0638c1abd063f427732b03a63734a227c27773f2e006990192d32527d27e3371ee14a90a89b2a301c881b7f066bc2620165068f4036606eb018e306690187d065b254ed8ac1063e81aba72006df4a0679418ae07712f4af062f018e000db743056bc7bd723242f0cb7528049fdbf06064a0cff2a7596c11702b20a95218043b254e0195cb42a04032d4b72781e32795b71e40018f47f26f806dd41bc49c1b7906e8c18ba065ec18742f60750698528002dd0c01064f018b7069a81a66 0x464b64b8001bee67736c06ad00772061b0807e193a98c0193606fb4192a06ca93a4fb4fb97f1ee90a848c19262f717906fac1bf5063a0cfc1abf06af41ab966c2f44e22f62f54e026e6fc4212f8a8cb93a04bc0be81aaa066d8c90021cc9c12f033927f01dbc1869141ec34e762d064cc192706c9d398fa8fad7e5edcfd048019232f406fc818e5064ad3b91bd48d8acdad2a819a232608ccd2c49accd0cd8cd4ce0007a101bf106390192606c9824e53e93ea46e52236a1754f532332f76e061a13998b019320ff06488bcc30668c192832732632932832d37a32c0018ff765362060ec0065c42066841e05cd3cc1bb576c2224ea33a7b4061981aa54243b43ee3f14ef063e93d11911bcce1390f85d90183c0019700770ba06fb819250679818bf06385daddbc192306cfc295006bac036ea4c12207a05ee061e1ea8898186406785ba0aa01aab381ab510cf419fd21d893847ccf94032e5d813e52a9469064b529d1c41be44a946f0a75438040065b0b06ac8285dacc061d5e9c19be6e52a506aa01cc7f43e1d9c186106cec2d85b81bea062f418ff00d94230418f272e0ed94380418316a12a642812406890192946a067e2ebb6528106efd1ab6e9d82410feba880402550c017390609caca5fae528100eb97604ee83add4e013ba43e00277d066901bb606f8018b332a063d4dacef01bae)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x106cb01b283ea0e6068b01a2a1f557700feb94045064fb6dbf52c1eb6fd4b048d88d56f15bc01d884017b9064c418bb3b35f914988dc08a00067841887065881c29272066c01b273e5066e03841a275723e6068941b23067b5aa81afd21bc0187206c84183eb63d42b0447b7062e7f6d902415f6a5cb63a048f8db089005ac5694ab5b05f27f422f0609019f32311b6400066f018cfd1d00db64704193c0679c19b20708da901af7973b42b05ba41a3a7c186b06be8183726b066a419f8fed632905593fb590241ed6f54b04036d8cc1064c5eb4196f56206ab3fb5952411e917993b652a05ec51b949d902811c1af906bdc1af53b10b367806aac19f9067dc021d4481563517640a04ed82a5442015e57e795b721a05fd819e56b21a81b452a56c56822147d223c97d42b040066b5423e066ce9d6d0ac1066e25d6d0ac1066881bf3674060a019e9539953b42b04021d4c014713b8222068fe616d0ac1151855854f41a2e066843aa54e010669260ed0ac113a07d06ae9fb4197322117ac75d42b040065ec1a244a726a6a706a824edc8681318520a042a4c42010019a018723106bcc197b068803b590a01a9d643a041b3306ab0036d90c193b642a040081bed00192f2c2065c4186b62976d4ed00a06cb02801bf7063a9dd0192c7bc061b90b0fe484eb4ec3ef632438064e034f34b908db87 0x4ac819f05ad158e18d819f60819fe4356344e94ef07707427f2670630c19ba06bdc41e506e4bb7fe001a200a7067dc28419819a172f5ac061f41aa00a56d6b882b1067bc1a2612c3d0bc18b6dbd52c1074066e01af5fdb6549047881ad2e1fec0067f429019f407e063065f9cb16a41884065d8187a069f428985ab2ae067b01a296a6063d819b806bcc18a41e106a7fa4b707306b4e50715ec653d42b041aa298b653a040067e828419f1061dc1a7a07f556a01ec180197b7290a7642804aa819e8067fc1a2500fd6450552569036a1063c419b306bb8187f1bc0657f54b206e06d4e02715e7ea7fd6b0419f00019ed7250e87218056841a21070f5af81b31718b17f98a84067c90a58a02f7b2ff52c14e227297cb42a040067c819fe067a41c3a6bb06cb992a33f95a33642ab5bd6ff0c97218040067c01dc19e7061b4b57e071581971067f01c386b906cb1706385f8ca841b63067adf9c18e96270c0372a481067b0aa02e0fd9a88d8419ac5ba06b948ec18706367e82406250678c1b6b06f50196f067e819e5070d9adc1b2a549b418bf7e16215604b60640075212041ca4d9751090456210b426a97cb65a0725f552c1dc975490419a47e206afc30018b97bb53b36667d061b58c419a57e106afb6d9502410019e65bb066f419cc0659dbd41c2e061dc1b260618c18a3277066d41b65) (cond (Nat.blt j 25) 0x4c061675a65db4b050b8c001a740fb32506f9c1a6f67b0670a07e1069ade8c19f5a96db4b041964061991728068c1f92a576d2c10669c19f1073b01b680648c1bb206b8019f506b8819f906ac0196f0c86428059c0a66c6226e20ca641804c9032a596010ca952805a9d8f290a816e6da9fb4b0419bf3f942506bf01b6e063fd1cd806ed019a70649c3b194e015bb3f69a81a65db2b040068bc3bc1a3f06f959ddd066ac196506266906466f6c1d1ed4025900c16d9f81a3c776067a325b6d2c106ad819ed17700dc9470419e200cb423041935060dc3a1d0a016f8068801b39063801ad9a130ec9428043b259601fdc940904eca8db6b06a1f10ac100ca865041a610ea8738043aa1d6010fea878069972d2c1064e818ec0ea7308041ba0063ce9f194e810ea6538071976d2c1eafdc6a040068c0fa01a204a5ca9db4b04000eca9605a8da96a3250a814a13e4001a2e067d42d40372d8c1664068898e01a2406ea98f03b660a01065bc18a9518c4af41b7f0689d8e41af8063a41a32068e01cb206b0608c1971065cc197d065e4192900a7325043fa9ca010ca9728043b25ca010a8642807aa3edac15b76230ea8218049a2a3258a81ca7db6b0419f0002a41aa20a7067e4187f06709fe53064001a210a806620197a067e0187e06a84299c5af0a2067066881a2d071a5ba81b3d068730 (cond (Nat.blt j 26) 0x16e30b30f87418041abc0eb7747304e6060b01a7c07387ca42a041983fb18e0106b06ecdd7290e81c65ed4b043aa59601065941c22064065d4006ae41aa016006ca41a6006ac0196a06fe41820064d838419aa062b01c361ea36a070b02e01c7c0ad6e86e06be070f1bc0ec82b81dc3b618e0106ab419fb76d074069d41a3506eb819630ab0e47e7060941a39068dc1cc195a0a607b0eda87804036a19c1062319914dc3a1d4e0132e0dad81dc2c41e81f0cec1ab90a7066daa3259681441f4196f07e07f0a00a100c0a8653804196d0ed9658069f25968187c965a0765bed2c147006af11c721b6d2c10ec8658040132069c9ac81f82dc1c2806bec1a321bc07f6e206a8019c1a2806a89ee81a2c07906e61fe01981a2a064a02cdac03a9c86016b9064ec1bea7f1073d81bf206fb1e8c1c16e9aac7f03fa9d6010a864080429a9f250a81a7c962a07abf6628172006aef727ed2c1067d51a43a188601a5c863a07abf72281067eb21b50ac1004944981a7f30cc01bf2069e9a981c82adfb01a767ae06880d067f81970061c9d734068f01b75064a818fc0c7642805a85ab41aee06894192f06ef9f9402190c0106ce41a26073a41aeb068801bfa67837462e6ee0ca640804ee8cc0e6b541bd5bcd1965db4b041b2b06714193606f8ddd1d72a4e814270600fec75807b3f6a2816a90032194e01 0x57070b01af5441a7f07599f9c1c3a1c8074bc1c282cc7257f117f167067dc581cd5cc44bc4b41afb001afd1a31a4581c2b06bd0197a401a7e075941b611fd0718daadfb01af67e6070e461dfc01b6d06a9019ae070f418640a106ee4eb81b23141afa730a9c753a05e94196306adc1bf20668cbacb065ec5c4dd7abf2de81376cb6fd4b045d81a73001af917f53106bc01976063c120709cc069e81d617e2070d4025cc8c100a9734041d2807084415bf81d2623b7ea178067a018ea3a80719c192c07290918036d9541081bf006fb01a2d06abdea43e05806fc052d381c23074981bff00e9831041aeb1c1a75074f1ef403a1cd016fa327074888dc1928072803d84fc488006bc8b070801d2106ba45069cc1d3a7bb2360748c0260c8c1075d41bf13a206b80ad662d94a815aa063b4006bbc5d8806ff5ef82069c05c01ae6065b03dce801af51644fe1fb6a467a5a8069a8006bb85d0706ff1f841b3e069d41d3a201ae5065fc1c2e00963230402a58d01061b4df41c3f06b9cc76107a6f96f30790ea971805c65902810e8710804006ba05bcde41b36069ac1d3206afc196506b065e41c28066e418bb06ce01a6f074d01c3b06b8c1aee06da05b5000a943407f6a4ca417f9a93d42b064e990a8193a742a06a4f6cac1074f01a63068f5cec19f3067f419ff00db64505cd9a9aa4f2cac16e7)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x11bf067f1bf81aee075e41a78061a81cb30b306bd01dbb06ddc9072bc1cab061c2a1ed0ec1061b4029d4d01066f00194c9c1532640b0548432e5c6012bf065acf5f8063b5c64c82810a871080400651f237f201a30066d8186c064a018b8632064c1d6590a810b8721805bd42e5cc601a8b973a04197a32b498e18851065920ee48681b8d652a041be700180186b062841b3106da188d4dd9802a1cc6016f206581ce548681061f429d48601b95d42b053c80641b3f5525771e66c1d65069901836071fc1fc1ae00769c1cf2464066c8197006098186c772065b8032a5cc14a30659c193506cb41c78009721205f981b736ab5a05bd4bf6832e4860106bdc18e0e5c8681859721a07fb2d9241070bc1ab24ab06781c90bf4684696e7594a81064d57c97c466e60609d2981c660a8310805784c5d902810cb931804025cc48100f071e41c77071d54dee5758ec14b60a851080432e546015ba519320a0401c196f00706bd00372d9c1007065b80181b2a00dba91040101aef46c003073800081ce1001b2553d1ac3b606d8c1afc06bd019a21a6781c33070bc1d36074d1255806a981d6d7ee07185339cb0f2018fc327640a0486f36bd6af16eed6fe4b041a7e06af01a7a67e06fe6a7adce8116e33646dd790ac146f6af0719c1c652217ec06fe41b67a9cb73a041823172518320a045c001a4536 0x10028c8d02a418b406ea99819b1891be19d1aa019f6073cc1cef52753106fb41be353b6189d6c819e473963ac87d42b055c14e405e30a50a7076808bdcd81b2606ea01b59e59ac7d41b64072847dc1a34062c81db106ac018a2073ac3ac1b2c06cc81cf36730769d8b0406ec41b7a281a2473573773a067d818f406399e066a01ac1dad0c1a0bdca764904fb400a35e10a522d1f306d881c7f068c9cd01b24073941ce14018a406eb5b2fa633064a9d7800a407e22e062bdf94463b15ba01ce406294021d4d810628819f466561306edc19a406bc95c1b8ee1758ac16ed008b019f04b8063c819e0731008ac28018ab63c6636a76a066b0668419f127c33e401941c323e706bbd4d8cf6dd758ac1063016e81f08a41f81cea076a01b2906dfc1919a81d7e62322672d06bf59c19881dbc1ec06cec1c781ee0e206c8c1cf006ea01b71409a73b42b050d0f9003729dc1ca7d42b0729f596c100a7212043b288601cad652a0419786c18be487ddca819e6067916c819b26335af67e5b1634016c88801d81c01d07f87901b33071c07981a2372506bd418a1076801a7f061c41cba1e200d6437042e41afa077841b76072d41cb1061d88061d329f50ec1a7b853a0419e20678372a5924152b1d4e13e02a5886012e8065c9d06b91af2172d8a815f6535538001b56ac7e41bc1cbb1f71bd06cb01c69) (cond (Nat.blt j 30) 0x41820069c800e4076d41dbf2702710e659106dd41be70ac73c12a06daddd032590a01064d818e6067807d5dd4321c860107491ad9abc67af6a36a706e8daa01cbe06d8c1b61cb6ed4b061f2d96817fbb65fd4b057e7b27edac11f14621f2001bb67ec3a7061b01a6a06df81cb9009a4e079d42e1d4e011ddc019f4073f5ed06068b019ea4f47a86a84e807b0ea8318060e59068100b97340402e60c01002d81da70b22630b8372076a4021d4d01073ddda81bb807d6a31c02dd91c106d95cb03e81b3b23e53c6757a306dd5af41cb06ba0698d9c59e56b5ad9a841ba75ee066dc1a230650a2674101b331e31e7ec7fd6b05d72d0a815ef002cc2c418be6700635ed06c997b9d72d8a81002bd7b41daa0b10f506cd81dbb06cf08e5d807fc1b3006b801b6e062f0192c072ac1a3e101e3d078ec19ac064c01de173f068981a24068814adab19d18b0193c068b1ac58fc19b21e9729521a0418f70639426af45d8c1ba3068b40076a02bdcf419fc067f81cf9073d54b54dc1bf3561068a15dd58005ea0ac2380a80ae23673d06cb41db806adc18a9073c87e87f5a06ebc1d01a6b6a06722018ab0c1cee073a818af067f59958a5bf58d4263c073801937061bd4c01ba1322008dc2b418ae067e819fc32032253e573575002b19c0ce18e82008d81da40c19fa2dce59d81be773da5b973a041cf0 (cond (Nat.blt j 31) 0x15ba06a896d81a247b9004884804984a0d078c81b310648c1d6c06b941c2916c06eb41e742b000dc647041ba8079c43b41dc192406ec81a76281d71075b430b675a963a04df04fc1d386bd775079b9ad02cc1d6207b068841aa1078003fc4941a746a9070fc1bf6a85c43b056b16ae97258e81101e6b6b1074d419aa1310ea851806e5f50ec17f867c5a3066a800fa0f7069bd6981b7f06df725bb52c123057500aa43f9ec1d4e50ac1069c99e000fa0f60fc06ff43885801ba1078981ba7075b81d686e8077f1a85f0658d7069ac18ab66306eec1cf606aa5616a5b5386070903067f40194c94177d063e81d33363003e83e018a906ee41cf406a9c1d200be1c6b65d42b0418f8301b781e2a96ed4b041da5003dc3d43c418a606ed81cf106a901a666ae73b57d069901bf80a600dca87049664db653290419f63be0b9760a7cb65a056e8406dc41863225ecfb98a06172d0a815b70321750ac16765b55b8003a43bd8ac1bf048a24187e06eb81ce9069f01a3e575077e41b7a064d81d3b0b56bb077bd9d1f0bb356d53d01b6e06bd8407e0750a96538058f07a47dc19efa7ed65a042c400ec081e760679c2b41a61003883ad5841d376bd77b6af064e02b019ec074ac1d270af063aa9f214e815a01f35a9b95d43b051ed69a1f254e810039c187606e981ce1069d1aa41a3807606ee81bb83af 0x458cbccbd05a432d90a01069841b3f201b6b0076422041b6611ef4193e075e4bc019680769dcc9ab9bad7b5ca9fa1cb92cc1d7f076c4bd9fe59fdccfb2ff5ac14b96b10698ff5950241001c6813e2ee2ef56d069e41a71070ddaacc7e5075f0067f1632ee12b735110060d81a702b012cb9d642a0402ec2eb13b078c12341e6f068f037330b97218041a75069b41c336a721f841d78001e2e078b01c622e92ea67b29000ba643041e6c064fc1d7e73a642a041cefa7b642a04a068ac19ad201a370f8069cdcc5c9c1d607ec07bcc02a5c8c129bf81aa45720bba8b641a06a2d90e81071d43b2a0601075c02bc1a7383b642a041d7d072f5fa5bf5c8df98a941bb606fd03c41d312a7001e2307894b80b847079901937075d9c8419a700b7643041a307e5067f8196e0ea92180402e190c1068881826060a9c948ce5ed90a81a8b642a05bd15a00130078a4aecae84a81c31076b41e3a06ce4192b075d01aed0f60a054192d15ef819a1064c41a2b7e2075c1c89f801d7a6fb0a50609dbdd2941bad4a60eb985807ae7f52c100feba404012c070b43c81a7b0855a66fe06a841a27004944ac48c4a44885bc1bb0079dcacc506eb01e75078d41b34064981d6f06ba01c2c0f107b40192806ed81a7a381d75075c470ba6a9634069981d7d0eda8580555b006ea41ba7061e425a05bc3080048c8e97))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1066a01de777276a06ac9506132f2f4ca9ed6b04187756372306aec19b721ac4dcd7f0193d062841c672ba4f60768018f106cacb901aa3003077e40081dff01afccb45f4cb868468c1ca406306e981ba2742fc19a40778ddb8832b1e706e8002d900c12ef0709c1e65062e5ba5c998a1d95fe002a5cc8106089da1d841872076e41db7077ac1c606fe00a8736046c81832075ebfad90241062e1dadaddcebfb2d02417a287eb65a04aec1a7a76f7612af06fe93fc2f42f8017c3266b8327701b7b065f41dbc767067b4207ae81adcfc1b655b3068fc1a3d06c064138060b09f01db406acc18730667712e907489d88017b3263251726c1b7e541b7a61fc419b4519069d01b724c1aa85b2063076cdff20ee5ca81520143060b01de0a5b643a052d01cb962b069f8032332217806ddd5065e41db873b642a05d8c8005d81e6d3211756b206dd4026190c10086422041d6c06cf41a2f0a96428041b6e06dd8d075b56a01930070c81c30069e9eb1fa82e1d0a01063f7b67d52c12be5b706ac01aa83a8005c0be9ab01e70073d81b3906dbc1971070cc6062bd5cc1a2f14183b00fed6504af03773069b1dc8eb1d89da8eab2e3996c100bdcbe1ccc196e2e9064a0e942c41aa47b17627b0068f8057757606a8c18b10b07f50649c02f66a70a72bb060d81c34576ec9fd6b041aa1182b81a67064940 0x137501f07ae8dacf36c079981b3006bb81af2061bc1a32067881abc0788418717ac081b20141d2717c5365b8078ac187301e36a36b381eb9741ea31c3f81c3f067941b2f061b81aed067841e207ab17d1af068c41abb061c01af906aa41d3e072ce8ee4868117d0ca3108056ac03673686f96992c1b2c06a981e6207a8040fb070f32a750ac100a9212041dbd062981968071e81db532b066f01dfb7a606db01dfd3270c4075b5fe8717f06af005c1eb3601eb1072f4d90d95bd96201b2906606aa41a2b061a01ab5061a81af35b8066ec1dfa7a5078fc1b6b077f018a5326ca9d63b0402a5cc01075a81ae507b07d0a8069b4329c8601073f41caa076e616990e81281e20324061a01c735ad076c05c4c984f6eb594a8117906ad80081f6b006cd044cf5bbcf33e07db01bb606ec81b41a26066d01df377e2c1e76078e01b7c06b80187e079b81bb006b9019a4320fed610907b29902414402a50c01cad643a041d61075b41dbba3b642a041d2cbad642a059fae9f586c1076b90c8029c8401068f81aa4069917c4182257c1326b806890d8c1df5060f54e990a815a107588f896801a610068cccccd071a96e506ea019aa077a5dd1706eb1cb5db1dc01df3060ec2067881981e019ca95dd41aa211bd17bc01a83323336e41a218417f1a606eac1ba772c76f077c8183a009642205ad9ab01c2c) (cond (Nat.blt j 35) 0x107d9400632230710602221fd481f73067f81e6706f8097e6201f31066c81b74073881dfd06ec04d86771074dc186d06c9019fc33b079bc18b37a814032a1d016e50618bf594ca4132a00fd965041c7f071f4a065ccd89df401fe73b07d1f94d7e94068a01972071f801fe06c0c19ad072f41df806eac32a58e01772137078f5eedff41afe00e98e9c19fd7e7078f0069b06960e99cdc7d41e4e947edca92b41b30282a5d4a01061c01b6f7ba7b5db9753905d90c941af4072e1ff41e657eb077cddf83a1ef41ba6369071d90a418ea6e277638cedaf03074b5eec1b6a074067e96d81e39db973290401f73a11f5075077c41ba406cdb6ea152414a500ca87005abc19f6067d01b661212abc8eb65a07b2bf66c16b0011060487c8df0f0701ec06c9c1868141ba506d9c02e5d141db97529041e3406bac1c7b07bd1ef03aa5d60106eb1f843c9ecc1e39071b9ed819620f811db59c81d3506cb8070e37972a1ed06c1e82c1f3106bbdda46a41efafed9649041c78068d0406cb19c018365e8caeb98a041837064fe61750ac1071a801e928dd47a81a1d946941ef606fcc19e5078b81ba707cb41ba506ceca801c7500d964305e941eb4074bc1ebe767078cc3b5fc03067d01c68061e32a7b52c13f86f96fb00195d6a58a811760ba753805be1288fd459c1c340041be7680031bd72a0021e2 (cond (Nat.blt j 36) 0x1181eba00607a9c0182b88dc01c2ec1b680070710060a83f5060c80142a0fd418eb0040b706cc800cfcc3d80081f60063d400e47c8f49982d01bb3067d5dc41d256bc079801bf30c1ce51682832594a0106d980748ec38898982640a20a10e07a023f0b20600a46470609dab4e06f841b3f06df419f30748c1e3e06ec5dbdae8ea41828060d8de08b08b88bc1b77064cc32a0c6014660ca921804ec9d92a7594a81a97d65b041eaa06d8458c25d486016b17fc008f5de9723e3c2b08f130bc511681f880c1bbb06ce45ec7c41e7e1e2067b41cfd078e01beb06eadda41c8183e06cfc2072f4599e894998cdd95ff1da8edc577107aa0584023c588d08f4e482ec2ad3402a87a87b42b041bb906cdc5e47bc1e7c1e007cbc19eb073ec1e3606fa41ba97676b2074063ac4f91b019312b20ca731805d9dfe48aa1729ce813b3085310805db14dd90681008d9dcc2d42941ac2632641bb60639c1b32008d5dc8f0b4202901cd22342c9236076067941cf5078c01be306e8dd841a81f646b94e56b10ca8718052e01a2e068d01aa26f207a841b367ba16106ae1be2a16d0ac10c8521805bc41802066981cb21f84b76e7008b08c9ebf23ae56813731f6072b800c1f7c00322f06fb00141cb3005079c40141cff004074d40108a9cbc0101a240041800c19dcd80081f7600ec08941fa50096420041c69 0x10020c3d01ba70031819c01172a4271003089f81900116061d001097bd3f100434b060f400cf27f0618c00c1e78003073f000c1d3900328192a00225ed8fa000920f734e06c065a03d0eb58d81aaa00226f6ee0030700f57a2004201adba00149d41ba00042746bd0040b306f1760053fd2721310060b1060d00))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c7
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,true)]]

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
  (cond (Nat.blt j 18) (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013300db96504013100db96304012f00db96104012d00cb96504012b00cb96304012900cb96104012700ba9670401c036e194100500db861040440366184100f0ff00b986104014036dd84100d00d97610402c3e402e5d841001c40321d8c1001bc02a1d941001b402a1d8c1001ac1a00261d941001a41980261d8c1002ac02a61581002a402a615010029c02a6148101e0098757040700261d54101a00987530400e100b96530400a000a765004007e00876500400bb00b96470400b900b96450400b700b964304007600765460400740076544040072007654204006d00a9832040100261cd4100000007c10098733040000000f04021d8d410019801d94d810019001d94c8101a00d64320406003590c0101600b64320405002990c8101200a64300404002590c8100e00964300403002190c8100a00864300402001d90c8100600764300401001950cc100000037c100654310401002a609010000000fc100a9822040000002f0401d94881001a80350c8c1001a001d0c8c1001980150c8c10150064311040740250854101e008321304070020c844101a00732130406001cc8441016006321304050018c8441012005321304040014c844100e40010c85410000002bc100b96030402c010c81410090043203040000009f04010840c100000033c10032107040000007f0400001bc1 0x43b729601009e83b6e9601004983f2e9601004903b2e9601009d03b6e5601004bc3b721601009c03b6e1601003f032ea1601007f43aa61601007ec32a61601003d832e9d601009983b6d9601009903b6e9201009883b6e5201003b83f2e8e01008f83b6e4e01008f03b6e0e01003a032ea0e01007a43aa60e010039032e9ce010038832e94e010078c2a614e01008c03b6d0e01002f032e90e01006f42a610e01006d83b590e01006d032d90e01006c83a990e01006c032990e01006b832590e01006b02a590e01006a832190e01006a02a190e010069831d90e010069029d90e01006a81d950e01007d03b6e4a01007c83b6e0a01001f832ea0a01005fc3aa60a01005f432a60a01001e032e9ca01007a03b6d4a01005dc2a614a01005e01d950a01001c032e8ca01005c42a60ca01005c81d94ca01001a832e88601005ac2a608601005b01d94c2010059c2a604201001c403fb7101006c803fb6d01006c003b6e981006b803b6e90101a00ecba4040600372e801006a003b6e50101400cba960401a400edb8604040032ea18100e00cba8404030032ea081004b403aa6101004ac032a6101004a4032a60010049c02ea600100000017c100cba720400bb00e98730400b900d98750400b700c98750400b500b98750400b300b98710400b100a9871040000004f0403b719010058803b6d901) (cond (Nat.blt j 3) 0x403a6b9532190403a497532190403a2b6532190403a03a2fe4321904037e3a0fd4321904037c37eed4321904037a37cdc4321904037837afb43219040376378db43219040374376cb43219040372374da43219040370372ba4321904036e370d94321904036c36eb94321904036a36cd84321904036836ad7432190403663689743219040364366f543219040362364d543219040360362b54321904033e3606543219040332075dcb96090400acdba9609040260db976090402a6ba8760904006ddcb6409040328db9640904027db987309040324db96309040279b98720904032cdb4320904032acb43209040328d543209040076dba91090406f72d8424100bdb6e584241001c2ea584241015dcb410904006cba941090402eeb9641090402f62f8f4321090402f42f6e4321090402f22f4d4321090402f02f2b4321090402ee2f054321090402ef0fedba804017b0fecba80401791a80edcba80402e90fedb980402e70fedb880401a20edca880402e30edba8804016f0fcba8804016d0ecba8804017a0edc9880402bb0edb98804026a0fea9880402680eda9880402660eca9880400868002631600cba9880402b00fedb7804016b0edca780402ac0edba780401380ecba780402a80edb9780401630edc8780401320cba8780402a20fedb6804013d0edca6804027e0fedb58040139 0x1010a909f661d9241010a1096e61d9241008a36ea552410089aea5d524100fff661d524100ff6e61d52410079f72d952410128b6e595241007f2ea59524100ebae619524100fdaea1d8e41007daea5d4e41006ef72d94e41011db6e594e41011d06df72e58a4100fb32a1d8a4100faaea1d8a4100f96e61d4a41011b06bf72e586410079b6ea5864100deb6e5d864100de078aea5d864100efb2a1d864100ef2ea1d864100ee8edee61d86410068772d94641010f36e594641006daea594641006d36ea50641006caea5d064100eaee61d0641005d772d90641006af6e990641010bb6e590641006a2ea59064100ceae619064100e88dfe61d906410109ae5950641006836ea4c641005faea5cc6410058f72d8c64100ffb6e58c64100dd8dce61d8c64100fdc4f772d0c641004ef72d8864100fdb6e58864100bdb6e18864100c8ae618864100fc2e594864100fd7fb50864100fcc4bf72d0864100fc76e90864100fbf6e50864100fb76dd0864100faff590864100fa7b590864100f9f6d90864100f976d50864100f8f5950864100f93fb4c864100f8b6e4c864100f82ea0c864100efae60c864100ef2e9cc864100eeb65cc864100ee325cc864100edae5cc864100ed2a5cc864100ec8bfe61cc864100ec3b58c864100ebb6d8c864100eb0e8ae58c864100eabf54c864100ea36d4c8641)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x60ca906c1017b0caa50681017a8caa10681017a0ca9d068101798ca99068101790ca95068101788caa4c681014b61d2586c1014ae1ca586c1016e610a586c1016ddd0a586c1016d550a586c1016da0ca586c1016d1cca586c1016c94ca586c1016c16c90ca586c1016ba0ca506c1016b1cca506c1016a8ca594681016a0ca590681016996a10ca186c101690ca1d468101688ca19468101680ca1d0681015f8ca190681015f0ca150681015dd509d86c1015e14c9d86c1015d95e10c9d86c1015d14c9d06c1014a55c8c9d94681015c0c9d90681015b8c9d50681015b14c9906c1015a8c86582c1012d61e58428101598c85d82c101590c85902c101588c85842c101580c85502c1015810c9442c1014cbfb2e5a410118bfb65da4101183f6e5da41010f89bf72e5da41010f372a5da41010e8a936ea5da4101283f6e1da41011f899f72e1da41011f3f2a1da41011ebb2a1da41011e372a1da41011db6ea1da41011d11c7b661da41011c91bfb261da41011c11b77261da41011b91af6e61da41013c88d772e59641009b36ea59641008c772e5d241009a3aea5d241008b7f72d9241013a3fae592410139bf6e592410139089f72e59241008fb6ea5924100fcb6e5d924100fc08eaea5d9241010dbfa1d9241010d3721d9241010cb6e1d9241010c36a1d9241010bb2a1d9241010b2ea1d9241 0x4043dcb9d54b040474ba9d54b040439cb6d54b0406f4b96d54b040435cbd654a040667987cb4b040668876cb4b040666876b94b040466a97b64b04063f987b64b040462a95b64b040460a97b54b040639987b54b04043ca96b54b040635875964b040633879654a0403fdcb9d53b0403fbcb9d43b040432ba9d43b0403f7cb7d43b040629987d43b0403f3cb6d43b0406aeb96d43b0406653efcbd643a040663bad643a040661b9d643a04063fb8d643a04063d98d643a04063b96d643a040639b5d643a04063795d643a0405f3987c43b040633a8c643a0403f4a97b43b0405ed987b43b0403f0a96b43b0403eea95b43b040670965b43b0406273eaa9b643a040625a8b643a04062398b643a040621a7b643a0405ff97b643a0405fd87b643a0405fba5b643a0405f995b643a0405f785b643a0405b6876a43b0405f387a643a0405f185a643a0405ef75a643a0405ab875963b0405ac5a9876943b0405a7875943b0405a5879653a0405e55a3879643a0405e3859643a0405e1759643a04057d879543a04057e876a42b04062e43a542a04057a577876942b040575875942b040573879652a040571879642a04056f879632a04056d879532a040370ba9d41b0405f2b96d41b0405fa632d41b0405f8932b61b0405f6932b41b0405f432b941a0405f232b841a0405f0532a61b0405ee) (cond (Nat.blt j 7) 0x10a87328052dc2a1d0a012e2ba5d43b049c45afb5904241327410a042a0c82010a53208049dcae6eb660e810a8753804de42fcaf7b595064100182bcaedb9a040060a72bb6e281001827caedb7a0400609727b6de81001823a9edb7a04006086a3b6de8101ab6a32e9e8101d9e632e5e8101fbb2e7f9ac101bd32dff5ac101d921ffb5a8101fa32e7b5ac101bbb2dfb5ac101bdb25fb5ac101bd2e5fb5ac101bcaa5fb5ac101ce321fb5ac101cdae1fb5ac101cd2a1fb5ac101baaa5fadac101a81cc21fb71a8101f86a7b6da8101eff23b6da8101ef6a3b6da8101eef1fb6da8101ee69fb6da8101eddaf25fb6da8101ed5c8a1fb6da8101c821fb2da8101bfa1fb25a8101e893972e76dac101acb25f6dac101ac2a5f6dac101bdaa1f6dac101bd1bc661f6dac101de12ef2e769ac101aa2a5f2dac101bbaa1f2dac101bb1ba661f2dac101baaa1f25ac101ba2a1f1dac101b9a1f2a5a8101daae5bb56c1012af2e7596c10138aea7596c10129f2e3596c101ae661f596c10128f2f661681012872f65d681017de1f2e968101ac661ed96c101ce2e5bf52c101cdae5bb52c101d872bb6d28101cff27b6d28101cf6a7b6d28101cee9bb6d28101ce5d7b6d28101a8661f6d2c101ca2e5b6d2c101c9ae5b652c10119f2e7592c1011faea7592c10118f2e3592c1011872df592c1019ce61f592c1 (cond (Nat.blt j 8) 0x47a986e5061901b8ed9798e81969b1832e0860106311afbb59502410a7370075410805e0a07c05e037074a2c078b07e25b36f0a46ba01ecc1cc2d1bed7882e97a0199cbd0d99d5fccbd81847f0f414b1380ef89d926bf060f9780de819ccd8c0683b02c21d50a01087543804019508c100e5433056e803595101d97e54b05570bc8d368ed6510905ca594681829651a0555807a971c950b19adfa4bb175b637074cb02a5d0e01068756f432ed557ed974190400660a76ee5b50ad5bb65c890a59a1f98ba541ef00ed6430403f991414fd3af6327aa2690cb853804998021cc9816ae060b5753f5af3690873208042a5cca01d97e43b06e365d681265754961b05d52582c1087532804cd0c950428108721080418dca590681829641a06e365ca810b821080407745a91dbc0fdd8d9ed0adc32e0ca011bc37e6217792385874c86bb5a207a5a033a2b82fcb8d973a05ced9754905c0a9753804214c82012f001db8fc4025d84c12f0372ffb668136137722f3dad15ec1ccda5cb95e57a8cfc02a1cc814520a87438058c0bcca8c5f509c70087541045eaa16d92c15cba42a14ca0122c0f60cb532806d7660e811b42a83d14007e80a7543804bbae9f596c148076157433c6a957056e5fd5e557c0fcb98804694cccf8ceecdaccf419d1b4025d88c100976430488403b5914100764200402a1cd01 0x51ee1ea58e815032e1d6012ed6a45753e12eb2fd3b900d6535041d484201075320806ea3596c1326410a043876e504241b85d43b0614a506c10cb85280406ddb18d4ff43fae620162e0a1063cc346e4201a67396fded54209047ec006263262c3e6602818d0fe9b502b49a038d5f153d007f081c9c941ac006163162b3e55c1fd8ccfe5a4c2b099c3895ed4308fc394fc5ab01910d59a922d7950ae16a58e8187a965a042a594e010a96328040214c9813a63ae07f085210806dd750ec1527641a0432dd4a010083576276213bb0756293ef4090a223d0b857128032e5d010cb73280490cb972804021cc901598f0adc1e41e03b7d653a05637c075017cd661cb0e9c06226203e840918021cc88107a2354f9757e4ecc1b42c15a6e5f50ec10cb9758041a904ab0b46e646f0995510ba00ac07e81b41bc1c005fb3e32c32e616010cb983804032e61015f23ac5fa52c36c060b0b4780619cff1e36e4a66e12aa46a32832a07300a9732043ea5ce010cb9738048adaa2a7fb5a81db97419042a840ab1f307207d365db97549041c007be07e5eb3a57265ed5f34613e93bb0e50730720a12a13615c1c5ce9a8047fe32106c227307bc50cc8cd9cda41b42a02b981f108741080407245eb0e307c0bd5f106f73843f67e7fc2ff06a2256195353e727f0cb8738049b87d65b0759790ec16f7)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x5487cb65a041c006fc6fd07c5fa376063a5980dc001d8c9810762108056a89a12f12b0b063a72dbb52c17280ea06088036ea4c100dca970529d2ec2a594a012096305b456e00dba65076ea14e41341909103fb262013725bb52c101bc5bc8dac8fd2cc1c528c3b2e6201062fc02e991c100dba45058a067e1f2d0e814c0362374601eb6d94864161676172d0e81ecbfd4b04058d07c37007600f6697258a81dca7649069f2596813829d4c2010a53391c033c660532640b0528d1cc2c82d018ae57f539625062e81fd78c1c802d94d4187cb63a041c4f85207a85cb63a0490a875280432a1d6010680ec875804b4a93323ad8e810feca58041ee9720ca810a5210804032c33e0a753280418e9f2d96810680ca8528043b214a01caeb98a07b3ee62810feca780400ff0c8532806a32d9681c8eb65a043b2a1e010fec87807b2bf66c101aa083214691d0e41e01e818745654ff62546b062809fee5750ec1ba8d43b04f06344fc5632d5d33a7643aa0ca0166a3ae5681583d006a31cbf1190036ea5414330744f9465061b8187a43f1f15b527931f6b048036ea1414bfb50424124e84cd43fae1e010e3b8ed63a04077d6ad6667f342e4c1b0500ed965044dc3fb662010f87328049b4bcd6b47a4066242a07206906b7793d8f1990e2f2061957d93c08a90f07a16f14d97996b1cd49c2e1f50ec1 0x4fc1bd82e0390196752a12f07553a1f0cb6fd4b04bd5ac42a18d57bc18ea67500753260449019372e40098653042a6a5b2d2c107f0aa0e10e70e97790e60a90e51260ec8658044902190420186cb43a0772a192410a86328040064bd9b019b824fa1d98df95bae61486416f56f31e232328ba5d8c19c4a4c1f587c965a042a438dde42faa3259681ecfd98a042a150e010b8c85db4b0403e1064d1aad99419b1008743404193530b73e53e3766e606085bb9bb0bf0036d9141a96db4b05ce88f83aa596017725b6d2c10ea730804adc7a43b25960175a943a043b29d6012b2a7c943a0400e1008753404ed59b4aa419e258aad8e4192867f3af0616f90624fd00dcb90053b0ae16c97a93a99d2a1ed0ec1a75b43b041f01f43aa1d6010a7eafb98a043fa9d60114607f0f74fba76ed4b0448829d8ca01752941b0438c39003ab2af66b4f34e306227f0690a206507701e0787c1ac07300b4066d8e9cea418fc673060e02bd3cd4a5ab4906f0a95328042b46dca8739042e21ea50e810e83241d8fb2a7b52c16c3fb2a20101ca5ca82b82a52ec380e84e8da9c1a53ada4ed502a5942010ca965804a9d3066b989418f466b37b3418f67360a80a16e5fed4309058e0d3803f65141273eb6fd4b056d818da998a16b029d8c2010065301040218c801076310804010c40410b110021d4d810bd0be) (cond (Nat.blt j 12) 0x1009652205485902c1305ee14e506c117c00a8522044d41844e69f2e56810a7531804029d49814360a72108045127009752006a32e5e81db972190400ae1a11ad5a50058defc036ea441064c88b90e7fb65924100eda95043b6a160163257c0764108054990428157e5a80a85208046961658ca8116716523a4280a87508043e9d64c828139a883f2972e4e81004a50b18a8d91c80186f5b642a4f606496d9750ec15735630e21a21a43a9065f99bdcbd5c5bd419a01c49888864274390b50fd7be0fec85d43b043b29ca0100a8722050f13e84f0213f162160005883f0580501098197b56e53e0bdfecb6490419a617817917e3a356b063f84dc3bc4d5d658ca81ecfdb8a05aac3bc3ac012d3266e256a53a179063f44b8e801975666620726568778232bb6628124a0ec0ff43143743542f1224f31381351390e0303ef23b59681c8eb95a0594b506c12f4126001938128062a1dfddcdea81a2a3fb3cff419706e7565065c9a8403650c8176007d6b42f207e7019633f8344c15063d41a54d1588c81c817e99814c84e5af03881fc1a8aecfdbaa043c42bc32a1960100ca8720432a1ca010ada86b43b043d509c2cc3cc3c6a16d0ec10b50ea12e528631a044b188c3258ca0100fcc19666bd3ef3f16f70b90e553b52b0aa0605292e9082c429c3ac2a02d80064b43bddd8fc819656bc3ee 0x14ef029b595281341a74063b80067f41aea1ed0600689d3909f41bd5c81a803fb594153d4e1148d89b8021d510106a856e09850749651a055c4524183547f0a83108047841ab82f62c01e85630b93208049e55a3fb5946411818b800b9830054e8b8ea2e50e81060bd0eee97592c1bad654a04192e5292b12780019f1063566790f2e17592c110a815bc1a76276262008a49841a755acb7d654a06e3595281751960b07f99442410cb74280418f682b751a072df996c10019e9060cc6dd6b0666c27d066ada98727a061f55a802ea1c415b309694bbc46c1a360018240ecb8580494772a0001ab0060b8182f067946cd9a09e56a002ea5cc127556500a9752041877069e819a56b200ba633041a38062c19fc02e990c1004310305a8528c21cc420106a81fb882e6476a8b975a0512707f7dba72190508818f700a732004ca904281327610a06e93586c14c0066e019b61a63f90098633041a350cb843805f94025d8cc1068dd6c019b70618c3c45e51066fc02e61401063a87b86a4021d4881060fddc18d95d8ae801d484c15e90098613042e5d0e01db87219046ebfb5906413f7b87d64b048ec991498021cc80157f741960b053c0182da5b973a049dcca184281328410a07fb584241b84d61b0401730669c3845a48fcf9818e30096535041962469985d43b0419b95ae76a6644432e54a01)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x4fa0036d90c16fd32e5fd63d0b72f36a5060dc19a4064e8192682b641a0428d4a96f0a8432a0ca0123e2a1373b75d64b042468343b42bcabc0a8cb75a0432dd4e0132e5f50018a4062f41a73069c498418e3063d4192b6f60e35e60658d6c0c9d7d98d82c0bb17067a5867e065bd95bc670060c01a3506bdc01d50c41061f418650609d294c8d1ad19d03290b87438041ae34f400b9434058edb0bb1ea35952815d1b02843aa10a0100a8424043b2d0e01065d8d9cd06e07d0e282b741a040069a018b423862d0a766713f67552dfed6509041cbfb594a41fed653907fb595241ed6fd5b057b16f14e019a3065aded0b98b94bcc18707fa2b147a739651a07b5bd52c13c2952b02a0c6594281065b0197c82b931a052982a084201061e6a2e5ca8100186f062a08b19a51bc0372e541066cc0372a441064e3fb6a5a415fe0784fe3a83b26be00db65304f86a1f596c1a87b65b0402ea54c10eda83804186f069d8bd55e41968063f0ad402a5c88127257a2b50c8732804f9d406ae02a550e01574445dba541905e27d0a518bd8aec7f4ae94b418355e7219640a0472002a48401065c001fd63a00a6541046065a11cc287fb5902412b62b5060c178886990281ed6f43b06eb58ca81065a801f772e00a95410402a509816aa7e400a9320054ecca584281541960b041f81a81b0000ba5450418f0 0x41aaf0665b253c1ccb85e0e98ed99d98d001d4c8817a10639d4854c9842c1542610b0402594c01739542a0503c02b75304c19bb06a8c1aa906006d84806ad418c1b65066e41abb06406da41c019bd56e5f592c1540261d04166e37e7780f00b0b9d654a04cd818a100acc19b7069fc1b01a2156a064994b01aa57019e196a832a041b4ec169c1b3c4f54832e60a012fd0cb943804c5a7009632004a0632418a276834e128062e84eee53586c1329410a05505d82c1829541a06e57592c10cb953806a32e568162137400bc0589680ea000cb9328059b818b008bd85817f0df80061dc02e5cd41668009732204006acc18fd066941a6d6819ef538063d13e8dfc1975069cca576061c19d8025d80c10ef21985994de42e1cca01499f15064f616e4ca81142a5d4a010f2521760b042a148601012f55cccc4cc9994006aadcb8cfc1868065f41a65069ac036590c14bb00a83220500678d3b8192b53600a53260419e44f3374069d0036190c106c8c197756a069e4035d90c106c988e4533d36d00a875404dd16f9898dc0cfe106582c1569535433064c0cfd3b53cccc819b847352b841a040101964065d01a3c2402ea1cc1a87b64b04566b10006ce818002a0c9010018e7069f41a7b26b7200ed5f00e83316206600ba2f6060e9398cad7d83d43cc3dc3d83e00063981a7c062b40372e4c14e2) (cond (Nat.blt j 16) 0x41bb1420060d01999c03b29ce0136b07406495ce50828153c0603e90621af07000197306ca8be019fc06b901aea0a15ed60cfc1be93019f034e06df819f806bd82901ba6067e81afc0a506ea81b780639deb53d55841e4ef999d9b5995af44d019ea454ecb3e13f94fd66317e5f16ab0ed98380556e84f84ba00ba84104f8d5dc1a3c0cfcc2958dc2981a622bb56da5b842a0419a900bd019f806b801af20a006e8819f65690cb320804fc98a98b296e10e81fed94190428019a5ba7d94b0429d04201001969064c41b20067c81aba06b801dc753106db94dce7a366312a5e3335062f41bdacc1af207b06e81b8c5c53ac29819fc6a77b506bb01e99ec02a1cc010679419e100dba6104036990c106dc419eb0a46f007d07e07c065fdba19d81bf45aa0ecb838045c8294c42016b80fd06f904dc02e806da14c4877d63d124066e819ec06ad01aba0715bd32f06ee58d5af5a8448c28419ee7ab066f01aec07506de8c6a50b9754804021d4c0106c82152586c108eb829c381b88dd449402e4067a03fc1ab006ad81b419f27ab52916a06de832e1ca010b85438051fc02e1066d419e506ab41ab306a5b606b941b81b7307a068bcefc36a0ca0107b06a577068b01933537383062bddd428019f83620ad0ba4793a93b90b95438058a99f03b8ef00067881aaa06b881ac1b700075436041be1 (cond (Nat.blt j 17) 0x10699c19a47f06ae373064a94e01bbf068e418701655b006a94599be8dd19f97c019ac06cf43981beb7323e40a462e4316326243a2067fc68ee9f592c11e067b001a3b06c8c1b3b0e406fa43c01a2b07706069081fd886ac3a4764067c57e046ea2a50085322041b6c0098533040741a3806c801b260bd62907437b15aace943b41a28068e9bb5fdc1b380e106f9973fd12f06cc83801be2068d9aa4e84906fa8eda5d6d92c17f26e47600688c1a29064a17981b8fd81a2f43e1c3bdb88a0f20a85360c193c984b61b059946f44006a890ca001a3406bf03a41a2406cd02f41be24cfe5cd419e45ef7ef068d81b220b96250703776e97f312b641b2e0bc06ef81a32068f978c193d1a90a93208050b9b881a81a2b241a2537cfea961905cee616d92c198b654a043faa0e01067ec1be14383ad0e76bc0ea0854208054b509d8428193b742a040327067ec1a2b06bcc1b2b0b406ee4a3f07e60e072c066ed7981af90b05fc06736e068d419341a04266ba6c1aa70eda738041a2c6bf7e912106ec0f0771615bd065e41cc1bbc3a8a75d64b05ad8329d4e01839542a041e81ec025d4c01061e4187700ca974046f372a586410dca838040068881aea06bc029d7cc1afc0aa06eb01a2006ea0706f00b9841053f8dd41a2b74d91ad9f911067c42d81a54d82c158868c197036a0ca8738042a1cc201 0x1067d4be819f7fd65419076d950641ecbfd6b04bbc0067ac71419f506cfc036591c1064ac19f04832a4ca01060d83840067a002ea5dc1067c419ed0964108048b5ea41bb83a17e90019e4369069b41b3506cc81b6d06cec1f8488c0f60f207f06fb41bfb06fcc1a7763e06fbc1a67069a5306eed7c17f988019b2066d019bc76206081de978018a05683f406ad45d4d0b41766a86ea1a4385ec1bff1690e04450ba3ba0e100db94105afdb857ac1e03a1cca013ff87ed95a040067801a6906cc41b370ee069cc3f8f5fa066c1ff01e81ec1a2562e06eddae8dfc193656406fac1a65061f05c56f01ab11727263a073e350a1d4a586c106da03c41bf63ef5fb066dd6f5dd419b306cb475eb06bc18e50f15846142e9d4a0100a875304029d4c81175068ec0360066ec2069901b2c0f9297d419ab7392108c1d41b320e9069b9dc54fc1d81be606980187716c5b706ab05b5b845ec5c81bf67f76354381354313e2068e0ea8ebcfc9adc0066e8cfc70698c1b2800dc6430485e50669c1b2a06cc039c1be80f75f3066a54f432a50e01069addb81c81cc1be3068f418741695b406aa45a9af85e32a7596c116e06fc84f1a841b600e906fb9cd4f9c192d63143406998790019040c116a67edca610905a843178068801a3412f6753f20019b4068f41b2506e06f0f20d7b819f962206eac1b2b0e2))))) (cond (Nat.blt j 27) (cond (Nat.blt j 22) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x136f2e1001ce2069841a6007d3e5648e01bf306da4f80db1ef9fab6e9d9241ba7d96b04036e9d414b341f95fbc1a31071d0a941d50fd0bd1b499c18b3062d4197f4fdba7ed6b05aa01aef1320cb7438043faea201233061d9fc018fadba731905ccca1b6e5cc6414300ca9738051bd0c92e4199884320c820132d06b06a00c873404ce41ac0068d41a34072d88b08b41cac3603b43fb42a7300a73208046dc329cca01ca7ed6b04ca1a066065335067001a31068c36e9d4641dba754905290ce8eb87a50d421d44201428065e76e9d06414241e8eb9f54b04329d0a0169bcaeb97a04dd8c81f001caa068a41a280653ad22000ba975041881aa4068b92ec7f081c1a323fd00dba6304036991c10658d9bcc981ca1062b418b540c4622eb08443c22f46326d1c1bf601cea58a816ff060fc0072901a2374fa41a2d0cb97480432e5c6010689c1a291f81f9437071e0d06289743e081bf1427268070ec1878241ab32f73c0009754105d52a46c1db95419043e419a8532910b04067875a963a05ef40067e0c901beb06ad43b59520123f769061bc1aaa7ad4241c8349001c78067dc19f64cdec19fd322441a21067fc1b351ee40880186c061b998a1d6992c106aa07b8fdc18317ab169009731105bc0187642b1784e1fb596812b2a7b5ac1364141aaf764fd65109076d9442411832d952010019ee 0x402a1d5c1071b01c22062064dc19273c183f07381ca5cac19e91a5085310804ddc1d2eba752190570c87528053a55d13069e90065c81920fdb64190484a6008754604996ea150241ba854190490054100053941ed2f8197b06213347d327db9751904ed0325d4e01567001a6c0e106fdc4066f8db5385bf97060d030b63f1072fd2aee9d506414e14ba065dde12f47932347b3b1062565001a6a0bf069c01bf500db6470419bb36a4be6fb5018310c1cbc0b64a84bfdca7549052dc19746c4b11d8c811e0eb9f562001a67069b52060bc1c7406cf102740c9754805fe95801a7c3ac2fe001c6606ca29d6d92c16b64a33f9072ddeaaa2d952810638c03ff0b7062901cb3061b8b88a90182c3ab53a06046c5665ac2ba063b8036e5d416b31b1064e4fd91d20e5d0a8147000ff02d01cf926f0699c18a1378063fc1ca816d060a4ea0186b2bf063bc1bea2a1563072c01c3aba87549047d91e0036d95410aa06d901b32064f6a1ed52c10c87438051b94ec45a57f70639ffb2d964100feca605aac3b00068e019bcdb9f54b0419bd6e906c880372e5c17fe06f841a3e068f0cb97d54b04025d04c1462b94d51b0432eb069a43c772a596417662264a107b7bc00fb9b8c1afa3770fec83804032a0c816a1064b5ce590a8147d7b8077fed51090488725bb56c1011cc325d0e01dca97590548c1a3f) (cond (Nat.blt j 21) 0x1ea9fd6b07abf6e681066d0187283b642a041b68001d7212d4752e8072843a4b802c41ae0063e818e43f13380602fa074956f0185f081b7b73272a07446d2704bc064e0182e001b60068cc1afa06afc1ca00638ccdeea19064106e8c18f80749c1bf306ba8196262006af124f00d7d97b13141ec1a3e06eac196e4aa065a1781da03aa5ce0112c0679c04711294ee06af018e0334065817f81aba62006b881ae42f6063d81d25b64d51b041843072b89ac2a41dc4801bba06ea019b36af6ad0790e87438053956c97a8657236a6240b46b00a2017f41abf06ae4321d52010e8754804a893b96bd79d3881d24068dc32d94e01095b8d99880fd1ab16a0294193607e0b0004881a3306af419419ff6f506acc1af006b8cef01861ecfdb9a053d179b725d0641974b51b0725b552c10ec973807fb2d464106dc819b9a96cb5b053d49e818300ef003e81aab06cb81a2106ad41be206ae418bd6de1c2753067dccf5bb4e985a53e819b14fb4f4017916e96c0ac43a1d42010e8753805081d650428173737b064cf72a506415f2010f03d01aaf062dc192b5eb2e13e53ae57953f116d56ac3fa1d60100fec840400f14818b450197a067b9b90df4321d4e014f03d7b53c418af064b53a81f41b80437074d01a7a0ef07306a881c632aa062f0eceea18c6410739818a52f92bb57d0ea8438041ce90a9 0x41b36066e01d71066b81a200b066c06ca0343116912a1bc537642a05edc18818c18b7001dba073bc5d4cc018ea5297b40ab076e1ec8cc41db0073fc1beb281be91d9a06f895685a3ec9fd6b07fb25d2412803f591410699c34fc5235625245aa075c818a70ed653804590052052b796d4006cc05ec488ec819a00ca75280418af4206c006be01db20739cca1ea8ca41cf706f8c02a594c10e2072898fc6d54fd5e8329690029d5101075ac18a01e50692ea13f0018bf4fe7a97a75645760e80619548d5d43854981a7b5a2001dae4b116906cb4cd97e019aa0758c1b772fc170073ccc901cbf4ac06cdc1b24065c98066819818f81b2206be8e06ca8fbc3b2a16014220eca658058eb29f6dac1dca6419054e01f9d06ed5dd1dd8194c84606eec6b8353f571068881860069570dc975490404f50ec97580418f725cc6415a653c0372590641065f29fb25a8100ea96404fb0f012904f01b2006bdc197b06ed0196547f06da8ca43901c2206bec1d6d066a4197d5a70ef1a10ca75480401d94c01060d401d950011419760ca9638058d4fd419ff46107381cc41d8c82015eeb65db4b041a7f001d7a47d13506d84196c62c065d81d2f3222f07727747762f15610ca9758057fc197b06d3774255b90b60c97328041966578001af613247506b941aed06d9802e5904172e73006e9d1c45bc1b6f)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x14ea06ce886190281063accb15fee358ca81006e948819e1062d41cf00fd06add1941927065c41cf2180214c9014217f8064f819f4064f0f8418bc5b432056956a3bc381c8032a1481c8ed97a04fe83fb21601006d53f419bc062c01ced0748c035d91c106afd69c1cea00853200443a0067b9989fd13cc3aa14a017af36fdb6410904192c480066dc18ab0659c18b35ab5600819357ef7f15e436d006bd3ddda81ce50f206ab002ea1d4143a063ec1c760eda75804196407394ec14d54f81b3e7ee975d43b0403729dc106bb0192e3b3c75d43b04252f3e452d062e4052f703b1d4a0152ccaed97a07b3f6de814600018a85a027153552a06c994a0006ca41ab55a60fb5a752e009c94fd6954b569806f706acc1c22065a41967522677dca9649041b32001cf607406eb823ab064dc4941b330139c5fc1cc1bad074a41cf506780db01d7962e5c18f4066e94d11cc1bf5622504a0906fb47572141c7706ccb6e9d8641065f43438177341a23069cd5096a54c16d94075f818b31f838bf45c4006ca01de25703387ba3390f32297be6d4b8b38006fc85b84bc1a4785ef404e317b141bd3063c14bc19b67ba36862a073c419a20e57784bb0eca838046b44b418751bf0002ea5c41062e5bdc38c1b2b067eddd43912e004bf17706b3c19b206fb41da8067881d6b072b41ba5073b4d903fc1c3d 0x14b4001baa061801daf06c981838252b149c1d63074d40372d8c16b766b06fb01bb96f5071e12925d6d0ec1066e01b6006ed81ba006be81af8071ed4a939dae82e01a744a04ac06fdd29297218a81dc9fb4b0721b6d2c1eafdc8a040066cc1c766b51529402a1d4816b04a6071c7abf66281068d7f6504241420001da406bec19790754ac06db4006ed81da306be81da54e807406db81d69073cc1ceb070bc1bfb06ea81ba606eb93a41a72065eb6e90424106ccd59c1aef060dc18771968d5e827ad1bd570573070815d019211795755764a4578007c41db7067912b8182a06dc81ae806b992ed8bc1a64215d128c4a41d63092ac6912a82911d801f007fec7fd6b053a81a1d72d0e81001bb1064b87ac1976db97539041a018ef85a732a0616a58a81ba7d43b041a3c06da92cc01e8075881bac064f41dc557d0748078c1aed2a153d062b54a01d36541af362366517157c4bc073f84ac1ae5625060a4182757956a1e666f56b474562081c360707e51e106d0738128801e7076073f574a756c0636780ea7528041ba3ea7fd6b04006ea01969064859941c3a06094dec1b7b0ea975804e802d03faa1601001d391e1529067a018bc073dc4901abe511b402a5d5814762ba06494192d06ef019354fe1c02a614013a657306f94dd01964770660063d8026190c13ab32c3a1062a696e4ca81) (cond (Nat.blt j 25) 0x10689019f806ad81e7347100fec8507fb2d06415727e40018a9077e01b6f06284187f067b41b37741dea7de060079c0025d49414052690076322041b210097321041afe06c881b2c075b81d6c070cc906a8019e85ba06bd96d019680e685cb93a0419f533a071a11a819f347f56d00c078a41e6334e06dc04f418a4077cc1b6a061f01c040c1d31070c43b650e01066241b3f011e53d01b36001ea5062841df006d9c1879241b4cd96079a01d6516e00fe984041e25078fc9281b6c139061d819e406cb81de100fec940419af00cb986056b19074bc3b61d60187d943a04206ce1f070a41a765b03f64664ff067d01aa6461001dea077b12e4036e514177806206fd00077f81e38007543404025d514106d8c4c01877077981b3d061bc19bb077a0b063f48e0a4ee064ba8e87b0419ec4e0073ec1cb106cd01b3206cc01bf4a87cb4b052cd2d2a1f6d2c1da9fb4b041be36edca9db4b05cb94e80321d481ecfda8a043fb1d601001bb822d57500975350418f322e078fc1875061b41dbc06ccc18651351370e87528052f41afa00e8754043a14ca01137066b81dab5312c0372d9c116b00dc647041b2406c80b985b43b05fcc1bf45bc06d9d5d403ae1cc100feb840419a553715efd0f10f94bc1e61064cc1a77531759210a052de972e4a81b92d41b05598006e841af706bd54b53a92cc1a73 (cond (Nat.blt j 26) 0x418e1201e34068a41bab101c355ac53c0b2dba8739054b81d6b06e801c62a97db4b041c85bc0062f81a26632076b819e606d881eae4ff00cba800420d4ac1b41aef0179c1d7b062f1ba81db7067d129ca001df8078902a169418bb0688d8bc1e2e06e941b3f07aad3f01e3000976470548c3068e0187006f801cfb06df01b7a7f64fc070d9ceb25f6d2c14ff13b5237b3001da8067801b3c062e01e2b06e8818b2564078e4032e6001070d41ab562a0688c1ed7fc02795e1077ec18ba06da01e29067f81ba0062c9273a076cc6f12841b7607d076901c676f2301ab4386156852a045a06569020178068c1e2806be418e106ee419fd52a079060ce1fb50e814b15bc066996901d41d81dc04b35a9060b5ea41b6d009d4239cd86e01b72062d819fa0a3520009d16f01a41df606d8c18b50789019f906dec18ad35cd46dc1b7107807188706abc9064ec1af5062f5c9c1b81b6d975c43b041a626b43ba077a42851d82cc3981e7e078f41bf406da93fc1b2200ed635054f1bf41ae5114b03fb25e010bc22456312485c962a054897cc026f21cc06c81b6c064077c41b3e062c01dff067d01b76062a01cc1c3d0ecb978041aa90c19356af07c0e14fa068f42b81b6306fbc19bb3b5077811c419f107f4b15695204f4127a7cb43a057c028c007ac41b730628c02e504c15e04260ec47652f572361 0x15b966d52b66b781c65067ddf18062f2e7ed6fd4b041bbb0d9a59ae62dd4a8117866973400b918b10c81c61067cd0d262d8ca812402e262a067946c01c75077808b419fd5255b3c97ed4b05d981bb842f665317640a060a5cc6810ca821806a2dd4a81662660070e819ec42da8b632a04036d8cc1001c7e071f5888ae81e30062472073a085fd5a90689c8fc1c710c19bd4a706bd5cec4fc4ed5d04abf59042412b20749c0071f01c7b2b8620068941ce0078e01c6f078b81811c01ce623d5a75fb3a45599dacc5068f5ce72e7b52c1063d92910941bae63963c739640a043b98e4869cc281070c819e4075bd09509806af4598c1cbc078d1c6651350e2062dc18f3124636130017ecacdb1a000a9754041c632c1cf8078a0f071941ab906aac1a69066b55a040f207af41e7c070cc1ba706d841855f058403f6d14176006c903b99884c98983a8025904c1130066cc4b0fdc39dcec5a43e53cc3ec006998dec5f119c1dad071a01c60078940372e441072c1be44bc18b75681671355344f606d845a58c03f98cc19b16316a9070bc1c2bc97d43b045b003b2e5011ac4e5fdb6409076dbd0ec1066e432d8ca01001c6b141e6907a901e6e07aa01c81e7406e941e3657d52707057e7e5072e1da5d9ddd41c76075c003a1d58106de0aa43a5d0e014b0071941f81b631616a5ce81001dfe301e2a)))) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1063d5ded6c262dcca810611c18b806f990faa32dca81b72d41b05dd01d2b072f9a6a46a613c1c8c75d63b040072a81ce32ff072e92d81a3c1a0201b24067e9fd04881e1dd96ac1df73f906ad01e757ae7a81ee0769c1d29072f05bc1a7e00cb645041c3d0f9071d459a60ad06c10ea821804467f6a1137a8c752a044dfabf71e811a917106fbc0071e81a28062c97001e72072f01c41e6e07507ae41ef4077d81ca9072c49101f1bad38c9e8ad41afb068e41a37068d5f8569019f3072ac1da2074901cb9179064dc580cacfec18f5168067edbf1ba8b732a042072c912aa77c1aa5e867c53a67a06d071d01a2606e540079c0bd98f81cc1eb707bc9ba41af9067c41e81d22064d44f81a37076f81cb5072dc9e1384025d9141260068c14e1799de918d00076402041be9062a59e19e99e59dc1c71219740a041a224630ca921806a758ca81001cb4072cc1e6a2f0638078079d81de463f072841a41d361c6f4ef1707a801e7e00b97450402ea50c100db94404186a0758d29d9f8cd9bec19e84a176e06dd12e90ec80096422059c41be112c073d01c7f85a942a059b81c68067e90e90ed0f01da5001cae071ec1de806307981284a9c1a750699c1a2b061a418bb068a41a65576076c01c7d075d01cf6072ac5ac1ca97b513a537641a0419ec1b7859732a057e54c07f870728c227b76d17b 0x11a8a5c972a0403fb2901eafdc9a07fb25ce4106ae03b26160100d8c206c060e01e3b07ae41ab81a3073901c3a070e1e847c9fc8680791df85f16c01ef5001ced07498d89aa81ac183700dcb6504183a00dc96104cec1c65163078e13dc1a7d1e13f9381ab56b56f506894252d1b07ef064f5a8000748ccfda9d3d81a7c341ab46f36332aa0b8064c01a01b64060d01af4078dc1a620097324042072fc76e2071fd2b0197d7e1463001ce807484cf53d01a7a2c1ab26f10b6064b81981af2069801d81d4fd58c4acc1ab02a8078e4032a5cc1060dc1e340e46bf6e10097522054d02070c81c3077916c7e062c01af99e01fa0a54c68147401a801aad3f0072e41cb50699c7063c41f4025c8481829721a05b0cb921805f92e758ca814a4001cbe33367b70182813606ba02c01cee554812841a366be1085d9028106f0087212041ded00cc01cf46780a9075d939c1a6d1b149db99d4d0ad641ae54fd068cdaec1ac1c2506847e073ac1d32076c81a7b074a81b350b807ad9cc8c07ccc1db80a9210805e89accf92b751a0545d90281141dbd4f56b20952108058e656dcca81a5cb72a0418bf00492616d06c123e42d0085102041a018bc0779e62dcc681001ce966d3250a2381aba1d3c81a286b07277fa07381ad01dbb064901aa407e075ad2f01a621a676366a00db41305f06fe418bd) (cond (Nat.blt j 30) 0x106be50f59e1ce4182732d103aa1ce012246f8dc64109043a81a690699cdedcedb88e80197122a63c32f37400a06bd9cddd84182e73606a881bae079ec03aea001060bea3b59681060a0197c7b27b03ec7727b1064b11801aa4070b0d9f5950424142f3e47377e47397e301b94df41ef5188069f81baa06ee019ba420077847801df756a07be432a14e010ea85380402a14d01ca8ed6b0418283f53e87aa7e206498192407dddec41a7e5f44e13fd36106dd95dc0081f7400207cec0074841ef06be3760fe07bf03cc1f3707dc867a746c7b70cbb01ae9081eb406dcc1afb06acde901a29068d5ecc1a79069c558dea9fdc19b5075d81cff4d59c88def42f9eec0081aea0f207cd81f71141ea47687b60fd07bed1adc99ca5cc01afe069d01a787a906ec019b4003c41f3511ed44bc3f01ea326107be91a98841f707a5074bdefc1b7d06cbc18f506ea41a6f069ddea01bb306eac1dee061ac182d070e4ab4792616d8ec17b841ee89ce972d8e8167d001cfc3716b90ee0f907a079a41b6806c98186606af01aba06dd85d01d6b069b100e043d1af6273d1c41d73074fc1d2c1f2065e87841af0074072c01a746f606fb81ce86fc76c0a952180402e5ccc1099f1dc447fe7e40aa7ad07191ad0192406f066001cef069f4192795b632a0406366ef67976e06ef6616d0ac1a85b62b065cad06c1 (cond (Nat.blt j 31) 0x4cd81b336b167a061941eb82ae066f5dc18b41cb5001d6a0768cef41b346b37fa33506cc819e00e262c5f8074d81cb46b015dbc18640c973180403bd06806cc9dc81ef53b8073891d88f9cc81aa27b607cccf3a00b9753805d996fddd41aa33be7b6523199d8dbca36e076981d6f066f42fc1cfb064bc1d33073b69ced06c1078ed5dc1ba0a7b653a053f54c5902c108753180403b706cb1aac1eef3b2072f11c095f03b0fecb60904a981ffd7b92332347b8078d9e801d333a7d65f43b07f5950241079b01ae7003081b3a3a5069f9ed8ebded41966074d00078a019270738c1e3277c06de5cc40701f6937706de01b6e08e8c1e27730731073c9ec5ad006c18ad0c606ebc1a717b001bdd83af681ee73aa072d15f01bea06f981e25067b019aa1dbe9fc1cf9ce93d8183e6ef066b01ea7075981d62060c01af006eb81ce82307a27aa0f7066c8ea1ce59a4e84eeceac192006ae01ce07b1078bc37af779069c032a54e01064c4dd0087fd65a061f2a5681381b68729541a040074d1bc4ea5206f9019e606f815d81ee92ff06bf01afe06aa81bb634606e981ae6060a81a68075801d32a8b973a05eec3060dca7b9064d41a3b7ba06ab4b37f7ed2357ee0ec9838041a64001d3d11b992801a6306bac02e60c81424001d2f6ec34e901d68201bbf067841dfa06eed5c41ebc37f072a41eba17d 0x41cfb07a9819bd06785ed81bed7b0069841b2d7357782ddeddac1aeb069f457646240605ff73b7611a852966c0ca870805d901a7606cc19841b345f9776721952d61b059b323b6568173a001a750095322042a1c86011d391ca54c681b93d41b04199ca4c428100ff029c5068e41971074b41e7c06f8c1a3706c8ddb81fba7ac7a6066dc1f343f7074852d41c7d061941a6706dc5ec0286a536410a05dbddb01a6c5f16610a87208052edca54c28173700fe028428c1f70760060a41f303f3073f52c4183907646606be52941afb070941aff0087641041ba06660a865380402594c81a86ed4b05eb52d01c6f06aedce594a81b95d42b05d9dce5482815fd00fc1ce01b65060ac188d314f94a04ac1cff073941e7006ed54942001e8506de1dfee5f596c106bc52d425d4ca014b106bd2e7594e8100fac1d81e6b0065403041bb106cfddfc1f223e5073bd28c9adcfc1aaf7e33ddd17b5e8d3b41ab17e4531143075f6a2d94e8152c6ec7e90018eb06dbc1d217eb2667ea7b206bee1f2e568167d725001c5d95d99f99ba4006ce818200832403e407be8c9c1ce1068859bc1f76075dd8c41b6b072e5cc8197f001b0f8c1da706ce1de01efb3be073a11f0991ce01aa8061c9c8dadc186636c07ce5ff953e106db01ae676c14dd4dd845fc73b641a0419e526a0a97318040075ad206da41ae3))) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x1b65d41b040077a41fb843e07dd0eb41d29441eac0739c1bb307de9cc8e841d3b3b406ec4187b07ad01eb2069ec1aad2c1ebe00b654107f6d95241db65409050cc1b6e060f47061ecaf0193006ea0aac1dec06cf8183e7e5181a2c7eb0ca9728041d31074bd0b32d7b52c12e86f397cb53a04b943b25ca0100183132406dd418bb077ddc9d9e4006ea8807dc5fa81f6b07a8c1cbe0d3b54c4187b060e418362a5001ba91c1f707e907da81ea2072f60e590a81069c02773061e418e206da0187442706cd00076f50c82ec1f6a42d074dc507db93ac1d613a70758c1f6807a801cbb06a841a6f07de8036191c1074e8e9c1ba400a8434041870ba8d54b04ac0192427f07780ab018223b106db818b4077c1c819c8007e981fa80a0241bb3061ac9c41a6b06cc41b23061bd3e01b73201b350818bd062bddb81de5068ac19819a106fcc1d3f07ab8007e941df107e9ddd50b41fc806ec81a6a061a81b30061b93dc1b721c1b3406da97901828739641a057a09bc1b21060d18cc1f6257a53d319640a055b1fe0182a7594e81b8d653a041aba06007ab41ebd06cf158eeb594e81524076ec18000b207afc182773606fe15a81dbe062a14e159004260b176e07807cf0da41d2307cf90841d2b06ded2fc18616fa7bb7ba0729d7077e0186f069c4f07f901a6307ee0197b0759d8b99cdbc58fc1d37 0x53f0186f06207e94ec81d6c7365b606ab026fa7ee078881bf6003e4a4fb061061b9cd56d5df5df826b46a41f06a3003e05253e8180186d7345b406aa9df1df41f2507181efc287c06f881fa976106b8031ef7a200fecb5059f81bed6ad727003d91adecc706af81be0781fa7060801fa3466075c1491f801b30078f53e16c81aa867306fb81dac141cec7ff07e84eb81d6856e7a50670869818a907581ec01a267aa7a906b881abc6ae66406dd81b7a7a663f7bc7670686b30697a2003d460a1e41aad06a9c1f22070f5ef1bfdaac1a216a6003d028ae0f3153d9c061a5cc16c01aa60729032d94a017ba007532405889eed9cdcac01d48081072c41b41ab701807acc1fa107dec206db01d3607280ad41aa22e6062992c83a5df404647ac5c1f7a3625a5095f15e41d7307b9000ec07de5607ac41cec07dfc3078d41df62e406e90acc1836081ffb07b8c2c81bea06ac8b80007ef11881f78541eb007df82078d0b8cac81df506e8c1f3a3603b1074b428a373b06eddcd81c291880df881aaf06dd41be906190187f061941b657ec24183d7f2434074e41d376fc28bc4b2ef300077b1185ea41f770a289433f73a07df4e901d3e3b706ed04066d81c7c06f901d7207b841c281c32594e01069edf801aad06dcc1a41be706188b84193506fdcafc1df106d8c1e212da8c1a317311dcc818307a5) (cond (Nat.blt j 35) 0x11b81437ff1b7b73d41b043fc192846b012e1e4058c18f60a30ad7aaa96d54b041de807cdc1ca007872f06ef818b701d552064841f601b417f6dcc6410fb0649119c065368a401f7e06a9c186307da81ab34b6065d418f533507be9bdffb29da416ecfdb41090519050f866e004f16401faf079a81e6206a912cc1972063c8cc8186007d9c1ab0321060f01e7276b06fc0cc772a58241062ec18ab0a566c1418b2062cc2065cc8941a2307a07784db41f30061e81c75066fc039606a88183e07d941aae4b1065c1ba023af0790602237aa076900344e48936dbd52c1076f01f2d0723ab066f03d43d802c1e31078b55ec1f2c061d819bb6bf07207d901bbf00407ca401c1dad007079a001c1c6300707ed00201dad00b079bc0281eb600907dac0241e3d008079bc01c1ea200607acc0141eb600407dac00c1e2757c002078fdef80078951e9f884941fb03f006fbcef41bed075dc1b41fb6532581f325149c1c6d316ec477efdb653905ab16b44141dfa7ea77206b99d9c1a6e196d07065b81e2a081bba069a819007e047812306b501f30071ac1fae2926ab077e5fa5dc41ae506fb41fb4530db65319041d4c420177adb6310904ee01d72763069aa0a58c6815af00a8724041968061d5ca58c6810c96528041d663205b25a54fe765061b1846372b76c2fe97cb43a05a011bc3e8b07c9c1c62 (cond (Nat.blt j 36) 0x1423002e82adea400b9432002e0197c0029819ed002cf23b65a81002c6a3b65a810028c19f6002a41a3900284be000a07a8001fea576d2c1002901aac001ed97290e81001f6a3250e81001fc1af3001e9edc007965a943a04007506ffc007a072f80079073940078073d00077074b40060fd3ddb900075076ac0075076c80075077840072078e800760ed9658040074562005e8fe40179064dc00684f9005d4f98017443c005cc18fb005d018e9005cc183a001e722ea013990a4006a06417006ae01926061d139cd981f7b066981ae43350819ba068e01df607d941caa067d09063941bec005bc1a41ac182c4e406306add39819a506494d94187307de81ae333498b753a058a81f2907f841e744c192e41ed0a67f0c2a81ab43b1065a019345fb064841df2181f635bf6dd52410729c18ac067c4006806616c06006ad01f2762806488d8938c19a2061c01f7706b80cc41fbf079c9139ec8867d064b0186c081be8063847067c04dc1e6206b06ae018e30e301f601f7e07de0400531010444b30638418af063881ca8241f3f077c00063061756781912f8182606ac5380197f063fccfc186d07dd01abd32e061a41f24076d418231bb06ced2e8406f9662d94e81082d018bf1750a406ab82a17d57c81dec07cf40079841f3c06fbc2880166681f73062edbb819ea001859060896064941f64 0x400831c1cad0030bd003341bc0081a850648800880678c00ca06b0020670648000642019819429274ee08283107ffc1e2a07ac01eae07b06bc83cc2d82d42d01a76069d01a7c07ce01bd2881839069901b801c40650a4981d63163576069d41f37dc9654904257f066f9b901a62069c81b01837069e81b40142841ca10670a20af00207c002079dc0082d00781a67068e42a42b428c284457a00e8734041f03a0c820107bc419bb01b068d82a81c41ea807fd40259504107b0a607c0698c2941fc2b81a6b07cb41d41ef7079c418e5c95db4b041b56077b051819c18b310282b0a087a953a04796a3254e81061062ac0068fc2841ec1c41e6d068c42941b01ea307fc13965db4b041d82841dc1ef2063801de80a865280418818ae0c8652805f079a01e6c0a7069901f267890a106f070743aa1ca010fea878049062941e72a36dac10690ea7208041f3136fa7c652a07abf71a81c65db4b0403002a59181701a7f0ea6528069972d2c1a65db4b041f3733107c881a3e069d8187c7bb3f69a810ec65280401019ff0700667c1ee1062bc1e39073681e7107db81b41b79d96fb4b041e2e2c1d800828ee00207ec400c2001d41e360744819fa06dd94ec0070e41901d6708e067b50bc070206e06a06b90e754bc1c3c00180206794e983002e8ed800bb0ae))))))

theorem ok : empty (outer blk 37 700 38 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 37 700 38 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,true)],[(292,false),(1400,false)],[(292,false)],[(1691,false)],[(291,false),(18,false)],[(291,false)],[(838,false)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4013d0edb84804013b0edb7480400a60cba7480401370edb6480401350edb5480400f00a9854804007e0fcba3804012f0edb93804012d0edb8380400780cba8380400e60ea98380400e40ca98380401250edb7380400700cba7380401210edb53804006c0cba5380400ba0a985380400fb0edb4380400660cba4380400b40a984380400f50edb8280400600cba8280400f10edb7280407032e9ca01003b43b6d4a010180cba5280400a60a985280405032e8ca01002882a60ca010038c03fb6d0100e00ecba4040300372e80100a00cba8404020032ea081001d8032a6081001d0032a600100000017c100cba7404007400d987504007200b987504007000b987304006e00b987104006c00a987104007500db96104007300cb96504007100ba9670400c032e194100b06d00b98610400c032dd94100906900b97610401c02a5d941001a002a1d8410019980098765040064580261d8c100f00a9852040480261d5410100098753040000002f04021d940100b0098747040240261d1410000000fc100a9832040100261cdc100000007c100987330404c01950c81011006543004060f0064323040580150c8c10000002bc100b9613040000000f04021d84c100b140190c54100214020000037c1006431304018018c8441004005321304000000cf0430043215040000007f0400001bc1 0x1009a09ab6d0c8641009989a2e50c86410099099ae10c864100988992610c86410098098add0c8641008f89825d0c8641008f08f88d7d90c8641008e88f08cf990c8641008e08e88c7590c86410040a900dba61040086c0008480023223422bb643219040230232229964321904022e230d54321904022c22eb54321904022a22c954321904022822a8543219040226228754321904022422665432190401f26f72e58241001d36ea58241006997dcb76090401efdb876090404f72d84241001af6e9842410079b6e584241001a2ea584241005db6e1842410078c6d661d84241007b87c079d90c84241007bc3fb6ea01004e83fb2ea01004e01fc3b72ea01001f43fb726010079c3fb6e601007943fb6e201001dc3b72a201007843b6ea201004b03f2ea201004a83b2ea201001bc3b726201006e43b6e6201005d03faa6201005c83b6a6201005c03b2a620100212e005b43f432ea6201001883fb71e01006b03fb6de0101e0edca780401a80edba780400f30fcba780400f10ecba780401a20edb978040503b721e01005f83b6e1e01003a432ea1e01005e83fb6d60100c0edca580401760edba580400e10fcba580400bf0ecba580401700edb958040000004f043b721601005ac3b6e1601002d832ea1601004903aa616010048832a616010058c3b6dd601002b832e9d601004fc3b6e5201) (cond (Nat.blt j 3) 0x1377532861b040375377432861b040373328741a040371328541a0400e4542761b04036d532761b04036b36d432761b04036936b432751b040367327541a04036536733e432651b040363365432521b040174759210a040361338432610b04033f432510b04032bfecb9690401adfdba9690402bffecb7690402e5fed97690402e316cdcb97690402e1fea97690402bfeca97690402bddca97690402bb17fdba97690402fcfdb87690402fa160dcb87690402f8dca87690402f6dba87690402f42e6dc987690402f22e4db98769040171dba9759040134fdcb6190400e6fed96190402e7fdb96190402e512edcb9619040167dba961904027512adcb8619040277fdb7619040275126dcb761904027bdb976190402bcdc876190402badb876190402b8ba876190402b62a8d9876190402b42a6b9876190400adfdb65190400f6dcb65190402abdb9651904012dba965190402ae0f0dcb62190402ac2a5db962190400a1db652190401b6e908641004db94219040000009f076dd0864100aab6e8c864100aa36e4c864100a9ae60c864100a936dcc864100a8ae9cc864100a8365cc8641009fae5cc8641009f098661cc8641009e8997b58c8641009e098c19b6d8c8641009d898499ae58c8641009d3654c8641009cae14c8641009c2614c8641009badd4c8641009b25d4c8641009ab594c8641 (cond (Nat.blt j 4) 0x12e4cb8d64b040272ba8d64b0402702e0cb7d64b04026eca7d64b04026cba7d64b04026ac97d64b040268b97d64b040266c87d64b040264b87d64b040262a87d64b04026043c987d64b04023e2aecb5d64b04023cba5d64b04023ac95d64b040238b95d64b040236c85d64b040234b85d64b040232c75d64b040230b75d64b04022ea75d64b04022c975d64b040230a9cb64a04022e98cb64a04022c97cb64a04022a75cb64a0402282ada97b64b040226a87b64b0402243fa987b64b0402222a7a95b64b040220a85b64b0401fe985b64b0401fca75b64b0401fa975b64b04027da9b654a0401f887a964a0401f675a964a0401f43e8875964b0403e6879654a040273ba9d63b0401a685cb63a0401a4a87b63b0401a23be987b63b0401a026ba95b63b04017ea85b63b04017c985b63b04017aa75b63b040263a9b753a040261a9b743a0403ab85a983a04017487a963a04017285a963a0401703aa875963b0403a8879653a0403a6879543a0403a4987b32b0403a2875962b0403bd438742a04012e942d61b0403b7b32d61b0403b5932b61b0403b3832b61b0403b1532b61b0403af3b1432b61b0403ad832a61b0403ab32a741a0403a932a541a04036c875961b04036a874961b040368872961b0400f6842961b04037f832961b04037d732961b04037b532961b04037937b432961b040 0x4f803fc8cc02a50c814b52fa290d04a1500a74260550a721080469889832e1d601cbfed8a04392d761ca81bad875a0428032d486014bc52a741a04023d5313b436a0fed64804c9ced49d8ef4b98a891cd0c0ff8f943f2e62012f6ba5d63b049f0aa80294c981009761304294842012310a97438042a1d0e011231790fed98804035951413740b1ba7d65b0429d50e01bad975a045c9d4a586c10a87528040574caedb9a040572caedb8a040570caedb7a04056ec9edb7a04056ca9edb7a04056ac8edb7a040568a8edb7a040533cb9ed6b0404e9cb7ed6b0404efc97ed6b0404eda97ed6b04052ea87ed6b0404e9a97cb6b04052aa87cb6b0405284fa987cb6b040526a87c96b04036acb9d65b0403a3ba9d65b040366cb8d65b040364cb7d65b0404ee987d65b040360cbd975a04033ecbd875a04047387cba5a0404e6987b65b0402e4ecbf64b0402e2336dcbf64b0402e0edaf64b0402beed9f64b0402bceb9f64b0402badb9f64b0402b8ed7f64b0402b6ec7f64b0402b4db7f64b0402b2d97f64b0402b04b0987f64b0402aedb5f64b0402aed97e64b0402acc97e64b0402aad87e64b0402a8d85e64b0402a6b85e64b0402a4d75e64b0402a2b75e64b0402a2c9ed64a0402a0b9ed64a04027ec8ed64a04027cc7ed64a04027a2eacb9d64b040278ca9d64b040276321ba9d64b040274))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x4cac1c13a02ee16a50a8106100fd16ed1a11802b0c845fc2ac70b02b307354b852cc3fb65e010b3cbfed9a042c181ab0cb97380432e5d6012ab1e5781b65f5952810fe42306b00b84fb9188dacc9d0e91910c0ccccc4b9c61c32e616010ae421109821ea596810753208052a8ecc1b9206f1b8017d8af50f8d9d0d8cbc2a5952013fd32232c00cb984050a8b84019040c12f443943d4760780633381a41b81fa2b40a6087410805380290bef725d064117a4b700cb97606169d0e810cb753804214c82012ac00f8169d0a81dd0b01e0df87e45acbb50d91bd4e01f09fcab41b81f94884c5f53e5284f04b247f00ba846043faea20100a98300616a50e8187a943a049d032e14e0100853260432e1ce010cb832806e365d681085210806e365ce8107926f0873208050b87d65b04ab8d654a041cc03ae9d413e407300a7522044b1d52586c14fe205cf2ffb5e8182a541a0449c2e084201b8d752a04052f00ba7460432dd4a01178b7d654a04ee821d50e0100e909dc197b59442415a127e009d55a559ce88fb0026184c12644e5238749b983f52fe3ed3f742e4f92b613006000a8424046dc4f4184ed03fae1e01ba8d65b042a150e010f6293a51dc02a1c80100a875005d6a10a8122f56507521080431c84201852961b071f614a810cb8528043b0700dd099cef8fa0bc46acea153ea131227 0x1002a02b050ff2681849c5c070710760029cdcd380cf432e10e0133800db986048c42a6a2e5d6814ad0fb2640ecb858044885ac4814a1d068106b45d06582c1b84d61b046c8ca10428106a0bc012ec1f8ca0cc0da92e4cf98817f82e1d0e011210b87528042e1d4e0100b8752042e5d0e0122d1b92ff2270a51f93375645928802e10901a5b842a0449c4bca52b741a0402e1480152b841a047e03c6106582c10ed985804c9d042811a30cb732806df650e81001b96bc44af34d906805cad7650e810cb5328040ecbf98b04e0ecb5280469c5b404ab0684a52fa4a332800dcb87056d8d9c7943e03a15f0f84184784e0f91200ca87580402a1d4811f92eb1f51f35320e90ec8758047b0398b9039d6acbb2eb650e81175cbed98a072bb662814fd4a20eca3280696e50e81a5b872a07b3f6628100ca534043b05eb2b65d6810f3011dda4752fa33a0eb46d1b85a93623605ab53d4ff4ab0be2b807232a122601dc1d01d43fb2a201fed610906e35d0e81b8d943a04036e154107416d167196bb2fb65e811bc1fc974d61b042f02a5d4a010075413055d071e924a007d06b832dd0e0106107c00b754106dd3586c175a943a05d4b586c1b54d61b053df2bb5d6811b10ca5418042c47815ac04a546400dba9504c982dc6c8cc8690ae120cb943804032e5d01202a0e806d0036e1d410b51e7) (cond (Nat.blt j 8) 0x1543d43d87ec98c8f43d03b5d4a01a8ed97a05d53586c12f00b9752804ffc32e60a01a8cb95a060a5506812e00048c484b9d094acd09c036ea18156f3ee53d3be3e21ba06e1b30aa0c9743804fe4d00dcb90050b10a832e60e011260ecb98804ea85ec4ec5f43a0af88d82a150a01143bc1c40372a0813fa5777101e80e50f20f0554a5d06810c954380542f2003e54d0ee49f478ea2dd0e810e10ea8328043b6a3b5d681003ccae4fdd490fe4f854b8ead8b14c0ed56cd5a81c5319a949e549a56dd0e817e612d86c163c075541760b04eb0026150412b12e912b58e9400f05293a63f406b3c3b8ad0a814acec0388032dd50112100db74104eb089828ca3ea6635b70fec9880402e614c100d9855046dc2dc2d038654b586c1b53d61b0727b5d6810ca9528043254c6012fa00394aa5480e9403fb29010ac53b386c82e02b405385a13af4fc37978036e11414a54fdecfdbaa05953c1b34f2952b61b043b254a01183c43b2dd601a9cb75a04dec7a42a54ca0195cb43a0403a64f537a3ae23e0ecb838044db8320905884036f5829d8817f262dd0e812b223a20a00e853c0dd459ca9c025d504128e6303498002e5d0c157152816d237213925d2d86c1954b61b0505f62ad98cb75a042a15060100dc98206a32dd681237075105009f832a5d60116527917f0ec9758041cbb3f6e681 (cond (Nat.blt j 9) 0x1365463302a5d4e0107829290dd91f17c42982b60e5d0a810a8320804053c1b2359981892a58e401e173c6b11a76650087530052d51dd29d0f50b58dcba5b973a0405fb6fd6fb4e74a93af37347f17b37d43d43917867c1be22f3616355243473f3316b863217a4edd0a812109d84281439085420804021d4c813756aa012919dc80a9320804fb53850dc81a90ba435fecb619046a4294c820122972dce8163d0feca58048b400e71804bb43100b743004eb8eb0bd10baa72dce811a2638985b43b04042d1fe6fd23f17f63642b859743a045fc07645a257c6ff0e01fc015886e50d96950a8376357f5a157bfdb6109057d56f9bf4da4cfc7e87ec2f805ab5a51684345a13fe67f1b75a34244281223fa3f21216205b50eb46c2f857746a1660e31fa0c8743804021d098132a0a50872108054a1206376c1a41f50085324040215090100a532406a16d0ec12ffa5b743a04488b912f8ae8036e5041271196d059a165d0a812ea162a8cb97a04c946c8ed97a041f03fb21601004e9198cd988d8847d3abf6e6810eca858043faa160143d2275ed120a5cb72a06dcb586c1015c50815b4fa99ad5bcfd05a8b752a046806c82a0842016e22b62f25636c207d06067b0b43ec061015b0fb4021d48011af2f050f885008732004eecfa401d4c9c1405d02e5d4e01425004b168559cfb05a432a0ca01 0x10cb953805ea8de81d58b60edd0a8107b07c095420804fc0ec19a404b385b743a04dd8cb826670a107b013f418802e61481007bd2bc2818f0f8c2a5485494fbcedd9ec7b02cc02e5cd810b35222204ac221142b82d02dc4b807a71ed27c62853753552b5295234ff4b96621ff0cb7508054b07c16add64c82811fe07756e85cb93a06972e4e816a952b1a6ecfdb8a041d86a068d4b8a6350030800df894a94809a801e36b016c007908cc1ec74a40686393a84cb00987500503ab009754304e77276e76a2b600985470553ef1b32651e45aa3a12fd37107b608891bd3cc29829c367912100ba851042a404f74e74236a401ef51f81889c02a1d4e011797a436d47b6aa5a62610691e933d4f3a5b843a051899d05d4d907a429d04201017f48a4df91e81c5e62f1742473a218e062378009753504346b4671fa1f23e933700dba840401b77b04ed4e91e30ecb978048e8184d981f01c01ec037d658ab6e5d52410087536047987d15c84e47952dc6c07b53a4dcc7e51851b47cc7c0022137646e4720695989c45e716b66a5ff3e21f34d18031e54700a6a8b753a052a500b343d015ac195c33c4c046f624206847854b51b4788254c8201008543404f84db402a5d401679192c0cf032e142013fb008743604b7e165842813354bf1ad011a1c84cb002ea1c4100ba743061edd0e814a91851bf1b8)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1220325410a04880026a52a395808e03b650e011f14bb5610cb942806e53586c1101c41c908c5905d8580ca504281b9d753a04501491289488b1601710095322060a54c6810cb9328054c5d82c1b93d61b042a4c420102a365d6810d97538042a14ca014f8008e53e5ec8ef42d0029d0c8176d4ea5247ab6a96a552c32253816c2202212e937eba4d61b0402e5d04126663f1c2cc8953d08b047792bf2241b60ed975804ca90428136677b1f2008cc7d4ba83294ca0100d9743048a4da4023067d6a17a942e4e23f82762e81fd2753627731eeba5d94b05dd92c4027d0683f20624ea4ee72f48573f07c26126f4ec4be4bc46a26000a953005ef4ec5cf030ac13667a52d3e50aa3f5273bad973a052b9dcc04b74a35c663c0b14270b201aa0e4bc0642793ee793a9bb5985b943a04eb4e8de0d0a4222467e6e143b3ff26a2bb5b04b75c05343b4642f402276f85ee7287a56b322b22a00b983205c759610a052cd2c56a09982dcc82010c8320804032e4d0187cb93a04036dcd4100c84340432cc82011bb4723741e701726c3e1452f5ab5b81bf94cc47a12af0611b80a8750804ab4fc802e1d0c14b92b767033722e0a73a71ff455f924daec2a4ea541b8019e14c12e8ef821f54fa70aac8b4e992e07dc8b0052f4b53bd6b166642923a5a02c7f402e5ccc119ca48ad2d8025d4c81074229067 0x42dcb89298dd868cdb85e0547016c27927e01cc92cd3d4dbde9978da0fca8580406f856d0b343577172608dacdccafc2d1cc12c53ccdb418203af31bb002ba6f70e963843e6731791a5a5cb92a06971d0a811654300b92a11a452c17452472d0b1b92d61b04aed68406f377900ba85204036ea14166d0ed3e027185cb43a05dcc3b214a014603641f217b5b83a67686e3a5cb43a0614ad86c116f36001394b9dbf10b404ae1c06ea2ad6a46a253f57956956d4717be5cafc7c0be89fc7f95acfa5c805a81d0bb002a1950122036406189bdcb27500ed9650403b699413720767232ae00da977051bc308072618a8d6a10d0ce401bb26f373ca7ed6b046983f29d6014774311fbcafdb9a0401e36fe5a133442f42d1fb1fa00a899dd9e9c81bb4036dd0c13b96f43bd00da61304036d84c1273275752a61b05dac72a2109e5cf06fc233857c26632f1f64281f501be06dc6f52c46c43254ca011b50109ccb06855ed5e432e54a016f54361ba0c95428046b46c805703f25682201f52606e54200663217bb01ad09ddea14a558d4cd4dc18277f06a43fb0f200b74320402e1d04106b79ea0c9def8ac1ea8036e90411bf2b33a46e900cb9800402e60881685ec3b6a0e0100a8324045985e84fcd820add0681238191bc025d51414362b432626b16682b541a0402dd488167537e4227ad1ec) (cond (Nat.blt j 13) 0x6a2e54e81060e5ddd64e27ff00a75410400617f3377064858f9663463c448ac815b945b07b022f03e66d4994b9eb99800ecfdb7a046c43b1d4e014f5018e9d34ca0036e5dc16373727f66ee6d7bc4f4cd86bc23b52be1283bf1396a613b13a1b17e313c4b12e000c898d07e85907b1dbd4e0077f68dc0f2802ea5cc16347f36eb617b18d84ebabf6e281eafdb7a043aa1d60114785da128c4635dca961905e89da43b2a5e014f952b4ef23b34cf06d56e5a90efccb8784801fb5b943a9d0e011c036e5d4162e1bc76347e62c41791f8d3f94e93f002e9d481243b29d6013371b000dba75056cc8d59f8ee4ca06ee1729ce8101f99af8b5bf063b1f89dfdda1ae13cd3a4e94ee445b132606552b1bd7bc7ba3ad5ed1bc2303a43eb3e7fec9619058889a7abf7268147b01db8baddd93b9df13c1efdad5d95f8daec85bc063a43a9d4e0116c0ca753804ec0eb1fcdd943aa50e017686724b7ca9db7b045ad7f1cdfabf71e81a8c753a052b006e106389bf8685dd5cf93a52fc5fcdec06e01223374ac0fc5a80bb5b40c18e16fd1a07a673d00b9751052f45f4de407297642e67230b95b21203354aa0fa5a600dcb770529dea1ed9f99ff80372e0c1062995d981380f30bc46842000db7450402ea51c143c1a40f722532f6a506f3f43f2503b6a1601303fb1d601180372a1c147d1a50c036e61c1 (cond (Nat.blt j 14) 0x50f08c892a00fea8380403aa0c816205ec00853220403a14d41061e418775b200ea856050ac3a94ca0123967646406099a8297260e8107f67901c85fb018617397e35644204343697f456c5a07fa56e7bb060b1880196100b653504f009543405680b67246006088477d67c6383ad37f1f85fa5a40bea5c973a04183223542b07b0ec9858059d007a6060f1cd14fcfed0f5af59bdffd0bd7965cad86c15d1d853a73f8985b62b06a16d8ac1060b48c19801da9725ca813f64ef00182f44a94ccc3aa54a0142501f81dfdce8cf5ebdfb8183572d060b418b97ad7b54fc09ef48acca81dd5e02eccc4dd47fd8b8e847e8f01efddf9ce5ed8cf0183472c060b0ffcfec9060a8add5e54ccdd07f89858b4e81084e0fec958047e0a8007bd77c737064a0183272a7b45353f142533a7e553d7eb53f060a802614c411b1009532404388a884918a42548420100c97540402a5d5013fa3fc7b10c18b17a57ad26e06f0ad7b51f23f81c329d4a010003b2a0c1a8cb65a06a31d0e8127276646f5b1752b61b043b1d4a01a8cb43a043a9d4a014f343f06701c8deb8dfc1a418233237fb16a060c419213e46ed5e01743f610cadef1e95ed94c14b86b418818cfc8fb818357a70ea953805ea9085ad12ca9d65b048e11c1de4183b0655a84f063e06401fe18e5612875b974a056e09e48d94913a002a54c81 0x4036d944172c72afed6519056a52c418280e2060e122fd5af2f12bd4a901dc5a89edd47e100875440487e218182872167b00874320418f17bb6f00cb95480432a58e013e300b965105c9dc95c8d1c568d2acdfc182a32f24a00183467c3b16ee7263e101eb59edec0d7ba0a87548051e82e1d52013b106291de83aa10e01063a419a97b5062b5db48819e9ee5ffea2d952816ff6fddb6510905ca15f12919f818237fb3f118183c73d111a82d4de0eecca3725946410ec964804006281de018280ca973804bb15f8b80ab11b00671062d1bec2d1ce594a811803f81e30e2061d030a26f37fe6bd09fd9bbc7b42b5d982ac29806e00b45ae061d403a77e40e0061c818b01e1061e1db818be062a0fd98e58c41e092920ea0b04bd00db9430402e5cc810d2dd8cc643d3e42620f708d94d80d01f9df84e918d81d42f4186f3f31be06294187576b062ed8b8f0ad00b975204443b3e22600f54331461dd993f5abca980372e5c16ac6fe4b8061d5db49ac99869c5f99b03b4ad88c03aa97250a810eb4f336a01ff8e802e4186b632071087532805d6e50e810bd3ed1b8061fc186f765062d58a0900db945044a92b440eda758052c82953d90d41909810e9f9cd9003729dc107653d069016d0dbc18204f800183c0e500ca852049843956a0ae0321cca0123d43b01ecc18697617eb56c428231))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1061cc181db1da81bd7a93c9bb1b061c4186943f6ac105dcddb725d46410ec9738040066d4fec19b36e17f3481cc19f27fe063d9ed89a4182246e6b1064c82061c1d06c6e943c6a9060801a1da53bd79dfe818f479f4aa6bb32f3e34e74b52fb0705ed0019b4060f5fc8fe9b8114a96ba6ac072067c5ff418f57b52687f9063cdffc19c1e5c90375da1d981ade066893b9ba173f6061950ed5b9aa03ae5ce015d81724e532d0019b23f86be28f4a76b80707ff009651505089aa419ee7fa063c9ec8995fd032d952015f84770ca943804192a065065a0186606189bd6eb5952814a562e5f552c14bbca9ed6b04fd4ee9a83b2ff5ac1432fd6510905af80066a419a7060b0fbdad5bec64626a5064999e419dfd1d6f336a47e6af6a171fd9e00a8434051892d12f8af52431210f01927063bcfa8f807a5fddb993b99e82e5d520182b751a049add46582c16b900fa9ac0189fbd741fc5c815060ddcc1aa912856832a10e0160ab52e55d4d009743206e75952813e30018293e66ac18195bc1be9e066f5fa418e17a12342dff5ac909c019440c1087510805cd9fa517eb3c183172a6a46fa7e3062f5ab0773273c212e1b060bcf9f6e5d46410c97548044ed2b8bd803e16a765fa0c3419b87e4062f1df08bc67f86ad4227687e61ce060b9c9da848063e1f8018ba06380183600b97310662d95281 0x4191f47b063817c5ead2b1c940062061a9ce018c18af0754720b657406b0608c18b33a64d525e47a7418bf066c5ea8187d56e67e72472000a9430052c8021cc9010fa0e873280419a473b32b57707c438627061d88e5ca9506810a95438057954d61b048e61fb65681066c95f50a4069b46a0697c18ab37e2cd4fc0ca8738042a1cca010a87308059c5bd4186e77d779061f13f509c3fb29e01a7cb95a0588402550c81739542a050fd509842c17be739420a04050189181c9b25f596c152b0a301375f43e7243c1850068b0cf8325cca0162f5e972100a9732050fc19670679018657725247aa854961b041fd4d464ed00a873405991b8018610b85438042e550e01536541960b051ccf9d1e4ad819386e3232019a87b65b0402a1d4c1062853a400818704ae00555a80015cec015bd9e80011cec00de9000818700ac00f06094182442c6f2062e018a177663e6225366ec4be14377a07d070067f5489481be91b5ee423603f44f84e632c0a15fe0018a97fe7be6f10608ce06090d062dc18a063d53500b65450419fb07b6f846b7b7778520061f43b2d8e0100db65304035951c100b651305dc9dc1b99084d98dfbfb2d464106280aa97cb5b0725f552c14b400562a004667003066f800819bf0019b8066d9fd9b901d819f5060941823060841ac18f97b926c552b51c5af9ad019351418aa) (cond (Nat.blt j 18) 0x52cd8e57b4fdc00a6062b42902dc29c1869062a42d42ac18f73ea0773b6079662288b15f98a057685337640cb6fe87c943a059a5afc5a55569062f018c856b6ff0659cd6716af071581c11d400a50b70629c18ac77a063d55f13d41b41992f0de21fb5968147b5670e206a902fde85ad449000a20a70a00b50a3063ccf981cc1d418e777e093cc4a4183d060a81a2e06907e4ba063fdfa80062a02c828818640b10a60b44ba061b018f2155e489c606181be5995aec29cc8201164061c418b700a753405d6f9065859ace06b3c1ab23b5968146e1856a8001f5dcc18a507e0ac4ad0a20b00ad0ae3e106e3ad069c81876063b81c01a790f10a65af70021d0d01060edad818b30b7543805585bd56ad99d0f19064f447e17bd06380a2b60677772c1992d11ac18660618832a14e0131a9032150e01002ac1f5db818a04a8063943b02856064e999018375aa060e418e973a73448192e356e919c452b7300cb87280432a1ca0131199880184188076b0a60a50a84a507307a5227376610e95a7369ee54a81a7b953a04a7335fd4ac87cb95a05e76e0fec87805c46a4613b823b0ca85280723b656810095413059e032150601001c418b972e060ac3dd0ba1ee50e81a7b943a0419b700a73240402e1c8814fb720001e91dd5e419e65f9ba8d63b0729f596c10ad00a832204f066ed0d10c96980076 (cond (Nat.blt j 19) 0x56d038ae5f596c15ff0c3ac2e1eb43885ec3b2dce010018f00ff0f10f2120101aee5b10bf51ebdc068065b8196a7ed00fecb5042fd7e13e1ea82c18c02b9ae21fae5681003adf81900874300419205247235ab47d7fd084c4406195fac5a41966003edef8032ea0015eb0e30619400e70eb0ea063f5484206106584a5a76a26a010031e9c1810d7fb2a5a4167212000193e063e8a7a549e065b83b2a0e0166e5730eca438072b5952810819610b319df9ef94c400e00f20639ded418f66f95a118e0bba8b973a044fddf1ef14bc00ef7fbdca9759050b019670018e37b113c0fc0f60fb002fdec02f02ec3b5506b8c18207fe00b651104fb0394506af001950d410a9653805bc44c95e509ea1f2d6c10658419311eb002dc2e839418780e8063e9ec53b9006af9fecfa0dc044f15217f91790629a1f2d96815260ec873804bf000b3061d418b50b70b40e506b8438438838cd5dca81aa96226ec176062ad5d818e9070615e1cb019745e267e1dfe018f77f64ee06107e4ef7ae065c019660754108053a8187c4fb0d4e32a3596c153619080067fdc8541904bdc3b214e01002b4186f0b10aa0bd063e5c999e1c905c01a8196e061addb94e450eca8780436350617ab065943b2dca0106106306276253d002ac2f02b939584b53b55380659d7bd4c19e59dcbc88a000ad06897b2be62c17a70ef 0x401031c32e5d201003060ec00c3e4498588008499e9c00df9000818ee003fc18b3063cc3d04883d448df5c706bcc1af10761b4)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v292 : CC8.value h 292 = h 1 2 4 := CC8.value_turn h 1 2 4
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v838 : CC8.value h 838 = h 3 4 6 := CC8.value_turn h 3 4 6
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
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
        exists_eq_left, v291, v18]
      cases h 1 2 3 <;> cases h 0 1 2 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v838]
      cases h 3 4 6 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_case4Proof
