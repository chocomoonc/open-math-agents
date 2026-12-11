import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1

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
  ¬ (h 0 1 2 = true) →
  h 7 8 10 = true ∧ h 8 10 12 = true →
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
  ¬ (h 0 1 2 = true) →
  ¬ (h 7 8 10 = true ∧ h 8 10 12 = true) →
  h 7 8 10 = true →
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
  ¬ (h 0 1 2 = true) →
  ¬ (h 7 8 10 = true ∧ h 8 10 12 = true) →
  ¬ (h 7 8 10 = true) →
  h 5 9 10 = true →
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
  ¬ (h 0 1 2 = true) →
  ¬ (h 7 8 10 = true ∧ h 8 10 12 = true) →
  ¬ (h 7 8 10 = true) →
  ¬ (h 5 9 10 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro p1 p2 p3 p4 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 7 8 10 = true ∧ g 8 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  by_cases c1 : g 7 8 10 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1
  by_cases c2 : g 5 9 10 = true
  · exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2
  exact p4 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0 c1 c2

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,true)],[(2220,true)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x432a10201003f01d950201003e81d94c201002c432a08201003d81d948201003d01d94420101e00fedc40400f300fedb5040088003c1900edcb40400ee00edba70400f100edb900400ef00dcb930400ed00dba9504007c06400cba860405c037261010039c036e618100394036e608100400da984040000003f0402ea610100000013c100edc740402803b21d0100f00da87204034036a1c0100b06600ca87404008600806300ca8720400b700d98710400b500c98730400b300000cf0402a61c4100000017c100cba660400a600db96204054032a198101300ca864040340366184100b00b98650402402e6184100f00b9765040180361d84100400c8761040000000f041e80261d94100000037c100ca854040141d40261d54100224000000af041c40261d4c100180031d950101e00c765004070025d950100188036e51010019c0261d141001940261d0c101400765460404801d95101010007654204058036e4d8101400db934040640261cd4101700987330401801d94d810040076534040000002f0401d94c810000001fc100edb2504010036e498100000023c100db924040180261c9410040098715040000001f040261c14101400b21050404802c840c101000b210104038024840c100c0052105040280108414100800421030401800c84141004003210304000000bf0400c84041 0x1006c43f6a1e01006bc3b6a1e01006b47a03f2a1e01006ac7983b2a1e01006a4790372a1e01002165002170006946a032ea1e01005c43fb71a01008ac3f6e5a01005b43fb71601005ac3b71d601005a43b719601004b832e59601004dc32e19601006c032a19601007d43b5d9601007cc3b1d9601007c4371d9601007bc58c329d9601004e43fb71201007cc3f6e5201004d43b71d2010031b00021b10058c5f832a1d201003d832e59201005e832a192010058032e95201003c032e55201005d032a15201004b4329d5201006dc31d952010031ac0021ad004c45b032a1ce010039032e58e01005a032a18e01003e43b714e01002f832e54e010058832a14e01003ec329d4e010069431d94e01002d832e50e01004e832a10e01003cc329d0e01005f41d950e010021a5003e04cc32a1ca01002ac32e58a01004bc32a18a010029c32e54a01004ac32a14a01005c031d94a010028432e50a010049432a10a01005a81d950a01001ec32e4ca010029032e0ca01003f432a0ca01005881d94ca0100216c002f43e032a1c601003d832a186010029c3b714601003c832a14601002ac329d4601004d435d94601004cc31d94601003a832a10601004bc1d9506010039832a0c601004ac1d94c60101c0cb92180400e00ca82180400790ca72180401230765218040084bc007e0b90ca87080400b7) (cond (Nat.blt j 3) 0x4eb7ae48424100eac582ea48424100ea47aee608424100223f00e987a4dc661c8424100e93f988424100e8bb588424100e83ed88424100dfbad88424100df2e988424100debe588424100de2e588424100dd8b9e6188424100dd3f948424100dcbb548424100dc3ed48424100dbb6d48424100db2e948424100dabe548424100da2e548424100d98af66148424100d93d948424100d8ad948424100d825948424100cfbf908424100cf3ed08424100cebad08424100ce2e908424100cdbe508424100cd3a508424100ccae508424100cc2a508424100cb84926108424100cb3d908424100cab9908424100ca2d908424100c9a5908424100c93d508424100c8b9508424100c82d508424100bfa5508424100bf19508424100bebf8c8424100be3ecc8424100bdbacc8424100bd36cc8424100bcae8c8424100bc3e4c8424100bbba4c8424100bb2e4c8424100ba83ca60c8424100ba3d8c8424100b9b98c8424100b92d8c8424100b8a58c8424100b83d4c8424100afb94c8424100af2d4c8424100aea54c8424100ae214c8424100ad994c8424100ad3d0c8424100acb90c8424100ac2d0c8424100aba50c8424100ab190c8424100aa950c84241009b03f6e6201006b83fb71e01006f43faa5e01006ec3f6a5e01006e43b6a5e01006c43fb21e01002178006b868c3b721e01006cc3faa1e01 (cond (Nat.blt j 4) 0x4043a4aa987542904042e986542904047afedb3290402e34a4b98732904026cba9632904026bba8632904042547e9876329040267ba8532904042a47a98753290403fe986532904046aedb432904023eba9432904023dba8432904027d47098743290403f498643290403f8985432904043efedb61904043cfedb5190402a5466b9873190403f446498753190403e8986531904022bba843190403e498643190403e8985431904042efedb21904032a438eb9870904042afedb609040428fedb5090401fcba965090401fbba86509040422fedb4090401f6ba964090401f5ba864090403af42898764090403faedb54090403b442498754090403a898654090403f4fedb3090401e8ba963090401e7ba863090401e4ba953090403a83f8987530904037c98653090403e8edb43090401bcba943090401bbba843090401fb3ee987430904037298643090403befedb2090401b2ba962090401b0ba9520904036a98652090403b6edb42090401aaba942090401a9ba842090401e93bc98742090403aeedb32090401a2ba932090401f53b6987320904033a986320904033e98532090403a4fedb109040179ba85109040332986510904037eedb4109040172ba9310904033298531090401af98431090403b7fed21090403b5feb21090403b3372edb21090403b1ed921090403affb92109040 0x1017be486cc2c1017b5486cc2c1017ad086cc2c1017a6486c82c10179d086c82c101795486c42c10178d096086582c10178508e086542c1016fd086086502c1016f4ffe0864c2c1014ca152482c1014c214e482c1014ba146482c100eae106482c100eee0c6482c1016c4fce086442c1011b15ea1e4c8281011a95e21e544281011a15da1e4c4281016a4861902810169c86150281016948614c2810168c8610c28101685085942c1015fcc85942c1015f5485902c1015ecc85902c1015e54858c2c1015dd0858c2c1015d48590c281015ccc85502c1015c50854c2c1015bc8550c281014b3fb6d9641014abfb6d9241012ed4d3661d9241012e54cae61d924101493fb6d5241012f94bae61d524100bdaea59524100bd6ea195241013f3fb6d8e41013ebfb6d4e41012d1493e61d4e41012c948ae61d4e4100aeb72594e4100ba2ea594e4100b9eea194e41013bbfb6d0e4100c953e3661d0e4100c8d3dae61d0e4100afaea590e4100af6ea190e41011dd3c261d90e4100ae6ea150e41011f13b261d50e41011c261950e41012f3fb6d8a41012ebfb6d4a4100abaea594a4100ab6ea194a410119ae6194a41012cbfb6d0a4100ba52f3661d0a4100b9d2eae61d0a4100a8aea590a4100a86ea190a41010eae6190a41010e52ca61d90a41009eaea550a41009e6ea150a41010e2e6150a41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x614e54ac1013c610e54ac1019d1b921d650ac1019a219650ac1013fdb821ce50ac10199218e50ac1019a214e50ac101985aea1da4cac1019a1ae21d64cac1018f21964cac101385ad21d24cac1018e21924cac1018f21524cac1018ea14e4cac101491ab21e594a8101489aaa1e590a8101481aa21e550a81013f9a9a1e58ca81013f1a921e54ca81013e9a8a1e50ca81012fdce194a81018b9d6190a81012edce190a81018a9d618ca8101295d218ca8101899d610ca81010bf2136c6c100c89531c86810148d9c261ed06c1014859ba61ecc6c1013fd9b261ec86c1010d6a1ac86c1010caa56c86c1017b21924c6c1017d19921d6486c1017a2196486c1011b59821d2486c101792192486c1017a2152486c1011e58ea1ce486c1016fa18e486c10178a14e486c1010fe10e486c1013958ca1e5946810138d8c21e590681013858ba1e550681012fd8b21e58c681012f58aa1e54c681012ed8a21e50c681012e589a1e588681012dd8921e548681012d588a1e508681012cd8821e4c8681016b9d6188681010a5d2188681010e5ce188681010ddce14868101699d6108681010cdce10868101689d60c868101896486d82c10188e086d82c101885486d82c1017fd086d82c1017f4c86d82c1017ed086d42c1017e4c86d42c1017de486d02c1017d5486d02c1017cd086d02c1017c4c86d02c1 (cond (Nat.blt j 7) 0x405e1a85b63b0406337f4987b53b0405bca96b53b0405bba86b53b0405b9a85b53b04062b7ec987b43b0405b4a96b43b0405b3a86b43b04076d876b43b040774875b43b0407727e2875963b0405ed7e0874963b04076a854963b0407637bc876953b0405e77ba874953b04073e864953b04073d7b6876943b0407647b4875943b040738865943b0405ef7b0879653a0405ed7ae879643a0405eb7ac879543a0405b7748653a040738758643a040736758543a040778db4e32b0405fa7a2987db2b04053bc86db2b04072e875db2b040536c93db2b040535c86d92b0405b7873d92b04076fa8db92a04076d423a7db92a04076b76db92a04076975db92a04076754db92a0403fba7db42a0403f9a7d942a04066c75cb92a0406f065ca82a04052fa86b92b040565a76b92b04052ba85b92b040529a84b92b0405b473c987b62b040525a84b62b0405b0738987b52b040521a86b52b0404ffa84b52b0405aa732987b42b0404faa95b42b0404f9a85b42b0405a472c987b32b0404f4a96b32b0404f3a86b32b0404f1a85b32b0404efa84b32b0403b1a7b642a0404eba8b532a0404e9a8b432a0406ac6fc875962b0405276fa874962b0406a4854962b0405356f6873962b0406a0853962b0404fd843962b0404fd6f0874952b040674864952b04052b6ec873952b040670863952b040674 0x7236d968101aff2369968101af7236596810018b087d965a0406e8a96ba5b0406e7a86b95b040062a818fa987b65b0406bbca6fe4b0406e1ba8f94b040063a3b6fd92c10018e6edbf54b0406b3cafd94a0406b9ba8e94b0406a7c86db4b0406eda76db4b0406a3c85db4b040061da1d76d2c101b9e9db652c1019f721b612c101b8e9db612c10018b7a8db94a040062d71f6e52810018b3c6db94a040062c5db6e52810018afc5db94a040062b5d76e52810018ab65db94a04066bc8da64a040669c8d964a040667c8da54a0407ae75cb94a0407ac65cb94a040060c1db2a128100182e75ca84a04066da86b94b0406a3a76b94b040669a85b94b0406a9061f261ed92c101992a56d92c10198ea16d92c101a8c1876987b54b04063ea96b54b04063da86b54b040060801870875964b0407f5061ba1da552c1019e4186c879654a040635ba8f93b040060f3b6fd8ec100183aedbf53b040060e3b6fd0ec1018b6ea3a4ec10189f2a76cec1017e325b6cec1017df21b6cec1017d72176cec1001831a8db93a040060bf1f6e4e8100182dc5db93a040060add76e4e8100182965db93a0400609f136e4e81019ae1f658e8101cb9d32e4e8101ec9d72a0e8101ec1972a0e8101eb9d32a0e81017b6a1ae4ec10188e9dae4ec1017a6a16e4ec101eb21d6e4ec1018e5fea61ed8ec10178aa56d8ec1)) (cond (Nat.blt j 9) 0x5ef9e8cae8ea99e0f0782e440ba9e2224e85207dea41b9f903fb696010feda6805aa96db4b0432a596010ca962805ab83298860121bfe9936cac17032990e01b96542906e590ca410ca654805aa65db3b05d8c187901dd8ab4df59ac036d894106a2b600db42504aecf1711fb4b54e57b500a642404ba64db3b05be81d90ca01061adda69976d2c107532180432994e01b965329040ed964290765bad2c1076421805adc07a37682a336f63d00db525041e8ab8036cc9410bf13d1bf4ab4e300fdba405dad00ca964804cb6a5b6cec1a96db5b05b88cbc5a41d508601725a54db2b041d0c86010ca543806d950ca4101dcfb2bf66c101dc7b2bee6c101db72bfae6810019a176bcafdb9a04006383b7ea628101dbeea3e5ac101d972bfb5a8101d8f2bfada8101d872bf6da8101cff2bea5a8101cff2bb65a8101d871f6e9a8100196f73dcadb96a040065b5cbf236e5a8100196ba8db96a040065a71f6e5a81001967771a7db96a0400659418f387db96a040731cada96a040723c8da96a040731ba8f95b040064e3b6fd96c101c972bfb568101c8f2bf6d68101c8f2bb656810018ec064f261f6d6c101bd325b6d6c101bcf21b6d6c101bc721b656c101bf71f6e968100192b6f9cadb95a040064a5baf236e5681001927a8db95a040064971f6e5681001923a7db95a0406e3c8da95a0406e1 (cond (Nat.blt j 10) 0x429908601141d461c8068f097250600b743946b6ff31029495243507700182b077066c03fb662016818676574790e00c642180402590801068e06fc1c402e508c100b942506e538cac16fe4321049b1db6d2c11180afeda962905189bd874fc250b01b800689019312060019fd0b75a2068c421908601121c76d94b0535150a96518056061a545908281536421a05c4f50c75108040254c501060a44fd3eb9532906e5790ec15003f90d417a30a7064321804acfb650ca410019f0066d432d90a010ca642805fc9e0feb98804ee01901a6d4c3c9559700eb96507ae590e415bb6a592415ddc8dec18e6eb96549040261944100a9652042a594a010a965380418344f24364c4bb1f699681b95e42b05cbf6dbf92c1da6fe4b071f6d96817f3eb6532906d9790ec1eda864904aa82190ca010707b401cdc18b50678418b1398a13a0936c7337311b01620feba78040068e42f8f00b964507ae590241b96e54b06e5bad2c1eb9420905cf1c90d9418b04fd37d4e14250c7521804be31f6a56810018307ef37c00b9845057b53ccbcc03aea54107a0690c764280403fae9017256fd7b316a5bad2c1171f6a5a8101f9c18250687ac0777bd7b24ed3b32ed2e36a160284a10191c89be832a50a01da9eb4b0401a02222f0526568060b0036a1941da8eb6b07b6990a4100eb63504b737eb64329041980 0x419204e2eb9632907ae594a41416320a04a8c1d504201546321a04046a640190c901061e8320197a061981862331b94e53b04e22e001834065d98dfae590a417f70096435045dc183a00c76440431d8ca013d0c4182c060b8a8cb942dc0061cc18f22740a4eb96539041d50ca01276eb654390447fa4390c7542807ae550e411b3010f0186d1088880c74328050a4bf4182600b96350404b90bd061a802e50d41b94e63b041901822060a1fd109652d8ca810c74218076dbf8ec100c75440428400b642a4463601660a8152c83e5d069cd7916896807c07a8b0736bb6508241d94e32b05ce81d51b9280c88196c0650661a853a06806906a3802d0c90128c7ec01098d0feda780458428c19b50a13ad061902f01abc7b2141b84956b55f518d0fce8cdf4b8c8e42c9cc5c95ea9f92a7fad28100a9641043d42ec19341310e90bc0eb0ea0ed060c994e50ac10eb01ce44f41fdeb8f9cb1a13610ad060e819b30a006b06c0a10a27be7a6064c8cfc01950cc106d3fe2fa5624a60a3073b95e32b05e801cc1d41d81dc505432180596d0ca817e2db4fe3b040060060a0bc43900067a1cc8fe8298183307f066e018ca240329d98112d12300b9643041d81dc18c1e057a57b53be064a4029d49010643f52f153947d07a17506a7781a906b75a643a042990ca0106b06c06d0be0608803f407247c0e3)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x46c01abc1b100da76504006584192706590395e1750feb968044d87b43fae4e011750feba5805aed9fd99d4a51a50f4e84decbfcbe49edb84193106499fdc18a20669403aa19413f21bc1bbc64db2b047802f43e5b9c2fc19a92c2a47882c818e4062f018b2063b13b432a4ca01a64eb3b06a5bacec196feb3a0419fea9feb3a071f69928117c00fa9660468ee5950e410fa65480402003195141ea65429046e3ad950a4112e1e6dafeb6a0403299581064886d0036a15411b10019b62f6ba5432904ad96eb5b0489b1f695281dafeb5a071f65928100ca9660418fa17116f16216e002a018ea0626c19693ad2eb0fb165600150c9415420638cbb8d014ddba418e810294622deb543290403ae55410028031d0c60143b1dfc80e654329044d418e2277c7db54a057b94e62b076ff996815287e1543621b04052e130062f402e594c100b965505d0689c19faeb95209050fd0ec31cc86010742f4c7db64a06e4f94ac1db6fe5b05fa005ba060ffae5942412b900de081f8eb9542906e57992c116f060b4066f062c018f1681830063dc6c41ab2064ec31d90e016e5950ca410096433041a031d50e01eb9432905d819c8998315082010019c18a9063f8f4fa0731690c43218058b4cfcce4bac0254c9c100b932507ae4c824177e00952130419e310e063ac6941aa6064bc31d50601654921b040 0x10e73c4f04d9ce1cd94f94893e10e10c85e018bf062bc02e54d4106afc193a18423206add19e54ec86c172e061c81b670612307a9976cac11fc001ab022d0681c31d04201009f019ee58c8241c76d93b041d8c8601001a22065dd6a17b0186c00d9325051b69d764ec10c86548044ddc8d3580065cc19fe27437806a983e9cc81b4ca0c00b954104db5a06bdc5a435e323242935b39e065320805c061887602995001970067ec9c4dd41bf014193a064e2592d4ec10a4ed965090765b94ec167453800196c067dc9b4dc41981a6c539ed9653907657acec107ffeb32090580019686419f326936d068b41aae0ef7270626167b327d13f07a07d5d5142063e018fa064c81a68787c08dc7bc00659c1841aad54db1ec89f04f81e41f019f22680ad069e96e089cffb1d364ec1d93eb2b051060d8928c350380066dc1964067bcda41d81e5bf46d89953542a81a7772379d1e206906bdf6a7ad6c1daeb98a0592a54a816592a54e81c7da86a04187d6fa069f945b597acac1060be592c86c1954b21b0402cc84c10764108071f6552815aaed953290403654d41415320a07b64c82410019a7064d019bf235381a7afeb540904ce1df89a04a81941a2592ccac1067dc02d50d41c7d654a05aad4cdbb41d0c82011ef074310807facc4241c7d864a05f8c18f6068b3597acec100ed865047e43fb61e01) (cond (Nat.blt j 14) 0x1166d95e64b04036d88c11e54ed8ac1001887c03cc19f92ad30ab0ab8abdc887ce54ed0ac100feb45059916a0193f13fd95e42b071f654e8101d06a8402618c4106a99ce87a819f35b85e4ed96549044eb1f658e810191e7067c019ec067a819b4006321305be85912c81aa0ed964090418fc064b96540904025949416ff00653200404c1bf81e1067a89e05e8a1419ba216dc19ac066b819aa47b479d95e63b045f831d4ca010b032d954b63b04006fd09d06004321204f2a3006542504017376a068b821a0175065b45f96816f0197d43200b071881bf02700065437040194c8c15ad5ab1701b70ba067801be23252e10610e7065e9695657ded9643907b658c241d96eb3b05691bb1ba803facd4107427a177629065a2552ccac1d95e32b042880081b3c001b3d4a75bd062ac0626066dc1a2c6281a127713073c73e7304683fa275068886b80258c9c113100b9421045108e818e3084e84e44cc1bb72db2681385f6002b819b4068a467a56ca3251c5c44c82b01fd95e562900b9213050062900066c81a272b72b30aa06ed06130144dde8c006899ea00194c841ed9632905e8313618e810cacf63ae5a810a50029819ac231062eb1f6596812fc0c7531804031d4d010a1006531306e58c4241963b21b0431cc4201061d97f361bacac100010c85817610668801d95001068b0e981a2a2a2 (cond (Nat.blt j 15) 0x7b65946410f506f8c1bb600feb5507fad48241ed95209050c9946c1066957e17d365394ac11ba22dc7d943a0509a50ed4ac10019f3067e765b952c1473635121773002d81a6d3b22641513819f3067841b65349061b8600c7434054a43071e82069801f47637002d09883067c41b6307a6303c19cbec1b81cd8c800b3069a8ebce2c19be00b95430419ef06d849140250c94152523f07762d073905891a4e07b2fd063dddc41c9ad419b000e4325041cb65b90ec107263106f7712f6002b88f0ae01a656341f50a100b943305194e2829bb650c24122f774067bdabb65b8cac1004ec37e63c1e000a913a06980e97fae552412366ae2c197d06df8c46409f90d0760029dab41a3e3a300b9545048d0ac041ed22794b432a046c75db4b047ec89c19e70028c8c41a3a00432130442e94f60075434049931d7652c1001fc8b41a3637b6a5009542704197306dd3b6594a414f5060ac2942999e5394bd2e550ca4110b9c036591412371f130c5908281001e41be5068c31f550e8137400ca752048944a13c50bcbb01d50c601954b62b07b6550a415c6676ed962090765bacac1431620b0418f90753108042a4006f1fd00ed965041be90ff064cc192900b6213055f418f50d8543807553acac100ed85504cc03e4b881bb4a54d62b040369d5410019c7d419fe006421304197b065e41921 0x41aaa5771722751f5006e41abf06da8f8139019c1cef37513d006e01abe06da4efd38c1988901ba306ed81cee069982b0dd04f001262b44430708d38bb6550241065004901c7f2b20ea6a057c2471030fd3200ee0065431041a2e7e3076667324012e92269001c7c1846a77271370c02590dc14b8402ac00ff071e8408ab46c030fa0ed0fb4b7069882949d801af27f375060e95983b3fae58e41003f0aa83895d19e01c771ad0d2d0be0d9c398288da1ef0afc2f55c15b8272207b2b827213c0ad1250a36f8003ec62a90689819fa66363f06c2fc06d06667d1fa7bd003e81ab1071d4510aa01cbf0a52263f6065075081a256621f906a943881b19f003660783641f857362b0a700d9625042a019a412b6e60018af060cc1f0798fcc1a3626b1ea003d81b29071c4a9069c1aad06ff486f06765724b07cd8cd854188c870ff0fec738047d14f54ed89c01d4c88136b1e700b962304db099c5cb1fad968117231bc00301aa42360bf001b230f006a9d388e27e67065bd95b1ba8025d50410a2071a8681bdc8affae4ca412200f70bc536534005432304d987803f0b850e45b003b6d84116c00feb6505ba4500b96210650ed8ac16eb4019a2d94e62b040006543507fad88241066914c5882c11be16e0038c9c51f598cc33032e53d6e9070f85d01a7a47ffeb9659041986ac03659541))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x400c55ee00193126d5ced459091ee50c42415ec0c1aa36e0277061881b25070be596d0ec100ba0fac19e200c754504c55082811a2005cc1ba713f068e2596e4ac142596e52c13ad33c26506fac0321d0412fe22106c9c1b68076ac1da91a30c7320804193173d77d6b7075f81a21174067ec1a7a00a94250419f8067d97f17f8b80321086010c5421807176a5281a74db2b047e4b93613acac11bfeda910907176a1281843a91b0717610e810c5321804eb41bb8186f418aa0058c1b752f106be81bf206efc1ba54ff3fb260740261504106e818063e80150c8413aa4c42350ad2b367966f068d81a26070dc6245d1cbddc5dbc19ed5efa85d92b0432194e011b806294013e074954063d91601af506e80fd93e81bba64bb07bc8a86f4dec1d90c6011c1c33761b96520907657acac100d9525050c5482c10678419e5076310805c985a85ac3fc013706d84b941aee446d803b6554106de0fb81cfd20e8d1222964b52b04b37206ec41ae84f12321e6068a81a2400b52130419ff67066e00db5260419bb2320d86438071f590e81d64eb2b046f8ed86fcdac1c7a36a1e0001bab141ae2073d818e70076436045b81ae506dc0f993a88ac1bbd24015084c1069a81a2266922c0f4079963b52b0488c19fb001ae206db4f8d39c8a01bba073c8637011fdc3fae594c2410758c1bf806f86e54c4241 (cond (Nat.blt j 18) 0x421b17393cae8006ae4019484c106ee41aa0001e0206cd5889880c9831a20050770b406dc0332506db01b6806d998b58acbf51c422e51e61a40630628c1c700019bc064062886a00075067c4196f062946b018f30020740b106db56a05f448819f0065b8406291ef83063c86ac00730b006db045a717c121065b437bd725009632304ed46a41800065ac1c4e06c9119c2d8006f9818c1c098c1b6906ea92074d41bfa06ec11b91b11a9198984cb01d6b3b37226f634bf8a98af0af8193028ac4810196006f5a600c54340439148c89c1abc943b21b041a81901a38065981a01b0006d9919c1c23075a01be506e9c5fc193f06ec4253552173b06406b98006d951981c220759c5f8193e06ec06f11a88f48fc1ba6feb9429041ab81b8062369c5d864a0418fe001bff075901c215ff0096431041ab51b82b33660648000698001cc84c106cdc01d4c9815fb001908dc1b7e06ec8193e0c18e2063905d01ba80b95ac5a00c8632804ad41b20001be9064f0025d0c413240c54328041af34f42f101f2320c290bb42817a7fae592412ed16e06bc4c6f03a1005fc1bb3074c81c7541d07a32d23006cd81b77064dc9cc736b5f71ac4a706e84e808b9b8daac1a6400b9625049e0aa818fc53637a3bb06aa524c51b176c7ac1a3068a98b2a1b64ac10689432190e01594063b8193260ce0314c4201 0x143f376063f0acc28c1bfa088c019b06760bf0ab0be0e6066e15a9637c27800193d065fc0150c4810ad06a901a6a071e001ff06ed81855ad84201dd8cec41b2a373065f41a23483e8baceb4ac173bc005410007b610424107394900c75360450b9066a88a8322f0a9b96420904dc51a0ed007e8060b87fc2c81aa201da41c41b6a77f368001baf6959113f973c06c8c1cbe071b0cec196e064c0ed14590c281225201a2f066959ac281ea42d0010c8541007d4031d44813b134fd5d90706eac3bd62e05600b23a206fb0031d4c815e7c5d963a040314c54166506d88014c40810f322107942d3b3142d0ea41cb60c76318046065e401c1ba5414e89fc1be6075c41c364aa4a84a627d3680769c1cb43623ef065b0192a73e73206be4184188e80190197c1f926433dc7da84a041b3e36e0aa0668ee50c82410a8c5d863a0433a80699d458c828106fb0197201eb5fec7b82841a71001b7f081c694a0341c71001d7a06df838892b308ecdd8d8fc7d01be90629cc33b06795be41923062d446671f61b72e606db80077dc1b7d0e120ac8290b8ca910886c42ac1abb062d001508481071bae590c2410818ae071ec1b81b71067e10a4de001e36ff0a106de82f852af009654104dc1fa8b84698bcd8b869488b657ad2c1963b42b041ae3001a7607d2c01d484c12452bd7266fa6f00075327041ab2)) (cond (Nat.blt j 20) 0x46b4b80ce3b67ed6c1fb543290401bfb650a41ed9fb4b058e50868106cf00081d63001c6306fc0ba84d03dc1ed6941c81d2f06c3c9991d4c241d273460754208052b4d069f81b637a077e3370d86538071f594e81d65eb4b04b8d2ecb911f41d7f47b2e5008d04078a41d22183f419c1b41d2a06fac4bca2611cf886c46d4036d08c147500d9427041abc06af899018201f9265001901a81d2706fa04b0723e103bc1ccbf41c14b46a10ec2ec21ae0678dad4ed0ec81b74001be712b188f418c2e91e43b81c8bf01bd4b069cb842c46c07f91dc1bbd008bc1881a01d2506f984a8523c965b42b043b11a94a81c0be81b55e8ef0afc014c84410ba125feb4209041a7206c1a91ef4a132b06cdddd0022a781901be206d5770e912637f42c066a5dbcef1312e0cd2ba56d62700db87205ad01a70066f01ab466e66c23c2380f30b7008a5c06f804901acbd439d5d41890a9112c46673506bb9db41b3437d0648cae82a8edc71419ed071ec8e29d7612c123b3a27f6060d89f81ab46b60ad0c197ec76d84b04f8c1c7b001a01bbd36947327f065e0022506ff419cde4196179099dd428832af601bbc1202f10e3571344a1189da41b30063fcad8298ecc8cd60ab6a53e20e156b7e9067b41da206ac5946027b43a37fa64d92b055b11c4006ee81955bdc42476706cb836108601543f4bb8380a125 (cond (Nat.blt j 21) 0x110321886015aa06ab81a7a067f018fc643b51b05499ccc69400a07aa4c1ba507283b6bed6c100ad9cb8b56e06a0710086523065976cac1067f1fe819fa5940ed9648071fb65a8132b00ed86204e4ada85db2b05306eec1cee06e525c74db3b059536cac1525074a81a6a00ab41d003b6610107b941e655645a80603ab2bf00c753504031d8d41068b9f99ef01878007531204ba41b7e201b6e06cecab81b37075fc18b700a9625041b3206cc018d2c403b6a541071bea1b6cac1073c01ca8060863eb2b041a6b061146c403b219811c006b064d41ebc078f14ed5fd72092341ce88ad81a277bf7b5061c41b7800b952504b06d9c1b2e06cc01d782af062c01e7f5dd49cc03b194e0116300ec864061976cac1ecfb98a05a1aa001941e36064bffb64c6412bb16507ad4af31d764ec14e222c07ad94cc22ad1c1b25001881eb36e22611e64f1324fed964907fb658a41ed9fb6b0578dbc41879fb64319041b333761ae069a06f418b468187c01d0648c1e2e52d571fed963907ee58ca41067e658ed46c127f47b068cae594c641edafb9b041c384c6dc0250c9c1092ac3fd3901b7a01600dc765041ce934bd8197f6bb2bf6ebedfb98a076bee6281fed9539040254c94153ba86db5b041b3d077941cb2074f929a18f6cac1c65db2b04a831fb61a810ec6548043fb1d201ecfda6a0402419f91e6 0x1072d81b357a71f12fa5e3003d81b2006bb01a6e065b150ed86c15a27a92b9003d01f6507b941f67066e82a8281bf81bc1aae07036cc75db3b055c8af019bd5e35bb5ff627064b41b41a6b4ff580194c9c10bafb65319041aefba653190594f6cac116d6e333400fb965041d284f6963db2b04036588c1edafb6b05dac1ceb073815e81faa5b6cac157b0086212054e1886810ca963805dec1df1075bd5ec1c01cbe0c852180723b65681c8ed65a065536cac1fed62090438d5bc019080c106feaa3590a81ed6fb4b0400be6e8066a18068d81f2f07cc419a4641a7868cd96b81ebb76e17ee54c641fb965290403ee5541761077a41be023f56a38fcc00ba76a6e4066914068c81f2b07cb419a0541a7458cc96a81eb74c1cf47701b423e56937c77a3f2438621a041d693020779c1a35793e95fc1ad4e41cb932b4ff002e02edda01be506f855581bbf065a01bbd3e706da3b5bed6c1641cb7072b13f6a136cac15620c1c2b075f65976d2c153357b535014e4681498476653e643db1b0559f23b59281072a40964db2b0590e54ac1575522002b802d4c94100db5200590ed4ac11b8c7db53a05cf0aa41ab6964d52b04192352e002a02adac8197293b621a0419ff07be01efa065b402e4c8c1069831db6cec12fd57507a888076cc1bb206eb8fb9fec0294c94172a0749b1f694e812273653bb))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1654db3b041bff06f96a176c6c10f70085210042a01e77093857f0285fb4016c07b881cfd073a41926a8d632a057db65becec1ed6fb3b056e17ec2981d60005a03077a96b96fd0f97a49dda5be281a3862e073c41ce5079c8b300167679071d01e75060077dc34c511ced6b48077a41b21008653105b005943f01abd28ad018b3005919d802d950c100b653305cd802e54dc15e2270965b32b05306be81e6a5525b70853218056d41ce8072f1896a364ca81ed9fb3b040077c84f03cc02e6084106d941a73066b402e58cc195b632a041e637b95e8066c41ce6a8db32a05cc000768500779c8b81dad076ac1c64062a418b10769c4a18955f4d0801360c18ea071a6a36d968106cfd0066a419e7181e3f004d2596d52c1262965b93b0402594cc1101e3ba8db52a055066e03fc1b70965db3b056997d5694012e0679819fe00b930306a176cec106db00077e9f856e81cb6073901df8a8db53a040071c01c7e077baa36d52810049c1c36077998e41c34105077b871885f30c1e31066e419f500b960304ca41b30062e99801c39004941c3407792a176d2c1636070c402550941077a8021950c10c854280403219501079daa576d2c10ca952804ae4193c2b1a8db42a06a3654a81065c81c35fed9549041b2500fb945058d16b81c2d073c418aec8ed96a0419400645765be5780019f9 0x1073e8007adc1ef6079887981e3007bc01aaa069e802e5414100b9101041c745002108401a84db1b041e7200984310419ad069e402e4c041070801ef900982010402e48041070d1206fa81caa0098211053c58c41e71078dca00b9527041ca21a91aa1c02619041064b403219141864db2b0419675ed073981f6e1ad56007b9c1b58bc1d62062cc1b10ac020c84011ad078baa0f6c6c11ae06eac6b5999fcc007898021950011a6168078ac3b42a81cb206a9419232e40ab0002d50941954b52b04ad83006c41d220a96ff06ef45068ac1a650b507aec01b000b6523041ebd00b9523041ab6065901860078101bba06ba002e540c106c00b9533041a60079ec183207ad98ec1d61068a1e981d40064944841e3ba8db64a040078f41fa8078ac1df9063fc1831421626075d003bf1a807d952f002e195c107aa41c69854b21b041dfc00db8240402e084c107ab81bfa20707e8cabc1e3807ae52e41d4aa402d480c107ac41901b3d401eba07aa654ec82c1241b20078901df2863b21b0418292a227d2a1006801f39060c01ea6965b52b044901af907ec41c6106fd41c3d965b21b04fbe596c82c10608c406bec1dff86db53a0618f486c10c9f00110f14c6c82c1318650a041bc1e7c010e194681543b21b041e2506e005d01a5a99300b653505331d9ea3659681623654b10b05952c82c1) (cond (Nat.blt j 25) 0x106fd81c6c00a96450402a590c106ef81a6a06cbbfb699241771170181a73066e41d7207af41967075bbb6bed2c1a96fb4b0617690a816ec0ed8538040075d41cb06243ef3f9001ffa22f0a1d01cbf633079a419e30799478aa1b6c6c11c1be400654210418c5f81d2a0bc07bb01ea30085421055218868117657e07caee5904241008641004007fcc1e7462c079898641f7e6761bb066f11a01be8078f98f01bee005432005367c12b00864300402d081c107ad4b1706c98c5d81d220b407b901ead0085321044f6a0f6cac13ec07c9cc6108281008841fbe06f9d4d5a881ec1f3800865320614ec82c1538420a061976d2c1071cc5a07c5ee43b1d4e01007ec19b30f507ca41ee20764208059fc02d08041074f01c6f065dc197d078cc1ea163f146883f44eaa3650a81133074c43fc7d44e825ad1210018a76661296ab134077b80076841dbb07b8ca007d41e61066b41eff00a8625041ab806ab01aaa06a984b002e581412c1cf041400b9401041bfc072881c32070903b2a1b6d2c10a500876410428c1e78064f05066980219080107ad2a136cec106b8098d9ac18a666d075e41db307aeea36d0e8100025909417bb678074c81d3807ac0188007be87a81fb507c8cc07bd01a7e18d071801a7c00b9601041bf3117b4197d0788c5f04841ce6064c41e3f00a8525042d002148481 (cond (Nat.blt j 26) 0x7ee50c241073e09cf1b6a5281003b6192010ed8658041a34068c01fb40ed65280440065434041baa65da94a041cf1001bf606fe0287f07da5c9c1ba6014dd4ec1fa337d06fdc1c7363a00286b2a007199a901eb6064c0187407ae98fc1e3f06ea8c070b82d81c2853e964b42b07ee590a41070a1bb41c380708018dcc81e7e079d56075801cf4069d14c5b0760065413041f7d0b071bc8de43061466318640a04607e802c0027b064ac1f2316717812a653b21b043215060123a06abc214c42011b4431b20b06576d0e81009d41eab63406dfdaa41869064941a29006542304807bf051019a6653b42b044fdeb41e731ae601b6bfb9640904027107a9da941bf306bfc1daa0739c5e09581e71009c01aae6640854218058e03214c60106fc1f9800a0e09b41a214ad67107a9c1c2d07a8da8418fd070cd4e190a81067c01daf63566006fb90d5f801f03218c601079ad0a90fb942090400a0d01fac07ad49a418f9078a01aa9064b4032e4d810cb3218041c21079f59ed9ac1ea1070b4036a18c1076601dc28a786db20a06592c82c14f70086400041b2f07dd81f6d076064b459c210c860100b9203041aef6b6069fdb982190c6011b12e90ed9658043b88ec1ee7a8d943a054e19068107d850981aff001e6523c079c97ec02ea59c100ba6470418eaba653290419ed47906ffc88836a59601 0x10054210041ae900be8292907da81c3e066c819a607f8c1a81c600818c500be41aad0c86528041c3a7e47f0fb9653904b8002f6065d02078ac1bf207cb0b074e0afc2fc00a4901f65070e41a7d72e0c1f6307cadf841e64571219524cac17a1001f7107bf0bcc1a7b72c066ac1b3307ef01901e76065c53070c542818f922e1c57a006a8c1f69068b41e7000fb9350419cafe1768ca810ed85480402ef062fdd7219281070e997e62b700bb53801beb077abee58c241074b836a58a012b400ba81c22074a81ca400b6303046a969c1be7062f418b9776069e4e07cfc18230688c890007d98ba0196607ec4807080972e7b640407fec18a4775069e01f3e0085402046cc6f01d2707285952cc2c11a7062e8007decb940260c8410c1a200084326041c7d0f6001f602e2065801fab00b9631041bf9241b210087531040210848107fa4688547776c008543104021508c10f007ccc1c771a917e654b32b0418b000aec18ab579071d41e3821cdc5fde85d7299281001e20078981f7e13000ae01a6e0ac0c8642805a9de8c1c23fb9643905ba9eb81df927f07ad9bf03886e82fc1b60fed9439041cf5964db3b05cc1de9ac8007af01ead2b300dc867041f7b00b9431041bf706bc402ea4dc1078cc0250c8c1061b41bfd0608c2fc3190ca0107ab8406eb88b61b68ca8106797b6becec1078a402ab))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x10a3fc4a1b9c2c81ca8062d85c828f707df1d99006c3303c021908c1201aef073ec1eea2360a0e41fb75c713f658321a040210c841548321a04329946016f60a0fee9950e4100292633b0a5a828f8864b32b041cf4865db3b0419b76be06b9c1ee2071ddcf418cc9819e50a9071fc18ad0a3b81971065cc1f6d6270c1d2b69bc83b1d5201072b8cb01fb2001ce56787aa0ec643804ca9ea0cb43fb1d601001f7e3340a3fc1c720a58cc0678019b26b90a4071e85901f6e73878c88c8428f100b8655045e5d9c1d7b0b20679c19ed4eb22d2300a184282b06af41ab107af01e766ec7b86fa3a0062a4918292607d95bfc283107dc47ecfda7a049f43fb1960107f871bb61281843db2b0400659818ea27912c658421a05460c82810a1a4032b077b41da11ae851b20b04286700ca419a7066d41d7107de419e17f76ae079071bc20726f90a0dc1c2d22306b84007e98ca05066981f787f61ef071802937071b01a4b0a0d81abc0db652804021948810065420058e81fe41721fa06eb41d65001fa2324066881f747f26a9066f01941ead53e66e27f078841cbe1f9a86db3b041f790863218055e040d2e99bd9d4194193a1350a089060c828106f843fc3841d77001c74063c1ae5dd400f506c8cac94f01de100bf8197c07db9fb07941c36066066d81aaa06a9976a873700c752404031d5181 (cond (Nat.blt j 29) 0x40150c5810ab072ac19670fc077cc1ee836e0da94280400a08428753a300875110429b1073982876008651104287d3c1fa100feda5043842878fea8539075faa1a81508075e828bb3e7067801fee0086535041d6307c99b9dddc010c8501073b030fc06df81b76079881e3436575da93a04037a07c8c1e26fb93209041e215f136276da93a040377141f770688c1d670758c01d50d8175da94a04192133efb9432904007fc56a8dcc1d390b448186107eb431ef0a6a81e35077a47c16c04cc287d06dc41ab30a2c01cad070c4036d49010a1a91dc99c28a0074b0bd81aac001fef37140183f07eac1db90b20828690678c19b32642662fa072ac287b076c4bd4988287f06fe403703c183e0a0ac1e6f072b3b6be62c10618403b69d0107ea81fa8067e81cac076d8297d183b41a22526141bae7273380c5b019a6066a01fa0060f8286c07eb031d886017ab078841b6b0a3ac1a3b063d5d881e3332807ac01bb733a75cd0ae1e07ff5f00d06ee828a90ed75180418018f73b800da81ef50a0dc19720ba07bcc1cb006bd09902878001841af7081ef407bc82836065c400a2f81801af6a93db2b047073d46060d41fa1060c41d63005321004021485012ee07eec2163065f41f77060d41fbf6a6072ec1d376fe00518721bf42866654a93b04007f801f6b0a4b4d89a0678019ee0728028c2971 0x1010ebfb6a5a41010e3fb6a5641010dbfb699641010d3fb659641010cbfb6a5241010c01d3a010bc1d3f010bbfb6a4e41010b01d64010affb698e41010a41d63010a01d6e0109ffb6a4a41010941d7d01090f940423075f40422fed95290404200768803ff076e403fefed93290403fb56700fec1e2100fe81e2400fe41e2b00fe01e3800fdc1e6d00fd81ea6001fee06e001ffc00dba660400a4d4032e5981001ff91b6001fe900dc86304007fdc02ea1941001ff500ba8550400a6d1fb400a0d07e400a0c52f800a0c8021d5041001fed135001fec00ba9330400a0fc021d8c4100283b00985310400a1cc0261884100287200876210400a2a87f400a2a5300985110429e66c1bb306ed40254844106c0a3cc28e4060079a01b600a0b0e06ee8150c82010a2dc1d2b00ed018829e3073e070a091807ed02934069801cf2075e81db0077f0e84df46201ff012d302a231402a4c941079f41baf06ed41bb10690a3c1d3fc064320804c50c8281074844c400a5ec1fa93b0782930073b8df403b61d0107fac1faf3782029be073cc036a188100ed86404286807ab1ec41cef65da93a0460ed6518041fbd06ea5fb01e757ddb6a4a81001fa200dca9105607ea01a26078d01e303d175ca93a05cb1c8c1fb9061dc03a60a6d41cea07fd9407e981a32076881dee0a1f8406cd01b301250a2d01a60)) (cond (Nat.blt j 31) 0x17620aa9029af1650a3941caf07ddc1baf061ed7068dd0061e000a5ac1faf0a3b05983b5d4a01072ac1f7506df41ba71630a385d80007bd8222d383ec1abc1381360fa00d0fa0aaf01df10a3f44ec1e3b16d203665181baf07dcc1ca90093213045881865136004e42aba077bc3e0b1828fb079c41ea7077fc0150c4c10ed7548041ab71310a0c9fcc8a41f6f072ac00a390296307e9c1a6475da84a0428b913d7380728c4ec1f6d06dd400a5841fa50a3d82a217370a690292013a7e7072901dfc079e01f6c060fc1ba40a0c4282b302973069f0006cc4546f0f20aad01de90a5801fa40a3d42f41de70b11802a50d410fe65ca93a0428b50a2dc18e41fb0a68428fd137072841df907db41f690fa06e8428bf242061a81e317e4079d4183c0a0b828280a5c01a79001fe907f842967067b000ee0aac01de50a4f01fa00a3c44bc1b2d07ba41c27070bc1c2b1352200a6bdcc98e41da70a2cc1a371f8002f82e02aaf0ed1aa0a50ee07da81c7e0a5f35fae5a810e8011f919c047d46a011f01936011efb7ee9e81011e7b7ee5e81011dfb7ee1e81011d4eac0474436011cfb63edac1011c7b6be5ac1011bfb5fe5ac1011b7b7ee9a81011afb7ee5a81011a4fac04684610119cec40466edaf95b040464065800463edaf65b040461edfba5a04043fedfa85a04043d066a4043c1b1010ec1a37 (cond (Nat.blt j 32) 0x106da8806be85d86145d0287546713813b7ad0ee079801e3a4429340819b806bc12c87ac00a495d9c3219060174c863a041ea9060f4183b060f0006dd0406bd88e03847dd80a4885d828e8074a07bc286506a981e36068f01c2023f467077a000c5c41af50abd85d428e75c7bc292107ab42ab8081c6f1ee064801efd076fc00a4982ab716e060c11844c9e9c1fac0e8078e91c01ce6060cdce9e8005428ff0f90abd05cc28e51ed06d8c1b7135bfd2bd588f10292117b741ce1078e41ab507eac1be106ef4182f5a0062bc1d270a3dc1b23066c419b5069b41a6907ef81fe05790648c1d428780a0d0187e061bc1eb574da62a043b5d0e0100a1700a9882a6b06d801ea807af82a3d00ed974040371d4c10e30ab8c707e981cbc5435d442015245b45280a6d41aeb167fb93109040258c4c10829bb52752c079fc0066b10e12881d8c8201002a3506ce026f40d5d419aa002ae81670a2e491e10a3cc1c611e00c1eef076c402028f206ed03f85b02a7b0a8cc2ae71660a2e078028f006cd81b646f24a2060894d55cc1fb3062881af606bf035d486010a4941973069069d41a3b0f756b061071e5d00d763404286900fb865042824a75b93b0435cc860107ea0183d0a4ac1f3da74b62b041e260fe0a5901ea2004fc28b106cf42ae0077d4296c07ec03f9147b3518c2d02ab4144082a2c3bf 0x14670a6881c660a2a403ed8d410f00b923b23c0028bd0a2ec1bac06dc829a0069881b742bd001ce50a0e01e250a7a01f6b0738c28ba06dcc1b710c85328041a6000c005432205ba5cb88e48e019f2001d65072cc3101bad079cc1f79009532304293e0a7cc1f6e072b8a8c2a32078a800a3a828e80a3b829b742d0a7c81bb10a4f41f3906dec1dfd5b7072f419fb06de40181cb00758829eb073800190c801065f89c435d8ca010abfc1e2e76da94a043e018b607db41a73077fc1e2547e0a8b41ca90a4e49b41c3727a0a1f028c8b800c29a80020aca00078e81ba81aa0a3f01b02936442809dc222326a001ac1e39401fc9d86a428fb07e0a4d41ba70c4079a61b6a5281063d01ee6001a41e37381f49d02aba1a70a9e45ac28f907c06ddc2b680a2b028a2171072fc1b2706b001bb01310ac9c69828f806822006dd9cc95d41e36341f09cc2ab90a9e05a81ec293231dd0f262281eba07ad81eb82e10da964805d7218e810a1942928064bc1937061c4031d8d01061fc182c07dfc5079a47d85875fee5a8107b905f83f5d4601441cef74da92a041fbc005fc2a71078bc60751630a3c41d01a4183e75da92a04183e07ee807c1b6d7290ddac1e2d101cc9a82ab017d0a3bc1c87b8186300643230459818a7061801e6206184017b0a3b4207006dac19e50708c1eab0ef1ec06bc40702926)))) (cond (Nat.blt j 39) (cond (Nat.blt j 36) (cond (Nat.blt j 34) 0x1061f402a5944107b8c1aa907dd42a2e0a7ec4c82aa20a9d4287000a5425041fe00738044ba0a1ac3faa5bed6c106be420ea631185001e780a8ac1f72078e028b9073e81b300029f306ebc182206cbc1cf906fd41e37a64b53b041af262e071b828674a80fa0e684da52a043b610e010040a3f81bef081cf9241e3507db400622428e70d1a028f900532130429e30a1a8ed41b7b0a3d828f006ead7c41a350018428e70a8a470a3841b320a3942b610aeb45a02a2b073e1d901b6c7ac069b1506df829fb0a6c8286b0a9a850a3bc1b3e063841861068a17c01b7a0a6b02976681bea658432a0418e207fdc1af16fe07ac43b595201066c03ba996e4ec1001cf20da9638041bb9078c41f6b06fa41b270a48018b6001d76482141be8065997cc28fb068b81bac07da81cf0078c00201d750a3d028ee06f943073bc02a58d01078a81f6200f0a68c1ba35b806e8579c1a2b002927381d720a3ec5077e02ba507fa81cf0009431304b07a9429fa2a112a0a6845b828b413d0a8801ced079d4523927a201ceb0deb50c97941f75078b41e2f46c066f81ce123e0a69c19a0071ac28ae0f6a96fb3b049802d498400a49036a4ca01075b81cea077d02ba107f980254c4c1101ce700a96310448829f526c0a7ec80a5f01e7023407a805805a428af13e067e01a2407aa01b201f11098019b9069a01cbc (cond (Nat.blt j 35) 0x17fd481f63069f4d382a2d0af0689029bf0890a3d028e833a06d8c00a90a80a6f8199ff1107d88db41a230a8e10069f0c342a2c3a5f965329041a3f068902b6b068cc2b41f3933076607cb598190e486c10a1b1536a4a810ed54380458058a952e4ac1a8fb96a04286400284289f7f5281f3b069d429b707cf4ccc2a31245182a2537e1a9068a99a830a19c1da77e375ca94a04abcdb41f2600281d067e869d4f2a4a816650a7f99a000a8b51e0c47a001f41f1a067dc1f3c7f0141f36361069c01f2a06ce828bb065859957b05e42aa606bc003214c8132a0a7ed9941ff766263c0a1859e194e486c1075f99c029f807bd0007a0795dfb4207ccccf81a6d067d0192a073dd9bc29f707aac00795819f30a7d0c06da0bd41da4074a840a3b4019084410a3801d2b005432704286f06ce01cbe06aa829fa141b3a001d93067c092f206d841b6506fc41a200a59819fe0fd950ca4107d904b829e61a6061c01b2463c1000744419ee1cbc01b3f0708590708dcc81eff06a9c32150e01072d81f204ff07f9829f60a0e1cd81d78737001c8506d841bfd3c1bed067f170a7b419ec0a58819fe07d841ab30a78c1f31081cbb0a1a9acc1fe5061fc5a4182f06a9db88c80017d0a7f03210c601071c4187d0a180286447e0f784da62a043b8b001b8b06fa419f80a7a45e93067a0293e079f402a59541 0x106ae01a3f1ec0a8e8183c068841fa80a8a02ae6282aee07cf82a30141af0081fb2069bc8449077a828aa0039038c40a8cc284183706c07df41ab7060ec90abb558c1f3f541f330aef13069901a3e064d5aec1fb3543921b042a340a2a01fa2072fa176a4a810a28ceb458400e007e060d01a41f7a06ad01838182aea07ce82a3e0a0e01df8481f300aee50069843064c9ae1de5af116bd00a9525041de30a29400bf0be07c060c819c1f7806ac81836102ae807ce02a2a0a8f01a3907e882ae00a8d019fb0a8887981c6207eb1ba81a696bb74c653a041de165ca92a0428a2002ec1e4182f06407dd42a31067e029ff06abc1833341f2b0aed0b068f0384207ddc1afb07d843bc28e4674069994a400ba0bb0a3942a751ec0a2fc1e01a35008532504182d06207dcc2a2f067d829fd3078836d95201281f280aec48068e41aaa0a8d82a24074a819200a38428bf00a9521041ae300b9657041aac64da92a05d3214e81068fc1fa20688c3b590e01163165a64b92b042874002c82c41bc1a2c0dc06095a07dac2dc1aa50a3f029266b90a4901eb10a488bdc2a210da9548041b7a0a2e41ff2424002c02bc1b41823601f6900da964041aa2068a42a3e5924c2a690a8c828b90aae0607dc81f620aac036994e01076cc287365da92a04e0ed6538059d028ea126a65b94b044e800aa0a90a8e51067)) (cond (Nat.blt j 37) 0x10a8d41ffd0a1bc1f717be07c841bb10aca419a20769429a4003fce060881a79076e01f3007da0d082a7a0a9a02a3006b9829ad6ae32d364070e029690a68c1aa732701507d9c29a40ab9002e14c41076d9acc8065dc02d50c41063b47c01dab3601829f71be17a082a6d074fc1c7906a90cac000b96270402d94941070f81cf485a963a047a0ca01b2d07bbd4b800a5f42abf06fe81cbc0a5ecff81da24290a9a01b24001f3f07e9c1be106e9cc8e592d0ec100b94270429ef1e84f33fb00a07cf029790aaec28b4078f81e74079b05c47d47dc7d829ee4e3068d01abc06fd82aad0a99029772e9075f8cdcfe8cd92c41a7b33401ff029aa075fdff41fb50e8008532304287a07ec01d64074e01a7b0064327042a2507cfc2a61071ac1f750c2bbc082a3306bfc1abb5a2063841e77060c07d53fc0181c6a120070801c2606ad819345b0079d85b47d029ea3e800507ec42a23006532505995fe01a21064d430a7f96ba58ee4ac10a3905a8ba429e70020e90eb07eb82a200699c1901ab406a8829e61690a2b01cb618516c003a43a83a029c1a64060f41c81fa306af5c3ae6c1f3907419ce01f3b062ec1927f96543904197b7f096532090429fd0ae881a72069fc1f310a3e07dc3e4aa02a2b067ac1829067f01b828ad0f40ed7538045a85a028a8a75b92b0400e50e40a2060e01b41f7e (cond (Nat.blt j 38) 0x106dd94ec02150d010a5b94f01def06c9c19310132a20ad901d7c233077e0186940506698a942af71002594c415206290095317048b44c44a01bb006dc880a5ac192e077b00073077c41cb756606b98296a0a5a158429e41f4077cc4c1a06dc46e88f82a3707aad4a0007206194f313c540aae09f82b60075e08bc1df40ad901e7237f101df0072d819b006b941c261ab5600a79c29e3066d40254c98112e654b63b041b6406db974f91b70a8d0006f0ad8494ee27b0acf41d7522c077c53e88a06332061cc6a0024c844112b36912206db01baa08543180402d95141fb65439049a819254e10a5f15881b6d06af06c8dd02a2f4e4013d488c2ab60a78658eccac106798fb040085435040282a6106bdc2d94b0ef8006622c5f01ad0a8a93d90f42b3d0aca8d90021504814b6004b44b01901837382ab04e30aaa8506a9c18a006adc1841cae072a00258c9416a40828ed07acc6a88c42a2753b06bd52d81aa80254ee4ac1074941b35560001801833292fc02190d410aa9402194cc10778029ad52c0085326041dbd0fa06cc5488187106bb4dc47e81b7908543280418f6076d0da440a4cc1efc06ce889c1e70963b60b04e076e429ff0a6b068ae57d8ec101906cec1b2d0a6a02aea078e50dd6d02b270a38c1e6d07a8c68089089829fda8db63a052b93952c40120076e4f069e81823082a6b 0x6d90c4241062f03065b01dc1a2f1701eb0a9d9106af0017a0a0f41dff06bd07a800b00b1941b640aaf01b60142ae4008654504ef4e981b610a78819f20a9cc1b20654b93b047d4dfcbe879c19331a8005d930adfc1a98079ec18b70b188ae42b7b076cc9a81e2f06280407ec402595141066909fc1b3c06d8032d946010aadc1e6d0aaa41fbd3b83a20a6f81afc37c1e406bb81afe1a50a3f400adf0ad82b78076c099c1e2c2a60aa902aa827f07ef0edc02e994c12c2a6d0eda6580420ab881cb6538261005c05bc1e75060d018b12b30add42b73079bc61e000b9321041ae9063881a2342936b26c07f0a0a81cec066f51f418b30ada80218c481418630a042b6c963b20b051949c4007a981df65293ac067941af3073a0eb94b48ec01693b0070d419e40739c19ea37a62b1a807d8c18bd0093215041af1077d0016807f078842b712ab0adb41da523c27b0a9f41fb13ac0a9e41e6d062a4798dd4eb819e2079cc20aae41e670739419b6067a0ddd8a419b52eb06bc01df3001f859c8d47942826072901cac075320804ba48da16a4ca8106de95ec007b606079a4296e2fa0abf81ca92340a7c01df90829740a5c81f3b0a9d54acdd02a3f1e20172a60ada01da0237143077f0a80aa4712e0a5b42afd077c8186a0096543054f54dc1faf0a8f41f631370a2c400a5ac2afb072988c41bb4))) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x106cf01b3f2320a5d41da113113026f006cd20a9dc1b2d0a28018bd09f139067c01b2f12d063d01b7a061c4f8401b20e9442a7606cb0d0a1f418bc0ab8d0b8c06fcc80aab49d08c18fc62e30a1c616a592810819b313d066b02a2526a07181de05841dfa07ae062a9065b8182106fa90fc0074fc4f81bbbb95f64b07ee550a410a7c90ec01ad0a9c4ea41b270acc02afe07ac81df40a1f01871fb9620904186a061bc01ab282a6f0aaf0e9c2bae06c9420acb82afc07ac01df20a1e8186f7f5061a4a8910a5893f42b36004242a6e0aaece98bb42baf0aeb4557106edca849d9fd01c6d077cc2b350709dfd41ebd0c1d39543b62b044d55f4984027f060a818675ae4355a70a7b099c00be1a7182a6b0aae0e8c1b2142300643250418b007206ccbed94ca410a7b41d340618d6cc1b2d2c1eac643b21b0488818680acbc29610a9fc1ea9a8d964a056f02b2622b06e80197c06cb81b2c006882e418ac078ec1d8b942ba7076fc9d8190afdf0aeacd52b242ab72b107facf9870aacc02e594010c7c41afb0a181193ee54ca410abc47f82a7b411005fc2d82ab0078e02ba82e20ae901dbc27307fa0f8c1ea40618caf01eba3b10a8aea576cec1071fc1e3300a9650056cc1b2306b9c1c78642aee507ec2a7834e005f01e35642ba50702bf0ae841db92700629830aac41fe53e0781ea1061807068 (cond (Nat.blt j 41) 0x13700aaa61aa4ca8107a941af743e43507f9c3618860100b075ddcf01af90658cadc532d0afbd6d8346607fe41b6606ce42beb07bbc2b6d097a5788c811dc2ce20a8d01f674eb00bb0b941f646ef0afc801e832b0afb41b6208bacaf01f67078956b02aa42a90079c1b610aec48075d1ce56f13b42bf006bc81b93c82afc0079851c1d7373807cfcba4206d813b01e7f06bc4de13c42afb003f06075c9cdc407cf8ba16e82bee06cb81f6c2ea0a6981af446106d841b340adb024e60a8bdbf81b6d47207fc96f49902b684e0002b6b0af942cbc2f8071e4be81c3362a5bc7b90ad9c1e3d538421a042a21003075bdde2592e4ac107698c811a42b774e80018ea7db384067f428af067881b6c0abc42b31082abb5a706fb4b893c81f2b0769400f67818e934306dac1c20067842a33067f02af00a69150ea4ac116a23c2770a5fc1c6d7747a50789c5b801bd0f40a2a82b280aa841b37601d6c202b26072a0025951c1082ab723a18d0020768044e24ed16906f980061e01d6907c941f612bc2bf3fd66806d897cc20acad68419b3564581b6326206d941bb700fe01dfc5ff0a6c42b645fc01db81d7d077ed2fc00ee0ac809e48d470a5e02b3a76d077f801b60ed0a9e81b300a28c2b212e54791e45e0450c82a2006c9be590ca410eb0a7941b7c06de81b7e06db01ae93e300ca654042aaf 0x55d4c98040d281c39142bec0a9b81bac0aeddac040ad841bf56ef574076f4c957c57f42c35438521a04fa01823067a1490c61482810b0a401cf2282802e594410a485a9c2bf20b0c42a305ed6f332157b57006fc40347282bb033c0f7008654204292507eec18b40a6ec0214c4c13b74e0070d019e2008321404ca42b674fd074ec0241cf20080addc01c2bb00060af880142bfc0040b0b800c2cf70020b3e000c2be5086007e4c0c2af506f8c2b77082be45ff065b41e770ae841be50ac9c2bfb0b0b02b2f0a2b5b06ab01be117d0a8e01abf06af81ba22f6072c57c82b7d07ec584b56602ff007e4b082af406f882b2e681da676b0a2f01da206dcceac012f1f864a06efdec02b2906aa89d8b8851ee0ce8020a2ec1aa8182b2d0a8d92a92a4287d06b9c18b2062f0012e1f61025fc065a89d4906ef82bf87ec0a0a028aa0add01e7406af12a429b87b707be9fcc05c806ef5eb81bbb0aed01ca9071fc1caf0acac28b90a2a41b7100c6532045a85ac2b742a4071e89bdef4012b1f42be272181bbb0adbd506a982bbe06db818f70aa89e8c20aad84069b81ca5001d7c86a943a042b27007c42b01b6b0c1bb8481aa3069cd18ee53ecec137307fac1ff10a9a19a82bf90788c1e750ac9401261ef401d7c06bf860aba89b4af51e7ee59524132146a0ac8c1b680a907f8c1ea3069bae5bd0ec1)) (cond (Nat.blt j 43) 0x157a5b0082c7107facdb18b18e17f0026706806b06506a067069082bb65b206f9c1efe066c81be10abac1ef00aec81c300600b0c57c0df02bb80a9dd88d1e57bc006426606906606806c389066fc18ed00b654204ce58e82c6e1d884d8820b0bc1bbf5ed3f70aed8180006606806a065064067062063069181a74954b20b04da018fb00954230540096427042a390aacc1be14bf244063a0cd58d82c6a066e8cb851a52d08681381bbc0abd82c61631061ac28bb6bf6f52bf6e453872f190902ba366801f781948fc184700954330418e53326330b19c025504c100b9415041c230709c19b30adfcfb9aec1bb65340a3fc2c3d081c696e0067accf406c2bbe0aeb01f600a4a802e4844106f9029f7075c54cc07c8e42be2102c3a08b06da01c20066c0fac28fc06ecc0716788e030b0e428733620cb6548057c4ca81f68072d02bf70a9e41bb736c0ae9835fc0aea019a20b1801f6e5ec06ff819ae0a3e81ebc06ec42abb001cb31c2d680cdac02e550010ae98a01a4d4142d260095435045063858a08881b6207180014c85817390093214041bfc0aed02ba20a6e81a760add02920067b41d6200f5830ae84d94a0096540042b3c06cf81bfa00c48f072ac2bee0a9c01bae0aee41c3b1c18bc00b95470420a7a8cc81965065e53a01f34076b81824067a81db05b007fa82b780b0b01bf65ff (cond (Nat.blt j 44) 0x449bee54c2410b1b81bfe0a28d2a42b28070901c6b07cb419fb0afbc28e30030a136b0051b93660041b872e0031b73750021b62fd0020ade4060ec82bec0afb96542c7e4dc843768062a254f6cac10aa90e0b2942c276fb072078b41a39001e41fc1f02849e963b00afb116ff0afa97981bfb0744978cdd027676fa5ee0b2902aa3001ec6c41f81e0d0b6e0e810542be95e506fe81cd15e2373070856b13482baf66b06eec1be7282ca3438652a06a3594a810aa802a780b08d9e2e5bed6c132c00da84505af0caa90f6cac16e06bd6f607ea03290c601d96fb5b0650f6cac1072f4006f270071077c8c3a60af8876f520a242be00096523042aa0061a17b019bd06fac1c3136a16a36552810b1b82bfa066065068b0006f06c26d06e072077bc93a30aefc46f21c2bbd5b906fb819c55b600b532104d985061b57ac19fd0b1d81fa406fdc18656ec5e95f2061901a2a06ef4191bb82c6c367a8d953a04006f06c069071182bba5b606fac19025b33641030b1b02a285bf066dc1dec001ac1c09a41b81a83082c6b4850aee56d41fa306cbc1bea37f0aeec1c31070cc19e10af9c2bb507adc2a720b1cdba429e16ee0a89c19a2066d81f6d077b41866061841865001bc19c292c06f9419e0070c0006c2680690680660c2bb75b306fa0184df42bb90b0c81eff06f8819b30abb01ef10aecc1c31 0x1002101dc2ab60042c1d54ea48681004381b3700465074ca53a04008e078800088071e0006e281c03c515970ed06f3c29bc130f9543290429b91c2c3d0b0e41ce13a20638c1c3a72222a0abc02aad64da52a048e48e0de80082ceb0020a10022e80718804831c3b42b6d0adf42b6b0ad9c2caf0b2c41df2076e0aa8aa4dd800c3a900e60680a6d429b30b0dc18bd07b848902aa70021c1f6e0020b0bc010f074880142c250050e7070c80143981a370050e3070fc0142f41ca90040728800c1ca30050bc0acb40182e01aea005073880101ce30030b0980082c37002ec2e570b52b4442071f01a2c102c320b0818a01e387672818ac0a9d818b007ee018b1002c924d6401e3507dadbd3ee5942412c2ce90a2894c4807580187a242c3e07ca01c3d0ad8c28a4281f68002c9355150e86a953a07ee550e4186a954a041e3007d9802a194c1865a92b0429b83730b38fee5482411c41a12a54a810b0d81f20070d42b3b0a1f2e5bd4ec107cfc00ad2c2a81f3a070a6e5bd52c10abd00182876068c4186e074c800b0842bef071b41835060f82b346f3070c000ab0a90a31c298a9419f0))))))

theorem ok : empty (outer blk 45 700 46 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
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
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v1930]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x429d94201004f42a1d02010049c1d950201004e42a1cc2010048c1d94c201004d42a1c8201003fc1d948201004c42a1c4201002ac03fb6d41002a403fb6cc10021800a62803b72d0100800edca40400e400dcb930403c0372a44100000013c100edc840400fe00dca8504008a003ec1ec032ea081002e0036e608100600ea984040103d4032a61010000000fc100ba98404007000cba720400ef00ea8740400ed00ba8700400ae00b98750400ac00b98730400aa0e700a987104006100edb65040240366184100700b98650404402e5d94100f00b976104006307e00987650405403b6d541001d4036e550100500b98550401802e5d441001a81d00261d541002200067071009875304007800a765404007600a76500400740097654040000007f0403b6d14100000017c100cba420400a000a874404007e00a874204010021d91c100000003c1008764504040021d51410018401d9518101f00765440407401d95081001bc02a1cd01001b402a1cc8100e009873304000000af04021d4d410120076536040000008f04036e49010018402a1c88100000007c100987250402001d9488101a00a87120401001d945810000000bc10076512040400148414100e0052101040300108414100a0042103040200108404100600321050401000c840c10000002fc1003210104000000df04000033c1 (cond (Nat.blt j 2) 0x40274f642109040272b642109040270964210904026ef54210904026cd54210904026ab5421090402686542109040266fb32109040264eb32109040262cb32109040260f93210904023eb93210904023cf63210904023ad632109040238b6321090402369632109040234f532109040232b532109040230653210904022ef43210904022cb43210904022a9432109040228643210904022654321090401270fedca80401250edc9880401230fedc780401210edca780400ff0edc8780401fd0fea8780401fb0eda8780400f90edca680400f70edca580400f50edc6580400e90cb96580401bd0ed76580401bb0ea76580400ed0fedc480400eb0edca480400e90edc8480400bd0cb98480400e50edc7480401a10db97480400b70cb97480401bf0ea87480400bd0edc6480400b10cb96480400af0cb95480401a30b765480401a10a765480400a90cb98380401b10ea87380400a50cb95380401790a765380400ab0edc4380401670db943804007d0cb94380401a50a8743804016f07654380400770cb98280400750cb97280400730cb95280401670b765280401650a765280401770a8742804016107654280401730a8732804013d076532804016f0ea87180401390a7651804016b0a8741804013507654180401670a8731804013107653180401630a8721804012d076521804012b 0x6ea590a4100bbee6190a4100cbcdaa61d90a4100bd6e6150a4100cf0d9a61d50a4100b9e61950a4100beffb6cca4100d82e61cca4100b86e618ca4100ba6e614ca4100cc0cea61d4ca4100ce261d0ca4100ae66190ca4100bb7fb6d864100baffb6d464100c98cc2e61d464100cbae61d064100cb2e61cc64100b8ffb6d824100b87fb6d424100bf0c9ae61d424100af7b6d9424100a96e619424100ae7fb6d024100bfae61d024100b84bf261d9024100a9ee615024100bb8be261d5024100abffb6cc24100bd2e61cc241008ceea58c2410089372d4c241009eee614c24100b88bb261d4c24100a8ffb6c824100ba2e61c8241007eb72d88241009f7b6d48241009bee614824100ad8b8261d48241007cb72d08241007c372cc8241007eeea4c8241009c7fb6c424100ab0ada61d4424100bbbfb48424100bb3fac8424100ba89a7b6c8424100ba37248424100b9bee48424100b92e608424100b8ae9c8424100b82e5c8424100af8a9261c8424100af3f588424100aebed88424100ae2e588424100adbf548424100ad3b548424100acb7148424100ac3ed48424100abbad48424100ab2e548424100aa87f66148424100aa09921d48424100a9bd948424100a931948424100a8ad948424100a8259484241009fbed084241009f3ad084241009ebe5084241009e2e5084241009da61084241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x40478875b21b0404764a0875961b04047447e875921b04047c874921b04047a873921b040478879541a040476879521a04046a758421a04047b437651a040479427651a040477327651a040462875b60b0404a4921b60b0404a2721b60b0404a0521b60b04047e421b60b04047c321b60b04047a621b50b040478421b50b040476321b50b040474621b40b040472521b40b040470621b30b04046e521b30b04046c921b20b040430873960b040468721960b040466521960b040464421750b040462321750b040460421730b04043e321720b04042b417650a040429317650a040427438217650a040436217540a040434217630a040432217530a040430217430a04042e421650b04042c321650b04042a521640b040428521630b040426321540b040424421530b040422215430a040420215420a04037dfedb76904037bfedb7590403b63e0fb987590403b43beeb98759040375fedb659040373fedb64904037d3b8b98764904036ffedb5490403aa3b4b987549040335b986549040369fedb6390403733aeb987639040365fedb5390403a03aab98753904032bb98653904033ffedb4390403a4b98743904032fb9854390403763a09875439040337fedb629040335fedb52904032afb9752904036e378b98752904032fedb65290402f7b98652904032bfedb429040370b9874290402af 0x1016ba1d6d92c1016da61ed52c1016a96d21d6592c1016ca1e595281015a7b6fd8ec10159fb6fd4ec101597b6fd0ec1016821d76cec10168e1f6e4e8101685d76e4e81013b2a5b2cec1012d6972e4e81012ce932e4e81016eaa3194e81016e2a3150e81015ea61ee4ec1015ba1d6e4ec1015da61ed8ec1015aa1d6d8ec1015ca61ed4ec1015c261ed0ec1012bea56d0ec1013e6616d0ec1015821d6d0ec1014f95a21d658ec10159a1d258ec1015921d254ec1014e158a1d650ec1015821e594e81014fa1e590e81014f21e550e81014c1d6190e81014ba1d76cac1011faa572cac1015c2a1b24ac1015baa1324ac1015b2a1b14ac1015aaa3250a81011b6a56d8ac1014821d6d8ac1011a6a52d8ac10149a61ed4ac101196a5ad4ac10148a61ed0ac1012b6616d0ac1013d21d6d0ac1013f261eccac1010eea5accac101296616ccac1013b13da1d658ac1013d21d258ac1011fe15258ac1013c21ce58ac1013ba1d254ac1011be19254ac1013aa1ce54ac1012f93a21d650ac1011a619650ac1013921ce50ac1012e138a1d64cac10118e1964cac1012fa1d24cac1012f21e594a81012ea1e590a81012e21e550a81012da1e58ca81012d21e54ca81012ca1e50ca8101181d650ca8101291d6190a8101289d618ca81012cd0dd94a81011fa1d7486c1011f21d6d86c10129261ec86c1) (cond (Nat.blt j 6) 0x58bd3b71f659281c7d965a06e590ca41b965309042a190e010a8653804d84bec1d90860157447c01385d2ed5d44b29f6dac10fca738059e44cc4e403f29d015fc5f80fca72804ffc3f1c86016a21aa0feb93805d7d00fed98804bc0be98812f81d4c860156f47f4a54794b12fbc7d932a042a58ca010754328042a195201d9feb3a0765bacec1b965439043f65960100298c898ad4f829d4860143100290c88dd0036d95415a12793b3571171002881b963203725a02783b2570170016f32bfae68101abb2bfb628101ab32bb66281019a5aab2b6e6281016a6a3b71a810169e9fb71a81016c32a76dac101a8b2a36dac1017cf25f6dac10189f21f6dac10189598261f6dac1018e7236e5a81018df1f6e5a81017fd8ea61f2dac1015ad9d2a32e5a81015a69f2e5a810159d7e61f2e5a81017afb6fd96c101782e5fd96c1019ab2a36d6c1016f325f6d6c10188321f6d6c1017f98a261f6d6c1017f321f656c1016d325f596c1017e321f596c1017ef1f6e5681017e57d21f6e5681017ca1f6d9681017c21f659681014ae9f2e5681014a57b21f2e5681017a97d261ed96c1016afb6fd92c1016a7b6fd52c1014add7b712810178a1d76d2c101795db6e528101892a1b2d2c1016f21d72d2c1013de9f2e5281013d6972e5281017f2a3195281016d21d6e52c1016f261ed92c1013eea56d92c1 0x13a25a048f3bc3a837e63a6365fc63246cfeb5209051850d448402a151012c2a10ca0121d2a14e810740bad86eb5b044076321805b3ecc4d863a0404603245300087324046d4006f0087430054b46cc053a0b63725ec3b0302b42f8db1a814f89e96f0ed05b93d01e431d086013b7072076074002d02ac2f0db8de19f81d8292596d0ec1b965329042941f82854b800b10a80b93f967b6275f9007520004c82e59482413fb1000ae0a50b612800b6523047d42a194a015f43f82fc014bc2ac2901d83ed9650905c2fa1f25f201a8d9e5452d0a90a007e06e0af0b10a207412336d5673553c2a594e01352b802d94d41387f4a3ad0a85418054654b21b05246100eb325041d802618cc10714f306f68310c86013b474a863a0713614e815b617acac107b019e14881f81d42980261944100a8654043d82882a594a014a10a85218047a0600b65450440720643330754208047feb4209052b481c04fa07606d06b6c1f01bc1843c0c98cc01c0e79c31b9db81ad1a8c9807886f85c8d810d0f0b6128693b0d2c80a9654806d950ca410a8543804de41d5086014a847e0a964280765bad2c103b6594a41d96eb5b056dd19c04f006c2fc066063061443f29d20167833545aa459cf4e107432180526b41b20fca71805ae88cd09c036d49410a837a0a8530804e3b70fc7408043f8eb83f1d420106d2fb))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x100b95370509d38498d6c56ac2d84c42b8edd6f44bd59daa44c03a0acd0b7ed950e414ec46c5a200a8542072176cec10eda548043b215201101dbb67ecec1065a5d932a04198013706206bd96fb3b041a4012e13d442c029c207e001cc2a44b44f900f84306a052e3f266c6e2428c86db5b044ec2b919c5d44a83e84b8facfd5bfc1e91943b218e0117b67ed6c113106506b0647600761eb5710f6435d96fb5b043a43cc3b6592010f001ac41b5c9849c4e0a0f242a67a52c3ec666009542505a9d2ec4903d11ecdfc329c86014600a142016e3bc0631625b46b5064a7d952a072b65528106373906f1e40e356a43a852a04329086010eda4380693654a8101aa0190ed43f9c13b5ad6ae741e8fe459d0e402a14c810eda538042a14c6010f90e912a12c6b00fd17e3be6ee6fa0086533040194c941071fb653290594ed0ac1b6532090594ec86c10ee5244bc00b6543042942932176cac100b95470529c3b214e0135d07432080429829cffc2a14a54bd48c2a470ed9658072b659681ed9fb4b0432948201a5d942a04043fb659241d96fb4b043bfb3f662810feca7804066f2d0d8329d420137b0e400dcb63044815c99cfb6bee6c10e40eda748043b29d201a7d965a0439bb67edac1003662002663015b15a0390ee84f82ec3a9a0c2881a831d486014e901599506d0e20b90b70a7 (cond (Nat.blt j 9) 0x101d843f5ba1bd8ca12c9599407c66a46e1b70f51f46667670f66701b54767aa7b64be4aa27827c1775fec96db5b07ed50ca41b9543290468194bfa7c954a069f25928100dc95307727ed6c11780a70764308045e550ec82c100da865054ea9936cac1964db2b043a990e015e9fb65a816ac6600ea7208052fd200a7324071936cac1a7c643a04072e0ea06963743b1a40e21e16337340e363d4634674714f57773f36e52ab2a92a52a16296235f717c6e74734c5b468108db8c3619520117c6f443000da86704bf45b92dd7b69976cec1965db3b0403ed8d410ea654807b63edac12129029d08601a7c654a071976cec16711a564c932a058c3727ecec1eafdc6a0400bc66b0ed874806a3b65a8187d932a0418806fc0b81f57ff4e33e16b32775f16b5b653109050f829d4ca014332775f51682715e94617fb5588c5c02b86b57fc5ca9f25968100dc9630403725941c96db4b04e34cb5af4faf7194c241fb65309042b43b661201849632a04422d1ff6a50a842180509d4c681007a12b001d48401573463006542506d950c241007542004f899f90d004294e52333bd4fb6b12bb01ba42944fc1f45f17b87890884d83d03e325b6cec10ef57d4730f6654b32b0406e60a23f313c07a1795eb6ec07b13a13e1bf3ff42973b6f10b816d16b12a4371a53c02d4c90113067e0a853280402d94dc1 0x48ccad14c1148613a1740e90ed95480612548681075953db2b072576cac1715003c5bd54acd8dc77907307101ed45c53e02a08803c1bd08ac5a49a1ae88f88b4ab94a9fd17c96e0ff8f7ae2e5c6c82c12e9325c6812c369042010e016b00ed965044c3fb594a4133da4d653a05dc81b01a807ae16a06e73376d060e0dd53fc890588985acc89948dfdc1bcafed9659042ec617e965db2b0505d482815e80a8410806612c86c10059139c1ec5b038db9ddfcfac02d480c1316a8e963db2b0407a51610656f072a060c4db13d93901e05a54d13a07c0381b907ec4e48e1aa87e5fe861f44fe76e3e86205fc292a4c863a0693254e810ee06906a0f0eafdc8a041c03fa9d201004f1e81fa538c1cc7ac5b9d947d84d08cda94d9d3c41852fdc9401d90c014ac7a5134060ac4d5ba8dc14a858c2e9af9fd088028b1936cec100c96460520a432180693194e81a4c963a040258c941b9632090485250a73208045a7d953a0654ec86c10095325056c57bc773d004bc380c5ea009652105cec077112d0ac6b01e71252246761faa4c973a04cdd385ebdf95d84f973b20b048c95c9ddf1976cac10707375e95e587d952a042e801286f16ff7f60a76ab2654e17b53af0074321057c0025948c113b4f7437521a07fb654a4172b0a8431804c5d48281b98432904290c420100c9840069321ce816a3229)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x40372d0c1a65cb4b055c84889e87f43a994e0156926f965db4b0418f86707362a31e12e07322a11300fb7a673a0ea821805894fad1dc9fb4b069f194e8112ac65db4b040060a07915f4c85ab49f41948bcfcd68c3ec58dcc54d49f86f0aedcb4182e1bd7372a0561130131133061bd0edaf48d96b6d95082416191211e00ed854804700da8570557aa23b5a22310754318044661643b21b0660ec86c13b1062f5f951400060856988b89e43b660e0157527513b7292761b42b3725a54db2b043a950e0115806077772b5f7eafdc5a043a9cc2011e9f150e8101fe80372c8c100dc957065536cac1c54db2b042a550e013a63663ac7b8839521a04c5d082810a831080407f11ad2692671a52a46f612c6fa5662ea6762660f90fa394a87e0ef15b03f1091a987ffed950a411a90fedc9fb6b04f815e80372ccc13b55310e123957f72d5ab0075430054da9d32cec10a41f8654db3b0418757aa7365c1c001d50401a4c853a06d95042417d0481991a7ed95a0723b656810660ec874804190ac007e41a03ab5270b722f0ff72323a1782776e926d23c2bd5390a4061b9e8dda5cbd70c9654804fd0365952010096542043ad9981e41ecd0741d7b3ed9482411e6179a8ed95a043b4807b849653a0418c4fc1bdc21ce54868115e81456a417320a0407bb1770754fe0ae2260f66fa23116f26e6e0 0x187db52a043fa9ce015681a16a00a701226e062a419ab6e9066901863369007621005681c803b658a010a4965b40b059f006564c9a8197c0619401d4c8010cb8738041967061d47816cc19ab739652a041903b65ce017403725dc156e5aa52a67e66c0c7542804c9d50681c7db65a042fc01418be007064ac01dec801c18a80077aa0067b10057b20047bd003061fc025e84028be8025ef4021fc001c18210060629c014187500cb9840400c187300cb982040061c88b818bb062c58bd6ad5fcdacba8ba0898c95ddc18782fb2277a11ad7b11653018391a56b956300732100401cc84816f5663631009732504192a1200a83218043cd2c5fcd8b4e9401d0840172a060882a150a01b96540907ed950241a8d965a060e594a812210690018672235aa13a2b21a27702bd1fb2fa76c360062f10c90b97882916889060c11e036194a016e16bd00965430540f200fb655072576d2c1fed9549069f254e8113b0f50a7321804e5ed00183f1fb062d0ce01f07887915e89990a96884c8aa85e9da0ad47ccbc9d915e018a8608b4ac4f0f62300d8653804ab09989b00254c84100532030402d080c16ea6e463e00943250403ed9141c93db2b044c803250c017b6187840372504187d942a069f250e810ed8738042f578001ee060c8ff55ac187b06fb965429048fdae818a632a1b41b66e016c7625ac) (cond (Nat.blt j 13) 0x7ee594e41626063908e9ffae5bd4ec1002a42062f818ba3e05284b22241b662c06388da002e40b70ad0a8062e4efc18f123c00654270522418ee53853c53a0680723790bd0e67a2458b07b46eee590c2410f45291475610764328077250c241a76c94b0400a20053212043886b838406217fb062e4bb4007f0aa0a72bb2818e8233626067f819ed235062c818f6067e1cd819f1062c0ed81bdda1db9600965200418ab1c2dc36594a012b62ab4365ee0b461b80d954b60b0436550a014aced9f65b0419b5062c7d95042410ac0730029cad179dd8418c2b81abb7ee62815e86e40cfe000a00a12b2067908a88b018a97de066d5652706c062f4d0ed87280429883f687db43a05795fbcd8843c8a5952cc2c15ea6ea874db3b0402ad6b462e874b63b0579ce543b60b04ea8e001e418ee2aa58e47b26c009652204187a061f17d80372dcc1066ac18832dcca014fc0cb87280418b11fe6b763100b7431051b17816f994ed02c1953b40b0436d94a010a95328057e0fe8fe16d91d802d500c1f6543090436d50a0137d0018e127d061241872378062a802e5954107628f73b5f74e300dcb530446ac6265742ac061e178002d4c94107fa7cb53a040061701e02c01e86aa9f254a810ea72180406418c1a09d403b66101061a4dbc18a1065d418310a62e596d52c11bee5952415ed061f7abee6281 0x1b96fd5b07ee58ca417e57e9482a5886014c00f6064fc192742d742ddfc53579137064d41a200960d9847b400f50fa0f8331064f8192642c702d9fc120698c1d45068e4ce488818fa5b81fa1f323b065b1ad82e08d87bdfb07f1de0b887c098c00f8065d03dccc03d03ec3e4192542b6c02e594c16a4327063e16d8193c0b47ee407e2932d8e81069801c801d4c941068d4cd402d8c8c16fb00b6325047f07b4037255417e3067e8c90036d4c01a4cb53a069f6d4e81a7ed53a04032d48c172e7bc963b52b057d69f258e81849621a0725b54ac1003903ac3ccc8019ee063d4fec193b068f4bb9651090418f65e02735e2063e8d1818fc060d818384a20d8c98f8192a272681b4994587db32a05c9d7cc00e12fd0f02018f23f8965b50b05572506a87db53a0498400be0ed2fa062a419ea1418ef3f50649d4965b53b0402594cc10660a867dfed9539048f46ec8a48c9cc97d0c0a862a0648800e50e12f64c18ef56b4751c1c419e4063b418bf26a57d63d5fd004321204be9ce96e81a3c17c26a6fc23f0db65480400b50be2f34018ec2a80ed952806a3655281111c05d212594a810639ffb6582412635f05fa002dc2c8bb8384b062e418330639ca8c7e07d829d0ca0106388fa091018f8620965b30b04572769c87d953a051c86f189018e836e00ba82f42d4788021d098122f5fee594241)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x12ab3fe2b02e12af063acaf80379162066f44f84f419a60b6065c8196e4740a40fe060e0cb8f2a1070060c8a8c1964069d0025940c1965b20b042b01f18fdc950907fb6542417bc7b077e27e1e11ecc95db3b043e87b41f69f2d5281065c0187400b543504fe018ab5b7a64cb2b04025909412a03ea0608cfc81d90c6012a03f3b54310904ad55bc192b062fdce1886812b10a7310804a84a88012f36b13e065e019604660760f0060a8f5ae0a8064d819640a72aa07f1c186c062c05c16c820700a47740b9245f4012e12f13d36a075065dc193f4650ef060a4e5ad2a90a70658c1869064d42981f818af00a874104029d0c8100a8436044f8700ca96104029d0d0116a5ac0618929818666786a2065c0ee2e5bd52c10b217687db54a061f6d0a8176b635004a84b772594241c96d54b059f20e590a810019a112133d124126065a819324380680e27fc3dac90a8cd41a6f068b4192679790284899122e232407fc1a6550d95fd9318196410884d580372d4416019f176565fcd8b489dce5886816c00fe33a12d123121064bd0d4194c6af0648d78419670bf7f96c88c323d429069b01f8e06988d8818e90ea1fd1ff725964122400ce0197c0ff12b0fc121064b50cc18ca6ad330064856fc19650bd7f764884b069a81f0c06980d80e0639c19ae068a15fc4f471fc0e8fea96590403ee5941 (cond (Nat.blt j 16) 0x173c53e7ec006542405be44e04b56e60e550a8106b8819be1ba1a100a1b13e2063947561062ac19b90cb8748043b9ba1fa1a9803e0206bc036dd501069d9ef9dd1ce92f802dd44c100b95230418a267833400542130432e1c6010679a1ed50a810068819fd1ac3b917d0679819ae4b40f606ad019b2066903904f8187836e06f2e10b00616ec06790543f630720062e818b60674fa07607e7fa1ee1277e2964b53b05aac3e01dc02d0c941063f07a69f2d0e815fd1bb005f45f85e4ed43c819ae0678819aa4b00e013a061d0da81acaf4afc1e419a05fa301ab6067a81972183b69ce011842b9a7db54a04af3ed50c2412bf0f13637f94362e22f90019f51753b117d201ab06419b86e222407500874350419e500743020419a44aa0ba0a17243a70651c02d909417b776367f643b50b046839621a042a590e015b80019ee3aa16a16e17349af419b5065fd2942d41f1bfce881829f2d9281066d84b818685f0201a3e73e72e06182592d4ac164b532a069d2d4ec100d532504ab95e325b54ec1643b52b057f8ff5b88016706798e885ac59819af0bf065ec197747d0ad12706184cdd82aa079060ee99314ac15e625ad019ac2ab065b019b4066f049ca98f00cb52604aa402d5014100b542504d3e592ccac100b520104183726e76b00cb32505f88a9881f42ab5f82ad062d03a9cca013f43fc 0x41a660075302047a419ed06cbc1ae177d0711b606406d441b6f005321104898b215a1e3f8241922fb9652904b4b167917c063ed2cc980317b266375068e403b6514123d007d01d10b01b2d079067a41b6b06db7fb50424148036d0981a75d41b04e80b881a343702393f701385867157b063ec01f31f01eb00b9650051c4fbc18ff063e43a59bcdd52fcdc801f44251e91ee06d1f11be068b01b2406bb418367e432596d0ac16374bd53d3704e54ad02c1c96d42b0402d949413206f8274076001ae01ed1ec1e41e94201e206806cfcbed3009852105e292e001d484814680c95218042a54860126d6b73680689c19fb36a675069c95cc7faa57b52c1772060b1ee9e9bfb508241a8db65a056f319750ac1652b40b059d0eed7a16a819fe26a2f6001a3a78fd87946fc1aa77635c5f0bc552819e706cddcdc2069fdff5ddc82cc35c1af5736af63d5e93ce1394a8064e40741a391be1b93f51e8736060a818be009542004fb14a7276d9681a7cb65a0429d50a01060a9e895b9cebee59024112f13e1302221fb6375bf13333b735001a3306abd71b83ef1e2730009752304ba4d368067941a7f73b3c5d032d50a01066f81b2e069d9fd1db9d93fb5902416b7964b60b05506d82c15631819f566366117b954b63b07257592c1062fd1eae57d92c11351f987b643a058b4192912900d3e51b1)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x1009a098439498d1f49b019722cc068c019f8578576065e0196806cfc1a3e0a76428042a190a015340ab0746e4060b0196e065b01a625ea5e200a5434042950ca01067d819baedfb87a04294c8601b86f94b0594e10ac10cb86580400bb0b80b2064f8006cc91c89941ab6236073009752704025509011418770608dfc5f9c02e580c173c00b96230402e590c17727705ea501a785a66e40a5065913fc29d6b02dc6eca884b02e09fdab99809c819b0001ab00b422e46c23023506bf5ee42b47c82802a41bab4646954d6941ed0d52dc193f06595addad5ae439d4860106e069d9b889109d83069d18f13c1d068379270060a8193827c2a6a65db4b04a90a98a854bceb819bb002c51a48b48c829824a6110b51ec18283b53b8008c48b01b614fa1a84fedc9643904ecc046622a22f437542a0401d50d814f30668c1977066851d5afd7a4ec0f8404630ab22322722ca75cb4b056940372d041062d01b29061c9fb1e06865b432a069d6d0ec13ab63000d43250725b50ec147a4216b8632b40b041d4c8201013cc1a9a8d6dc192d00b9645040069f02807f10c1de41921006521304186c0660db65380418e90666777e75b377f0096427045d05d4981890029d4d0137f239065bc0069dc1ec7dd0cc8990ac2774063f01895a018c9956c06841900069d88847d81e90c88941b37068e401d4c481 0x1001f0af93d8b813e0bac58018599d5a865b125d84e06ff5dfeb942904029d4c81062d52d58ee97619281327263d8eb96a0439c02b72bc13b4f306ed69d7252c10b15ed00dc945042c43b818b0001d04e13c01b342b62b9009652505863e56166c5a87385018ae32463a068f9715dca972192815e1066855c2e59082415716e40ba78c55082811a17a31a0065bdba402b32b106cbcabc4cc1bd3acad13a4ac0af9353d518e9cd10062a8c818d81a3a0eda7580449d8cc18e5397969db6d2c10bc56f237201c2177c965b21b04196b065a41967a64c92b061936cac1864eb2b04fd8600ea866043fa9d60127300a984a8ad53896f42d48c03a9d4601062a7ed86a0478a1976d2c10a865180402b04bd0612a3062e1c9802e508c1061ef21b6d2c12002e5094106df81ae906aec1a7b068e46201b3906da41871062845906f13b08a09a8906485b06441ddd151d4c0749fdca02950860162752a061a5ce4150c860100b94350419e300aa12d49ed9068d01a7606ad81b7900432130418af0a7643804187a0a64218054d9086810a753180418a767f6bee50ca41b9432090697218e811fbeafb97a043fa99601a6ed84a049943b20b0418f03297210e81c84db2b05d91961086811c3b619601516320a0618f6cac100626b4a2516430a0429d4420173373d0648ddfd9fc18e70a843080610f6cac1) (cond (Nat.blt j 20) 0x1071a86d8c0db643804e98ef5299594de83b654e0108c3b20159819e7066b5695906c82c1075410804007080c9ccb0caccb958cf071a01b6a1331353ea0843218041c631af4ae4b05a9a7c865a0403721841070898ed6064acc5d502811e9f6d968111af4ecd952c82c147b06690decdbcebe1d36cac1001c2906c910e4ecd0dd0c5482c1066ac03285392f206d801960063b250ad82c10eb943b62b05cf9d80ea42a50c60177343206bfc03213220b906ef0bdd4d41b3c070d0b009542104026108410a9421804f1344a600a974404e915ec1bff009742304e89abcdbbd95082410065435044d98b436d50e01064d150ad82c100bc41b6f2ef2f452b1732eb2f70af57d0740b5421805a9d9e418a500b96410436d48601061fd4811199844dd1d002e549c1476064e018e6062c84c402e50841a75b42b0439839e0e5086810715b34e86f50708c1b2b377423001be006d9cbb0bd948cba429cc069f95a81b19c95d5a80255086015bb76b73d06a069067066d41bd69018e133732447166766d00c965004325946010c96538041a6e069e061418f66ee6f60a9071072065073a5c643a049b0037190c107900d8647041ec1d0196307a07f07907507d0767b9001fcbb8b913ed5b59e03a01b01ac33c9a500771b07b21af065f9fe9be0196257f5804fa2ed07e06ffccb01ac9a01abee590a41 0x41871541620b04800e844e11ec9215218868118fe1054c8281853db2b04037d0065413058810c81c029d04201132748621a051d321b6cac100de41b2c072c87f82586007e04d16c01a73069e45e81a7500542120401d5094106985ab5fad3b4029d51011fb070230066d0187800dd16b04c0dc01cb106ecc5f03f07f4c06f847f81ba70074322041cac1f8072a9ca81b260a128ff865fbf6543290550d882c1543621b05a9c1a3b7e37e56614e71b71f6067cd50ed8ac1001c6336e36a5a637936f3723f707c065c41ca71f306d8dc941b215ed793c968a9f619681dc964290560819370673e23f95ef26f4e25a17ccd0ed8cd81a5088fbc0367065b9b6bc65ea0fcc036a36636b5a2065b41ba91f30074312041ca6171072887b9c813afd94c4241531620b05950c424167d581c93a81877258824106691ee81c8fbc0367072841c819674233c30626fb06f5002550c01641b6000da4d94d98d8cdb55e8d06ce41f1084ccc1c79084310804fb20e5946813e91bc064b59f48071981b610fa749653a051cc1b240ec974805ec5df4192dc96ed2b0725b6cac10649cb8819f1066ec4fd2e9ff5946c82c1437510a040070b86e4cf55c419c019508415ac064ce0e5906813e00096532041b2d5b53750d9653805bb018001950dc10c18ff954b62b05dc0eec033256a333336060064d429d50e01))) (cond (Nat.blt j 25) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x12019f347b281aa5381a07062ec4069ac7dcdc94066e41bfd073fc0150c841318d419fc070b15a54c6c82c132800f941d8c42012b5963b21b04bf403e7071889997f8f88f941bb76f906994aa2596ccac1069f802cc84c1135067ad1ce9db2cec1301cf6070c01c22007630204192b963b20b053913893e82062e003bc2605f83eb17c06ec5bcc1be306f85ddc4a881eb62d965b92b041aaa066b0d9465360ea743804ac951370bd2ab0d0a0ad02ed50ec86c1069d803bd5f423c062acaa01a77063cdfc41a3b6a7865db2b04023a070d8ed8eed7c81bab6ed965b52b0419a637706ef0dd93e372594a414eb4f927e4f867247e4fc068dd3f40173070ccee0ecd7bcec41ce8675661072c5ba9ca108df53b53c06cdc9632905f85ee59a06060b4182b060bd4b4fcdcec3066857987f518d8f854645eb7e343863f068d50f10f4036a154143347343406cf90d403b05ec3b50a20b67e13fd0630666ebc9db54a04063563a0c4005b4ec97a41c2d3ad072adb918ecff54d45f01d8197c068c17847e18d18e590ec82c107543080400728c1c2a3b93ad5e60bc066c5d941b6162d67f07e0a75418059060d01820069e002e589411777402e4c841065d829d0c601066c419bb7ad43900b9635061d32cec106bb41b2f546321a052a12b0ab0cb44ecac8db65a050e85068fc1a2500b92130402d880c1 0x4183fa43cb2b0610e58ac15650ed8438054fc1b2c06ca0dc1d881a6a84db52a04192d001d3c281da809aec1a8066007291095091088aa10cc96d2b0c57d06fe5773b064068bd2dc8cceb85c81af34b918010c40810ac102b6a1b6cac16f100ea864041acfb45f9484063c072810810bca9108d2a1373716e06bbd0dd8868153c7c1a2a4b24b422e3a906fa9684fadf893fc1d4c4201721b965319054c148c0074cc2061067068c4e001c7b3fc6373fb27f42006fc1cc88d019f6070899b03f836d0c6014528a9972cac1572641a24b965219040195098111ab41c8014c84c106cdddfd5c81c2f00b9437055c81b3e06f8818a25736e45746f657506e880423278630071d06d0fd0b06fa5cad4067fd29d622337e16206b8ced41c35074b52a55bc67fd7fb0710628c02e54d41241b7e06cf01c386374f86614fc6be0853218069d72cec10740ea7548045b4062b071bcfbcff89cc1be472613d06af86477a76cb2b0401d88481070d1388d067e07f0ddceb98f99073ec1bb856f0ed864804ee1ebc1821593b149daed4e81c2f4fa7b133eb953109041c306396b606cb01b3456c00fbcfe49b81c6a6263ea3ed06efdc84a067d51f4c5819bb3ac1f9374417070ac1aa7069b41a8b00b3203048062f05099fd3b91f8bf84070b98dc1b87ac1c9eb018ba56b00fdd8901c6826c3ed3e806ef5bfd5) (cond (Nat.blt j 24) 0x77258c2416a306bb57e54c41bb9533735011a1a94bb41941824072a1bd01caa069f0186e0ee00a963504506bec1abf063cd94acc2c153d00ba9195a891b4a88189bc42061ac306af41a71065f418b93a100894ba5191a851b0a841841820075bd7d5bc0366673006ed17d0182ea96db3b041af506aec18b7065ecdfc046846a67f0769c57d48d4894849941d8c82016610b167b849631a054a18c6c82c152906b8c01ff46667b4644626d3fc1c307fa075a53f93f41de407788e2ca084320805c060ad4854d4b301a695f70618c185ca485260ce9d983ed94c64106be99d949d4914ed4980072f19dd9e10fd184af01a2d3fe37100fdb65041a74068aa54ed86c153b621a054dc1b24c95d62b0401f743e43c2bb673072dd0e81dba4d3d41dbc18290c82010608dfc41d60004321605352c849321a0402e4c8c1068f97b018386fe06ce01b3437c76e069d8fd4193a3683f6010f11859b90e4ad8e7ed070dc1d3c4f110fecef3fb658a41062a0a743962b055a81bf956876d06cc4043642c43266b434071901a41a6248b4ef070806075d41aec06ac82bd4ec30f356c4f2a43b62b054b18c019fd278007b50e10d0ac59a497e82a9063e01d375bd070c81928843921b0461ea0f70f6375067ec186f56406cb402d484c17661801ea072a90bd0b50c4ab999867e55ac074d16e81c2f4e84b20f3 0x10ba06ff019682325758ec12ee012e12d12c9ba42a5ce01de4061a01cb21cd209062c81cec076dc45a40610cb8418041b86b95bd5a829610ed8ac1174069e81b2e3f4061012a92bdb992c42981b01865735077841caf10a146062bc6b15b55a95a55a01c7f7e157206a0c1c215af0a327917316a07a069e41b2d16857106b6e576d8e81009a12bd2ddb9080a473306a0618c1dbf072b401d90c8100a64310402a58cc1062a869e610c424196a431a041970636073a95981dad633632563071d1db80254c90106fc41bed6fb14183f3eb42c06b9589019ad3e1012852b09852a1af52c01f4183c076ad8c55841c722fd071d9ee0e06b901aba069c01a3e065a002e58cc1061e58cd8bc1ce7115a01951953b62b05da819aa06faae57d8ec1060ed0a0ef5880023d4a847d073f5281285291ae41c70068990ca932dce8178906afdcc6d82c1072f81c707b2069a89a818f8077060d8bdc1a38061d01da5254f98ad4ec1c6c072e95c802a10481394fc3b690601953b60b048532b60b07d94c8241a4db53a05ec00234073d11dd1ed1e5ac01c0182f075f802a10c815365588c1cb25316a777c3bc3a25a45f918025d4c41849532a061254c681739531a059c15981cb25340c18ec144e01af2008b91cdaa91d41a81829075e17f81cad52e52d52c255946076c905d4c281417630a057e594ec82c1)) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x133c6745f047c5f7060bc3072e40075c53edcb5480dd53d01cec2d2cc1b24073d9694d6734ba47b0c1bf206fb019f8060b92d01cba426743952b057d4072b4f44f268f07298af41cea241dff073d01a478089089419f21e54ad82c16270053201058cc3654c6015ea0b717f060a41cb50bd743921b04025881416271a8013c1c954077f01d28101df30d95218056c11bd6fd1c0072336b493b81dfa0749801d50481077c01ab706084d981be746e5ae5bd0104f0075953a1c853a93b0d841df8074c801d5008100654050402d94141060cc1ab1064941af50739d5d995254ec1071e0ac01da6073d002e1c8c100b7421041aba077bc01d9008100b640504036d900100d6545041824073e81de547d4a8067897cd7d42d17817b0fc16e41954ed88281fed620904289685d25486815af072855f65ced8ac100ce92edbc81d364b94ba4bd072a42c81871574576077801cbb0729c1e08068d41bbb06edc1bb106d3ff7f1062ec1af94781819bd1e932d4a815ef0eda4280610e54ac109df96e11d9f012dc9c8cd92e5bb93842b8186d076f01d01cb707294406edcfec1af500b7603050c5d82c15ea57366056e068bc19d8fc18b5570072841c2706fec19bb0604c186d650e81a25632073dcfbc026f4b64b4071077982ac186a072d09076e58fdce8f28b062d18f86c4c34197c662073d835b4 0x1062c018aa00c874204182f2e76bc073fc19b14e40629c1c29066a4c753a047b87dd9d803bc77453b06dac4074f57b16665070d41c3d070fccf81c33069e40214c941073b81c26074a018ae325543962b041ce106de58ec6d57b803b95355394d9882070f01c30073b018aa1e22a800ee14e41db307f5377705634b7254ca4100cb956040254c8c1401b642630cb5218041b3706ce402d4c84117d06ce888c29d502011a61a52bb23d06081952442c1654921b065950ca41006531306594c4241061898b836cc4201072cc18f500b931704183600b93250402e440c162206f981bba4af863db1b04af003a706e0065321041cfd10223406ca45c07d85e418803a52e106c525070801c261af1b000b9656045b86b49cc0075fd4a8afc1a8e8d489ced4b94981cfa077d81aaa4b406cc81e29074f81d2437b6af5b37c1cb6201b6206ce01aee2ed0679853c1d666b2068901a3e53007082136dca81074a402dcc941060e828929d8883de10e5cac1014881b2e0053207042a54c2010ad079c0193a5f05e1013edcd149c18d8072bc1e28073f41c87a41e2b074dd31c6157d9d3254e810c95318057ec1cbb7a24f10619dccd9e0196d4a006f97ee5882411aa1b3632013e5f33e5be76f06ec404fa4f8781e26074c8e077f4ccd6eccf57a96b003764f74f572e521073dc1ced06fdc1bf306fb41863) (cond (Nat.blt j 28) 0x4196f065841a3b0ed754806e1be4ec133d00257b2ea00e0caa068462801d4c90100fe0a5740bf7b0315c8cd15ec18e9071e41c77071d48894990c6813be074a018ae1c9906073a81bb6069e81a7e432a8db54a05c8848830fb076e41ae7002f15d9eb41df1255c41e6f062a0a8c5f0ec17841daa076e1be41a2a081b7c069f1ca81bb4068a1e941ce03bc7ea002ec85755707ac57f330079b818a75e06f86fa06396552ccac17293ba00dcb61041b3d06caccf43bc1a25072ec1cb90e10f1064adac93e12b5ba5bc019e7015a457a90b8077b55b45f69d6d8ec1072c41b297267a03b700332b004321104028201e902cc1de856856a4e8060cccb89e8196d064cc02e58c4106c91dec21773b25fa72106dc805680b17a2575081cfd1d3989e01b6d32c064c41831065ac183b1be1bd067c47904d11bc1b714f0064a5ba005675655680b07a1574193949dc5fd9a80150c98106db41b6b32a064bc1836654932b04187c061e9e073b81e61061c961bb660654920b04781700b9203041c2206f913acbecbe400ab56306dcc1ea478c075957d090c18325818796651e931d8e8107490187000bf95b5de82a41e6e075f401d90481079c1fac1d28079a41b70073d030bffb95329041b2b4e65286be63c062bc18ad5ed7e3775233065c589418315f6014edddd5a94f82981e6b075802d48b17bc18b2 0x400c231cb800d6e9f9d4d4010f063ec010b3fee58c2410037e306d9000c19ab00308197e0033dcac00d6b8ffc00da073e400c82c8b800c3ac9c400c1d3600551088c0044210729000d0801ca10023ff06be800e51569527b62ac1a5061bc1ba106e8dc841a25363065fc1ce3073841ceb)))))

theorem ok : empty (outer blk 29 700 30 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 29 700 30 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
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
        exists_eq_left, v1930, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,false)],[(1434,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x100edcb40403003b729010048403f6e501003fc0372e4c1003f4036ea54100400edc86040000004f0403b72101003a403b6e14100000017c100cba860400f100db9840400ef00db98204018036a600100400ca980040000003f0402ea6001002f0032a1c41001e003261c41001d802e61d41002cc03b6d9c1002c403b6d941002f0036e590100d00da861040340326184100b00b98650402402e618410019002e5d841002f00321d941002e829002a1d941002e01800261d941002a8036e55010028402ea540101600b98550405002e6144101500b97550404c02e5d44101107700a97550400a100c875504007f00c875304007d00c875104007b06c00a8755040094001e01a402a1d4c1001d850098755040091001cc000007c1009875304006400a965704006200a965504006000a965004007400c765404007200b765404007000a765404006e009765404074036e51010019c021d91c101200a95460404002a5508101a008754704006200765460400600076544040000007f0403b6cd4100000037c100a873304000000ef0402a54d0100b00875330404c01d94d8100000023c100db92404010021d49c10000002bc100875250402401d949810070076524040000000f04021d85c10000000bc10076516040280148414100800521030401800c84141004003210304000000bf0400c84041 0x4016c0cba6580401370cb96580402690ed76580401610fedc480402360fdb94804013d0edc8480401600cba84804012b0cb98480401370edc74804013a0cba74804022a0db97480401230cb97480401a90ca97480401320cba6480400fd0cb96480400fb0cb95480401f70ea95480401f50da95480401f30ca95480402270c765480401f60fdb9380401220cba8380400ed0cb98380400f90edc7380400fc0cba7380400e70cb97380400e50cb96380400f60cba5380400e10cb95380401bd0da95380401bb0ca95380401ef0d765380401ed0c7653804013f0a974380401b30a954380401e707654380400bf0edc7280400af0cb97280401350ca97280400ab0cb96280400a90cb95280401a50da95280401a30ca95280401b70c765280401290a9742804017d0a954280401b1076542804007b0cb93280401210a973280401750a953280401a907653280400a10edc7180400710cb951804016d0da951804016b0ca951804017f0c765180401670a9541804017b07654180400ed0a973180401610a9531804017507653180407c32e48601003942a5c8601004e42a548601005b41d9486010170cb95080401330da9508040167076540804012f0a953080401630765308040161076520804013f07651080405c03fb710101500fedc20400fd00fedb50400fb00fedb3040088003e0e) (cond (Nat.blt j 3) 0x13b1f9521090403afb9521090403ad32398521090403ab37687521090403a9f6521090403a7e6521090403a5d6521090403a3c6521090403a1b65210904037f965210904037dfe4210904037bfb42109040379eb42109040377ba42109040375f942109040373b942109040371a94210904036f974210904036df64210904036bd642109040369b6421090403679642109040365f542109040363e542109040361b54210904033f954210904033d654210904033bfe32109040339ed32109040337fb32109040335eb32109040333db32109040331ba3210904032ff93210904032db93210904032ba93210904032998321090403279732109040325f632109040323e632109040321d6321090402ffb6321090402fd96321090402fbf5321090402f9e5321090402f7b5321090402f595321090402f365321090402f1f4321090402efb4321090402ed94321090402eb64321090402e954321090401b60fedca80401b40fedc980401b20fedc880401b00edca880400610fdba880401ac0edc9880402a10fdb9880401a80fedc780401a60edca780401a40edc9780402790fdb9780401a00edc87804017e0fedc680403c3f6e9a01009c43f6e5a01005e03b721a01009b43f6e5601009903f6a5601009883b6a5601009803f2a5601002169008f45c832ea5601005ac3b721601005a43b71d601 (cond (Nat.blt j 4) 0x1b9854290404ae43d98754290403fc9865429040478fedb329040260fba932904023eeba932904023cba963290404a9473a8763290404a742f987632904046cedb532904047c42b98753290403ea9865329040466edb432904022eba943290403e49864329040460fedb619040470461ba8751904043cedb651904043afedb31904046a3f99875319040220ba94319040434fedb6090401fcfba96090401faeba960904042efedb5090403e7eda750904042aedb6509040428fedb4090401f0fba9409040424edb64090401ecba96409040420edb54090404303bf98754090403fcfedb3090401e4fba93090401e2eba93090403f6edb63090401beba963090403f2edb53090404223b198753090401b8ba943090403ecfedb2090401b4fba92090401b2eba92090401b0ba962090403e4edb52090403e2edb42090401aaba9420904036098642090403bcedb32090401a4ba932090401a2ba961090403b6edb51090403e6375987510904017cba9410904017aba931090403f5feb21090403f33acedb21090403f12b3dcb21090403efeb921090403ed170ba921090403ebba821090403e9b9721090403e736198721090403e5fe621090403e3fd621090403e1ed621090403bffb621090403bdeb621090403bbdb621090403b9b9621090403b7fe521090403b5db521090403b3ba52109040 0x40571879310a0405f5421760b0405f3321760b0405f1421750b0405ef321750b0405ed421730b0405e0317650a0405be5e9217650a0405e7217640a0405e5217540a0405e3217630a0405e1217530a0405bf217430a0405bd421650b0405bb321650b0405b9521640b0405b7321640b0405b5521630b0405b3421630b0405b1216430a0405af321540b0405ad421530b0405ab421510b0405a9215430a040560fedb86904053efedb76904053cfedb85904053afedb7590404f3feda759040568539dca87590405664f5dc987590405644f3eb98759040530fedb65904052efedb6490402f6fba96490402f4eba9649040528fedb5490404e1eda7549040536527ba875490405344e3b987549040520edb65490404fefedb6390402e6fba96390402e4eba96390404f8fedb5390404b1eda7539040526dc875390405244f5ca875390405224f3ba875390405204afb9875390404ecedb653904046aba865390404e8fedb4390402b0fba94390404a5b9874390402acba964390404f94a198764390404f047f987543904043e98654390404bafedb6290402a2fba96290402a0eba96290404b4fedb5290404e44b5da875290404e24b3ba875290404e046fb9875290404acedb652904042aba8652904042ab9865290404a6fedb42904026efba942904026cba964290404b9461987642904043b))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x101a961524cac101a9e1e594a8101a961e590a81019fe16590a8101a861e58ca81019fe1e50ca81019e61650ca8101bd90dd94a8101baa1d6d86c1019de61ec86c1011faa52c86c1011f2a4ec86c1018c2192886c101ad1ac61ea5468101aca0ea5468101ac1cea5468101ab9caa5468101aa61ea5068101a9e1ea4c68101a961e94c68101a8e1ea4868101a861e988681019fe1e948681019f61e908681019ee1e8c868101aa18de1d6486c1017da196486c1018ce1d2486c1017ca192486c1018ae152486c1018b61ce486c1017b218e486c10189614e486c10189e1e590681018961e58c6810188e1e50c681018861e588681017fe1e508681017f61e4c8681019d90dd94681019d109d94681019c8c9d94681019ee486d82c1019e5c86d82c1019dd486d82c1019d5086d82c1019ccc86d82c1019c5c86d42c1019bd086d42c1019b4c86d42c100fbaa4ed02c1019a5886d02c10199d486d02c101994c86d02c100f9aa4ecc2c101986486cc2c1018fd886cc2c1018f5486cc2c1018ed086cc2c100ef2a52c82c1018dd0868c2c1017c61e8c8281017f96b61d6582c1016ae1ce582c1018bdc86582c1018b5486582c1018ad086582c1018a4c86582c10189d886502c101895486502c10188cc86502c1018858864c2c1017fd4864c2c1017f50864c2c1015d61e588281015ce1e4c8281 0x101eee61ed4ec10178aa5ad0ec100182f7f9876a93b04006099fde1d6a4ec101dca196a4ec101fce1d2a4ec101dba192a4ec101e92152a4ec101ff1fb61d698ec101fe9fae1d690ec101fb1fa61ea54e8101fa9d921aa54e8101fa212a54e8101f99d2a54e8101f861e994e8101efe1ea50e8101fb1dee1d658ec101de61d258ec101dce15258ec101fb5dd61da50ec101f91dce1d650ec101cca19650ec101dbe1e594e8101db61e590e8101d9e16590e8101eea1d76cac101ece176e4a8101eda1d72cac1015b2a52e4ac1015aaa5ad8ac101ec21d6d8ac10159aa4ed8ac101cee61ed4ac101ce661ed0ac101582a5ad0ac101ddea1eccac101cce61eccac1014eaa5accac1014e2a52ccac101df9dbe1d6a4ac101baa196a4ac101ba2192a4ac101bfa152a4ac101d9e1cea4ac101bea14ea4ac101dc9d8e1d698ac101bda15298ac101bb10ea5ca8101cf61ea58a8101bc216a58a8101cf1ce61ea54a8101cea12a54a8101ce1d2a54a8101cda0ea54a8101cd1cea54a8101cc94ea54a8101cb61ea50a8101b8216a50a8101ca61ea4ca8101af216a4ca8101c961e94ca8101c8e1e90ca8101ada1690ca8101cb9af61d658ac101ade15258ac101ca9ae61d650ac1019e219650ac1019da18e50ac101abe14e50ac101ca5ac61da4cac101c81abe1d64cac1019ba1964cac1019b21924cac1) (cond (Nat.blt j 8) 0x1001929064ba1f6e568100192786db95a040063fb236a56810018fcc7da95a040063e8192687da95a040063e21b6a56810018aba7db65a040064821f6d96810018fe063bea1f2d6c10018fc062ae61f2d6c10018fa063aea1f256c10018f8063a6a1f196c101fb0187fa7cb95a0407ea063d21f2e568101fa21b2e56810018e4063c21f2a56810018ee87cb65a040063b21f2996810018ea062eea1ee56c10018e8062e6a1ed96c10018e6061d661ed96c10018e4062d61ea596810018b0edbf64b040678ba9f64b040062b3b6fd52c10018aadb6e54b040062ea1d76d2c10018b386db94a040062c5db6e52810018af85db94a040062e61db2d2c10018b0875cb4b0407a475cb94a040664a96b94b040662a96b64b040060ce616d92c1001835987b54b04063ca96b54b040062a41873876a94b040062801871875a94b0407ec865a94b040061b61ea5928100182085a964a040061b0186987a954a0400619e1e9952810018740608e1d6592c1001821879654a040060fbb6ff8ec10189aea7ecec100183aedbf63b040622ba9f63b040060dbb6fd4ec1001834edbf43b0405fcba9f43b040060c36db94ec1001831a87db3b040060fa1d76cec100182da87d63b0405f185dba3a040060ce9f6e4e8100183186db93a040060be176e4e8100182d64db93a0405e8a96b93b040060ba1d6d8ec1 (cond (Nat.blt j 9) 0x418be061e118d9f57cc18b0061a110fca84806a12d4ec1141834009742604ca0210c860146d72f94b632a046c0076b0a312b552fc18b45bf16b5b543d062a94cc18ba5fb061a9dcdfda5d2d4ac11421d08601009732605199b824ed90a8113101d98499db81f9052e4ee4ba062d418b3062bc182f5f65e85ba973b52b046fe5d2d4ec116408732180421d0ca017340019e1cafdb9a040063e3b7ea62810019bdcadb97a040066ef236e5e810019b9066bea36e5e810019e387fdb6a0400678419aba87eb6b040062f2a7b71a810019bd87eda6a040066ee1fb65a8100193aca7db6b040066df21f6dac10019b5065fea1f6dac10019b3064ee61f6dac10019b1c87d96b0400668f2b6e5a810019a1c8db96a040065fc18f2a8db96a040065f71f6e5a8100197b064a29f6e5a81001979066961f6e5a810019a3065b6a1f2dac10019a1064a661f2dac100186e064829f2e5a8100186c065f61f2e5a8100197b06596a1ee5ac10018fbba7f95b040064fbb6fd96c100196e87fdb5a040063d769f996c10018f8b97e65b040063c729f6d6c1001966c87db5b040065901935a87db5b0400658b21f656c10018e9ca7d65b040064fb21f596c100193c064b6a1f596c100193a063a661f596c101bbf236e9681001931c8db95a040064bc18baa8db95a040064b71f6e568100192b062e69f6e5681 0x765f94ac13bc26e2380fc8318065ed8ca81c8d973a053c42b42bc0060994c83fae52010feb938046b95d019b9067a5f894b1f99fe8cb0bc0ba9be819315b60e4132bfae68106b07932706c6ef3ab3e36b507006e06f00fca64041c41ccce8191de81d4006799bdc192e5b7060846ad4f55c419b6062a81872060741d1700953210418bb6a4ca41064914009653005100a963506e54c424150032a5901062b832995201b95431907b6994a4107431080723f69a815703c07fb067c9ecd3f5edc193f061a8182a00fdba405fc9fb9f99ef9fd15914c05f81b81ac03f6d9010b70b50b30fed988043fb6a20106561b9dab418fe06a5a72bd2b75c1ec187a061890064ed953290520fd65380402594c8100d96570490c86538041d508601c8fd96a06e5950a410fc874804187b562b954329041d0c860101bddbc432a50a01da9eb4b04073a7320ca9328076a7acec102e594ca41eb65329045a76a7adac10019b87a57794e355eb5df5207b3c025d49c16764ca99ee1ac018e752a7b27b4060bdec1ef90ca9db6b043f21c6012bc3606a466a378a6fdb2a04036cc941c65db2b0729b6cac100fca66072a76cec10fca658043f194e012e8ba6532905c9c1d4c860100186e2b55c3f21ca0100fca8404013453c00db655056f418e24656230f87218049b0077113176d7a57bc0a96d4e53e56ec18b4)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x7ae54ca41b95e63b06e57acec10c75308043c41aa47ee7e8060805b2596ccac1db5fe3b048a069bb6a58e4106d3f90018ff2201bc1b80feba8804a0663e936b6637316ef2e346b3431d4c6010c73108054c6482c1001875743fae6201067b8280186006bbd90a400fda84043f6a12012419a1064bc18f71b41b00095201053dc3f61ce01eda920907b6a4c2413682b800c75340431d4ca010c7321805fec006b9c186a060a3ae54424173f06588fe4dc43f61c60113a2d490ffbae5942410fda728047c99e16b95f85a82bbb6a582415295257636794bbeb9530907ae550241063e819322bf064a80194c9410065425065ed94e8197b654a04192c063b93d4f8c2f4006a060801967405c03f83b9cf8597b652a05cad100036ea0010fd0ed1e366f3d3ddca41964b97e52b0400657f75610609419fe0678819bb5651e3176bfae681185903e97a96a95d99b0c065c41965065bc1929065ac19214f47266b272e6a467606584e00e54250418f82212651eb55097b642a042c54813f82c82d02e0ee82dc18e50179419fa063d05f5cac31d486010019b106206353f066d419bc7f153b0fda828043f6a0e016eb30021c85810c298e063a46c1bb0321c8601006e019b769fc01dc4f04e03b98c178168198b6dbf96c1065a01966064e81964063f93a5befb65442416a6678064d40394c941 0x10710781a322d1ab06c067f01d41b41d81b83d419aad97fe4b042f0182206e130001a3e0689818b90639772594a4100b965104032e59812340cb653804389194f9dafddaccfd94e482c10770019fe0688018b5062fda946ccd148c402e5940100b9657042f86fd184f8c197e6bb7a9653921b04ce81e4006bb04d907a5492dc3841b81bc02d94dc11418fd27a00eb965058c51acdc7ad8c82410753208040586e01af00679431d4420100965130428000629418b3065c04bc9cd30096533046d019730019f0067c8400feda2042b01c418a2062c1b919c98c89b09a878001d484010b067514f22b06126f065b04ac00aa068f01b819ef082a06909a99d0006af81b419ec128067b818e10a906e0628c18ad0f106f06800b952506e578cac17750097213043718b0d88ca18a0199889c91aa02c09a8f895890b0a0c76218046ac00a40690680679c18a806a063b95e62b06e5790ac1eb95209041a03a419e6062e41a350e8064c839418775e1061ec19ee06588cc4cd4014c80410690873208046a403ae58c1eb965290403b659c1260eda964907b6a58a410fa2ae3f400fdb650598c71e3161eb973290419b128210c4201437521a04193d070ed6542907597f92c10e27b400fb4321cc6010fc8738040321cd01317520a043f4320c4201ca9fe6b060e588681764002bc1865061bc18002e54cc1) (cond (Nat.blt j 13) 0x590076210058b17998c98d18b98c01834feb6509041a26feb630907fad9024100d652004bd83fb54a0106b9c19e4066985ea0e594a810620cb842804f00ed651049e8b068d401cc84810c87328065ed90e81063fcef56e41d50ca01ed9530906552d8ec1c8d954a04ce4321086010c87428057dc00087323057cc2d8320c860101a6612d94e810fb0fc0689c19e95f04be1b800d069d818f76610feca8804b911067e72a7adac100feb65072a7b5ac117d4ad063dc1968068f849c99c8fc79403b594c1060903e003f99541767feb653907fad952417ff06888f8459019fa32f1270fb33f2e512a0fc5fb5f91b91b31b71b2067812d46bc310c86013acc4d973a046a849b2bfb66810018f90f50ba38d067c07ec30e700b9655057a018220ef43400b301a6a06a00fdca6043c82dc1965063a18ca12594a814a12b500965220432a10a010ea067a019e45e316fdca96090772a58e410a1dca964905ce15e95d8ea0c8019bb5e85e422a0e1fe6540907f994c24137e0e40e3066c419ef4a65b81a00020e90ae0609c18257ff2ad2a92270a9066e1cbd5e55dd0a4390006bf5f743a02b41979062f98a018e2063b01a2d068ac59dc064e42a0e0feb658041aaa1caadcb58cda9d98d5d4bed184e8c3b08f499c19c18018419819403f6a54107cda9fe6b05ecc19a6375009532604de1ef0024c84c1 (cond (Nat.blt j 14) 0x59bc1a7406aa81e01e50d4197707b07a07c3b507d07f07e671001a612fa065b05c402818e13676a77f73b7062ecbbc7ac18bf363068c819ea00652130418a6065f0bb019a6067b592018b06320095213054a4c86810688cbd85d0187000a93250431d50e01c4da93a0550e58ac10a501385507842b12c001c2f060f01c2a062b01c231be065c1ae81974065f819e5069d4a81fb9651090429920629c1a724b93c01d4c801007632004021cc9414be5b64042b826e23e061f818367e21a26ec23400b9513059a4187b06ab01a760095415041ab51763a436017767422e22d068ed4c08a81f50a01f889c68c1fc04b3069b01977069b89e428019be06cc05f44903f29ce016d9981bc1f418764b8ed96509040258c941067ff13658e816e107866752bb96540904321d0e0166b068e0df6e550c24100196f069989c50078061e430053212048a843fa012a41a6200b9653041d41d01abd064f9aa01a41c212c5c9b3f80095325041a70b96530905989bb10a8fa019b7dca9439072a7acec14a636cfeb31090401d50d01b965439041a780698a552cc6c1670370640321d101001bf51a2064e08d8899ea9ba05a98c99801a67fe53209041a7e16e3a3001ab906dc01bf17fe06fb01a01ab1064c99f1d064d19f8032e6181064d4bfc1b01a34068c01b81bc1c1d7d794025d8cc13f6009764304db5c 0x4ee40259408123f17b0629001944041536421a041d94c5882c1062bdf94b543961b050901cc0068b819f336506a1f44f9062fd7bc4fd5b55dcd9c3fb69e013680fed878041a7006be83e41a3800ba9330418a8226feb93290763ae5681386ac6d80254c4415f7062bd6b713614e811aa062c0310c42015f1a93eb2b0550e486c100d87320419c3fb5ce01060ecfdcfac015040010629818780ce98c7b6516420a04006fe994e506c1d7ea96a041aa100186347900531000418a2009631304406fd71f6a5a8106bb431d8c60111efc037c009651205eed458c8281010066e41c6c08cad21ba43753d061c403cc06bbc1af9066e05065914f06e4b06fc8cd0ae840c6f821704b84b637806d986c85c87f0006fa0e2c1aee10196353b2821bd5233019690a6066dc6e0ccc193b064f48b0fec7ec00819b634a06bb43065894e86dc1bf02b8066a0da81d43981acdd8030906bb002e54d4106580014c84c106bca56d4ca8106bac1af31f206c8c19a46ee0af066a002594d413710cd94bdcbbc2c75978cac1169064b8006f8019af194cc6c0cac01d484810053211041ae4009753704193e07b1b253e4f8065881964da9e63b04fcc7bc006ee8197c0668019aa3418e40638818be6ae6aa36a3662f42f0060a1fe819f71ed4623ba103062d01a7f4e64e82260b91b006099fe0025d80c162f6336a1))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x41ba72e36f21eb5be06e0c87108059e41965953b62b041b234f24f6287b11c87b43d80069fc036ea08133a420060a800ba064846d4014c41c142206989b3be06e8c5a8797b6a586412ba216dd13fd06ab9606bf93b454f106cf11b420f10ff1e8066002dc1ba1068d8e98c93b594c6411e7ed65209048cc8d01b7306c847b0794790027d1653fd068f563b92b600feb630403f6d9c113a1bd46bda9ed6b046f41802c41b7b068c002e551410096542047075420804a84197d0c8f4df759790ac11bf065c805e357dfe64209076a7992c1004e82a41b73feb652904fbc1abe5c1a2376d0689e552d8ac11b8feb62090403ad88c13740065203046dc0484d254ed86c1539610a07fad8424100e07007f067e81a28069bc8a5fa16b16894b89b018f46243c5d04071f818e0dca9329048f41b3406ab0e9419c7907bc42603e726e1e5498b5fdf1361ce8143612b0a5274001f08994ac18f162117157f31f949a55ec1a6c4a31e208f946a01b6a06b801aa834007b22552a063c18805c1f909a1f981a7157e070a41c2b284b01a24070e85a41ae53260670a8eda9429076a7acac142606398031d50810c754180654ec86c100c854606552c86c14ad4290c84318042b18d00072067ec1a6206cf81ab4069e8dbcdb4a1fc5755715210639d7dc025084c1166211e06dc212313f2fc06aec04771b6 0x12fa6553b106adc2c01cf13b90bd1bf06aa41afe06cf138c025950c11663234ccb41bef1cbbc2e0197c065e90ca9db2b048f16f43ac32195201c4d653a0723fb5a81d65eb2b04012706fc4d00653210418b306a941ac1c612f244d3a94bb16d13f06abc2a01ce93b106bd94ec8e801d8c481144f03061c0806bec197453e965b21b042c9b94012306fb41aac0a507398eb8eb965209048c88e4384012106fac1981c3c2ed06aa828c1ce43ac06fa46c81af1963b21b06e58c4241065b8196cc75db2b07657acac122dc4d953a042ec0069e83ec1be5060070d8b9c6ed9652904df52bc5841b2806ed01aa307c072f4e948ec3ac1a7532a0609d4871d76cec106bc41f01938849321a05054c82813c00f606f81b070c4b88b8c1a7f0783fb0a50e71a7069d50fc888884be12bc1bd0f41aee408e41bb65370963218048c4c941d4c4201feb63290418a25cb854e590a813b906d065dc019084c1feb6429054e588281849621a04b8656d90e815ee431620b042150c6011674a01680c874180432104201417530a04006fa41ca11780e706ec50c01a700693ec30ad0ba41810b81abf06ebcbac981be87cd799706991eb84c81a6614032e1c814233b5461ed94e81849653a051381b68001c7d0e306eb482b028014c40c142b069ac190f9c8edbc401d440010053216045c4b89942506adb1f6d9681) (cond (Nat.blt j 18) 0x4363163363b17e14dd0cc461c809652f673375069c40061063d81b3236420928b30d390069c01a6837b4c0060073881b2b071893067bc18f506cc402a58981067d1cc940d8653804dc0037219c1c65db4b043b194e010703a50ca6538069976d2c1c8eda6a043fb21e010ec853807b3f69a81c85db4b07f6a48241085421804215082010094203041a3736ada9fb4b0403818e33c3e4d841bb44fbca9db4b040319c53edbcf72a50a41a94db2b041c62070801979951b20b040201c2a06f901bacc8da96a0419fa329339070c41d8c4201062e51bd7dfb7ee6281066e83b618e016f5003071840081c62001aea06b805841c2b1320f00e307491198fb02981c7c32e32d06c241a0f9142019b000b4213043b41bfc1a5335054321804cc818384ec241b750e6065e018f4839421a06596d0ec1070c41bff539420a04c5508281570273271003a4d0ab06ae44e81c2407f071d4c98194184ef41ae30bc073f4f96596d0ac127a32643e12a1ea070cc1ab47fe1bf70036d0941360134c75db4b05f2e636710bf01ba732c0aa32afeb4209041a2532fca9eb4b0589807c1abd0b6073dcefccd01bf613406ff81e4c850e41bfc2f22f34c014c80c1181ab2071b8bfda3b60e21241e406c8c0150c401005431206e59506410bd327065f41d0c82011bd0b753a19780c948147001aad12e06fe01cc1c69 (cond (Nat.blt j 19) 0x1c7ed86a042f01c2d0fec74805ebdd3214e810b83f5069a019b61402a50d41068dc02550c410e11801950841016916a01d90c601071a06e400b70b10a0075002d81c660065427043941c630768437214e010c85438041f803214c81581aeb40196b0096423054e81a41ab40758d2811e3b7ee5a815c2b3b3ee62810ed87380590fec53805889988838f8031508601579c5ed64a041a2600a94250590f6cac10af068f832190e010a3864db2b05de029000a6068d419f500b9213045c002e480c12b232c3b607f4e57750a1001ce60a31c0372d8c147306d8d5ed5d4ed4f9c193f677070a01f81a37539641a04c76e854db2b041d504201067b9906c82c1001f558a176d92810781c007b064c01934305bc1b7a4be06a981aa20c8521807b6bed2c1a96fb4b0617690a814200ed853804076866e068a80a9db64a041a81aac539421a040064aaa5b6d2c1316420a052c819ea0c8531805adc00ee007532404ef001d4c8810b81a7223ba4310904ce5a941b2106bf57e56b419a36e5060d40069073ac1b3423b0fa36e06fe4df85070dc7a41b402d0c4c1065a4308196d5f13b8060a41afb3376e5014d0e84de81a760019818b968ec94cd6b4880ed81af900194debee5952411bc23626b061bd08c1d63073981b2f06cd41935060dce901da877b6bee6c10eda838046b41a35071b01a818f7 0x106fa3236d8a817bf0629ea5b6cec106a88016257757900b95430402e951c17ed5a307a901aef06abc2f002d480c1931b20b044d9fe5fd41d7617b5e71c5b002cc80c10f1954b32b05c9e56d0c6810638819ae00b62010449ea76d0a81061984a00138063841d8c82016f60688019b8060bb236d8e81631b20b04011aa43062fc206b8def59ec684f1ff0ff56b001d751330ec8708041eb2062ec187f0ec873805a983b21ca017350ec8718043b21d2010f8076c01bf9076c81bfbc93db2b04032e4d810cb3108041a2c1c3d86069d9ab19c88d4d2720758c1c2a06b81fcbfb68ca410ec86580721b68ec112208632080419f0001ea61733390b2004941ea35fac85db3b0559d4ec03721541085321804214c4201008653106a4f6cac106bc868e54ed0ac11af0ec8638059a1ef0197e066c93910d72976cac1c8db65a050ed0cbed94ca415a30ca5438076a7edac143d0a91670a50b2c54db2b069536cac10ec543807b3f69681001d360f3073dcf57c0096517040258858100b9621041971341cfa1752fe071e85c4025884417e2075840372e0c100cb980041bb2dc95319054fc1bad0085321072176cac1c83db2b042d1b10fec38d2c130a72bba65db2b0429cfa82bcd810ca0e988681000254c5410095211041cee7b7009531304024c8441067941e267276b3865db2b043d83b619201))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x100dcb53058941c772ec070ac1823079d802e94dc1070998f819f2070e13e81d730748d8c81ba826726607298bc5290183006bf019f46f8068a01c68060c87068c801950cc1068b4182b0819a34e7006cc1826078069d81bfe071a96fb3b041cb15f553b384e43b61520185da32a04007a986bd8b01ca06380098651040150c98136716706791a999801afaedfba8a041a2513d0864308043b6196010ed871804197a072a321b6d2c10628c3218860177286da32a041bf1edafb3b040077986901de7079901901941d7062d072c18ac032e610162800cba80041c6300b963304cf5c885066b802d90d410ff4e50db632804c990c6815fd074f04c81b710002e590c11f0675070cccd80142005e96a54dd49c1e2406697fb594a41fed6509050e41931075f801770755ae5ba07ae41de416106606806706a06977c6ec66c3b506da802e548c12ac478076801d78060bc0214c5010085312041d4021484010ec8318045bc1d83b208601135538412e867a6060a01be6931b60b041bc1a77a53db2b052bf14f6cac10745f70ec5318041d01e81d8016c5a377106cfc1d76077b81c375af06e061ac75f500a9636045bc48cfb019be068b81bb6138ca6db3b076a7ecec11bf2ee46d0ec6548069976cec113300598186576b46457b57d18706ce5fcd6a6a5b6cac10f906180b066e04c86ecc8419a2 0x1072ecef9ea4406cae176d8e8107306907806706cb1c98197c0da93280402216aa199e9e88d8c1db300c872204187b067ac1b396f9076881cad073c58dc3214ca017b0072d8ee5e901c7c7206a2076e41d2b00b960304192d065dc1973060cc695c86176cca8107206d01a945102077a81e57007ec1ca8067b81da1954b60b04806c840078f07e420b9068b01919a01cba6a2068d818d4f81ca6075fc01f86a1074901d66181a35081e001f76ec076eda801d65141afe0c1ca60778cc067b15d81a3477868d2019b8077f53b5d258ca81074d0067e0758c30768c1cae6ea57b074841eab749653a043074c80078d85c94e17901cb4007c81af9067f402dd80c14af066801dbb007c01c6d6f1074e96941f6cdc63209041d3b4db901d3d076cc1dbd076ec03194d4100f6535059897a81cae5f253206bd018fc953b60b0419ad06784b56b31fd4e001e2e1eb07cd99d01d373db801d39077941bbe0763283273220054211041a7100b5324041deb0d872180525674c02e54dc100b6535058ce56d8ca81634070e8036d940106bac1c65071841ca55f1063cdb972a758ec10ca7218069f6cca8174a932a043b69d201006f81eef667074abfb6a5a410eda54805ac5f841831060dc1baf261070fc1c392f300eda8405af1fd03b61d20187db32a06976d8e810639c1abf001dfa1b70768d0cc19fa) (cond (Nat.blt j 23) 0x1659432a04007d881eae075b89ac1c603a229e901ce0062f9c909079d418ba06083fb614e412ef2c036e148117c3a6079a4b07388c341aac0b46b8693a81b58e18c01fa206ea1dc1d983845853072c819aa073e81cb000eca8404192385b432a072a78cac106ae4882176d0a81a94d32b0419ab4c007ce81d6607a9898c1c38079b4de80214c90177b072dc18b100d865405dd01cb20b22e600dba86045ccdf41e600098537041cb80cb83280402e14c4106a802a1ab81d2207e98e07cf00372a441074ec36a5860185da92a05adc2dbfb68c241edaf43b041bed074a41ca3073a45a99ec8c818730b226e0c8651807fb690e4186da42a059524cac1065fc32150a01659421a06176a52817fe008c01f31074f1ae41d3a541dea075e1acdaa50981d21667341a6d209072941ca1301b77069bddcc19fd0a50738c6dc62818a30c85418041fe176d8a8107f083b12074b41c790aa008b41b6c06bc019707f8549621a04022b419a9ab9ad07069a82803b61ca0176d072f418a7074d8700b9637041c7e061d81de33ff06dc019f64f3069f01f2a074cc02e98dc1071e59fc1cf3069955b41daa072d41aa56e707a001f3c53a07643280419f5069fc187f002072a0a67e7a606280d9c6076dc0224241da6072c59f41cf563b198f5a9dab41d300a47a5366076d85061fc19ef072841b3d6fd7b5 (cond (Nat.blt j 24) 0x401cc84c10087324041f025fa2a27fd77b060b51a01d6300ab41b7007288f901b06a81ec1f8fa81eaf3e6074c8e67411a9837f606391ff01d22068b1f904904881be277a0ca9438051981d61001daf2ab07c07280fa01ead3e4074c0c6720c8632805a8c1df00679c1bbd073d41b6d07ad01fa9062b402ea4d4107481ea01cfa063e03f84821b6d0e81074edd09c7752625bb73d0738c800a9c1da61231221210ddd21b6a52815b9181ce100025884c1070e41bf11fb069d402590841864db3b0432190a01001f770768c1ee32a0071d4ef41ea2071073ae597ecec106d8883b6781ea93240601b2079fc1841cf806206306b883a9bb81d6007df818a2471071a0a8e596e4ec1965ba3b041d30073c81cee4818ec062d17a41deb32e0cacc3dd6c88dd1a94fb3b041d7b6250f80f30f7009ec037218c1274ed8f96b04d0e9233063b0007dbc1d7b07aec9e01c6d3af5c1ea22fd646aced41e78681cf16dc06aec38db9c1d39079e81a5ec41ced0639c18af85d932a04800854240418cab064f706ce41ce1965db3b05787b67ecec16f1c8ed96a041d640ec8548045bc0668638075880071941e7a061093c4666707584007d981d7207ac89bc1c643a639ea01ce406389ca0d062981e792f440688eb01e6f441ce849306ac82e9af81d3006006cc819ac5bb06e888a6a76d0e81a94db3b041d20 0x57a4032756206b801ae4069e81a30068c86c04b81ebb064981eeb07ad43b690e0100b542506936dca810d78f2b59528107b94406ac00322f654329041d666fe0ca4218072b6d52810001d90801739642a040190c9c107af41e775ba5e316807c841ea906ae048802fa074c41d2fca9d64b05e91cea50a81a7db42a043b69ce0100bd41b7606cc8de41834665001fee2f47790097547041ff20e436a0c87408040321d081749321a0401d50081078a40254c9c1096e1ca4dc03d41bf500bb41ce006989cb01bf613416200bb1dc4192b062a41b6f06db4585ce44cc02eb2ed006543505888f06ebfb63edac113e1f076e001dec07cacba028273e200b9531041b2a132736076a01b6407ddc032195012fc2002e4c8c106ea8ea01c6642c00b9325041ba7139078c81c79654db3b044e8188321906011ddac32a592015f62c93ab263fb9542904c35bec8f41dfa070bcf400064c82b0324c86010b076700c963404306e98006ce41c3d0c1ba5546321a04823d00183f060f42b0485c85be46f0e9c1c6900ae41dff07795aa08a9924c86810ff070e4ffc1c6d06685952486c13a1239c7ed65a05906482c1416320a043b1d060123074c863a041c21863db2b04007e9c1db307bccac01b7307294f9c1bc6b419ed06f8c1eba3350711e33ed07ac01c81d2907307406bcc3edbfc1d7107fe41c6b))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x17ae00c854404b914d047ff167549652a0568402a589410a14f03af4ea4be063ddab003737ec07991fd81ea907bd55941d7673a07cce12994a810c8652804ba9cf1ec81eab2b20a11e6ba6f95b041cb107ad018b9062ed90ea4ac107cf5a9c1dfc00db8707ae81eb60618c6c8cb01d616ed7f7065ec19773a200ca742041ebd07a9dce19fb96539041fa007cebee54c24106381bc01df206ccae5bd4ec10a963280400a0f4da001508481074f81b6a00a753704329cca010da731804e07b912c81ebc074cc029509410a1c82a508601181efe0659c025509c11a52ff19fa994e54ac107ba9cacc06be4010c858106bd98b96b879a1329ce81079c8033d07adc2879074c01d2e7e077c7382b01b200cf01ea807a9018311a0074bdaedf941965074fd3066f4033b07aac1ea307a9c1eff07cd4010c8481075dc5c5094c8681074b12e018ae6be06598706cf05f4bdc03729cc17e100ca732041eaf722b96f54b07ee5942410a96428041af900282d07dd8ccc1ef706ca81cba075c1f881f2d16a075d01e7b07fec1b3400dcb73042837009754305c6fe1c32dc860106ba4416013300b65050490eb6548041fb600cb41c3400b650105b9dddc1c39074b44066b4300cac4070c9b99dd81d2c066b0329d0e01a7db54a041c36068e81a3c1684c0328068d41a31481f2e1677356e36b3074941b33 0x41aa42b82ba115b818ba00964340401d90d816f25630f80028bd1af070dd20643218041cb400ef0282106efc2941888804060e41ead7ff36306f84283907a8428bb07d81bb01f785b207ec0fdc1ca52256d08681071c02071d0e4af001ebe3ba1fe07ffc0372a4c1060d81eaa7fc07c941bbe06ef0289f3600a2e01f755af3f40728851aa07cf7ee54ca410c193b6f06ef326072a5ffd5062c5bad6067e419b5071d41d2d5ced0cac1967ba64329050b1a2b236200ed9ff43987f41ef03b267f00ed41ca60a0c81e7a1f917a060c81ea60a2d01f396e57fc07c842829060e17843062b8c064e032e1d2010e10e9001eb73b340187606f881c6c06f808a129c0190848122a1436d88601069c81c6600ba6270402e90841001c7f3fb00a96450725b6d2c10c9631804cec007ab8ea828a917b6e2060b47b81e7b7ed07cb9ae81ef61c18a36bd381d3f18192f4f44ab17c00a9623041c2c073f9ac15258c6811c7f51f6e98c42411f733a85da63a04007aa4e94187e060a07a41e767e800ba96504bc93b01d50c6010679019a0069c1ef81c26073e3fb698a4132407dc81efa1f700c8712040321cc81069d4192fba6410904fd217699281279329001ee92859019724e70d85438040075c81d705401d5094100854250428ae076421804b0095425041d6a06be81d684bc07be5fc01d2c079a0196a) (cond (Nat.blt j 28) 0x16dcdc04aa4e0952b60b04197e063e96b15f83210c201437520a0404222a90a4847cc1801f21063edcd5c0a5981841ceb7720a3fc3b6996010a2bca07fdc1fbf07e9c1f6f5f77314b34a626754b9819d2941ce4072d81ca25093272fefb65429050191d851e5536cac195db43a041dad075b50c6c82c14e846a00a8ca88ba407321dccf23b65681065f4bb403f90a3e07a9da41f7f47d07edc1dec5ef47e07d9d2adca5bdc1fef52807cec293d601ce200da963047a869c28cd9801950441070b9541090538dcb65536cec1351b41da412b065e0021d04812b074ca93a041a32749621a05af01db52fbed9fb6b07b3f6a281c7ed95a04cc800a3b46fc80a4c8d072dc18e7065cceec1a2f06c0758caa81d7d4b943b3a1463065fc03ed0a3b06f870a4c4c072d818e6060b01824234265360065c01ae4065f05065c81a2e06b066a01d62fda962904aa11841c6d677075ecb9c3f614e01643b21b04dbc007bb4fa428e81ba72147b10cdc8e54cc19a4076c81d3e2a5071a950d886c1074ddbbd2f4ad0dec798007bacf9c28e61b800ba963041c2f0659c1ea70648c9981caf2a45bf0708c018c8481072a01fbb07ccc18625448656cc868107ad46e01a377fb1b60028ba3e30a2f028e21b42360a0a089cb060a8186007ad08733070b8196c06590192a070881cac238076321804218c8601239 (cond (Nat.blt j 29) 0x419390ca94180509c3aced840a6c5ef4377f96531090493ff0018e407cf18f4183207fb418ac074f860a1b419b83e636d011a818ed066c401d50d8136b1a2077e01db8062a802e884c1941b20b043f61920106bc41d9042010018bd07cd4187b636060ac18e7074dc1a3d47a077e46ba5950ca4123577b066c85f004621802594dc1b9431090419e90679c6d5ec10dc1daf3bb3bd0640a1898c6482c1074c83218c6012b51b7010f42968073c84010f01e81f3b101925063fcfb418fdfda9649041c6e071a01cf0061909a402e508c16e50a0c01b370a06f0061e4007cf4287c4384390770740a3b41c3436c0a3bc1c360a4e08a8193276c481f2a4b4062d818b22671650a38da981d60074d01cba0719019ae26923c06af002e588c1067d53c818bd7bd07f98192d2b707db9edc1ef9066c5ecc4c8283e142860069941b6307ec858c227706195f8c1e356f9010de9ed94a81a7db52a041e2e060c804342257af543b62b0419a87b862906ea19c4af8f2bb06ce81cba061804066b9a8c1f6f6a2a73b62b05aa4329cc601001fbc08743180449a5d2d8ac1431520b044941fa90873108044ddce58868173a921a041de9ca9d62b04007cb10a029271f906607c9c192173b0627780630a2f01c232af0a2a81ef31c8db72a58a41074b81ca8070c81a66062b1ba81f7b07cf49b55c8207ea41f6f 0x41df4012d0280bd01bf9077cc04b32a4075d81efe7ff23f06788bd03b659201071ccbd08fcbc4b012c41afc0a1dca8a592d4ec1fb96439041f3a46d0a1f58bc1ca4138964b32b0402590941075c01ef8079d9fe48e401d8848106b8592a4ca812ea0e87218043b69920106188d8c8d819a0a7d932a0418272ea2e90129c9e0296f072a0036dd101076e41cf900b7403052a46d02873065e81c78954b40b0404a30a7881f300a1c49d0283d063f018e26751c1f7427a061a8406c801a2e07cd81f342fa236066a81db600b9403041bbf06ff61b6cca812fb0128018f907dc418b72716720619c286800b9433041cf218bd84bd2d49a41ea226c4261f008196c06ac9ec81eae011f818f707dbd9c018650a0e0025949c1069a88c49b01dbc00b9303041be306ff61b6d0a812f50028bd47a0a0d028620a6e46d01cbd2e5063a41f3b06ba418bb0a290eec1bfd06bac1bb9dca9309041db822d06591ecc4881ea8001f7c060dcaf818b72f006dd5c0db42180402ea51c100ba4270402e509c1063b41f65062ad9063f5998183b0ed870804ae81fbb07fd41f7206dc8506ff84066e819b8066f9380db9eadde8fb91a8193e1e80fcfb9431904ef55ce5950c6410789929c1a64062c8ec8037206be41dff011bc18ae2e706cc802e8c841074c41b6d0639c1f3f06295980183507fc0d06d9c888193b)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x147e778278013d8b9ca995396241d6936f08643280450096545059e6e590c2410854328041ceb4bf0a3f11e5dcc9cc04ef4f12e26f8073f018b00a7c0a8502514eb206992bc3b6a12016bc0628c03b6a18127207d901b3c66f0cb4328041d613673750a2d00219500107388cf49d8307b8028f747462976e7bc076c01f3806c889e4fa8036a4cc10f127927a005d41af206781aa59c8024aec228dc42a680a3f828ec3dfb18dc1a3f06fbda8800a4ac292c4e900cb944040372d0c1074e81a53ae56d0ca810a943280428b306bd029f400543220402950d4100acc1f7b07dd428724e663a0a2c01cb50029244e107ec8197e065f0ac9ba01cec460062d01fa6064f8a9818b207e88187c0a7802a3f2bc67b666141f365f700b963506592e4ec10a3c40258c881066bc307294186462b1aa068e41be347c17a320067cc00a4812f428a32b82ae6e4073a10f018b007e881fae064e8a8818ae07df818780a6f02a3b3419ae0618c60a3c428bf0a2ac014c40415f97be07d9c1f63629068dc19e106f84329d0a0117706ef8584bf69f6d4e810779c02d940c106fb81c722f92f80028fb4b80a49caa429b7066a4bfdafc1ce3437062ac1f7d07ea4193527d07ef829a8062a41f79061cc02d94cc116c637073e91d41cac060d857380a3841eaa06b80be403729dc10cbd41c6f071de596cc2c14fd 0x147d2680a3d5584fc41d6437c066801ff20819ba33f72b078e01d3e074f01a2a23400297353037b065fc1ff1064d47e828a80eca7380428eb0a3b5a9d3b139d3b7b2bee6c10a7f08e43fb1ce01181e60965db4b054db1fb65a81073a3fb655241369a7d952a0400a5acdcc197707fa4192d965b40b041c62073803ccd9800a5a529418f707f9c18e10639429306a26a50a3b06c019fb1ec062946b01b2f5c7f41a7f06e9c18a100bd900a6f450a3ad4ec30a6e5c865b93b05a901d7507de41cf90a0e81b7368292e07bdc03835390a284a07ea0292d06dc80194c98107de41a6b0029645213029b92f2728074b128018f207f894d56c8b0a2e4287f063e81fa6278069e18dc1f7606db8bb8920292b0a4a5fad8f41b7000b652505cf82a237ef23b2ea063ac1b354a70a3c068050a8e41e3f0689c1f690718c1c6107ec4de81bbb2b565b432a072a74cac1075c424b8013f41d7206ba8dc8bb0dd01c640a3013f018684b608dccdc41d71068941b7b07eb404fb07b375070d09dc1e2e06de89d01fae0050a6c8badc841eed07bec1aff0a2e8bec18e50a2b004f91030a1dc1f7e270069c01fa60a39cfe8ba98bc1f6e2e6063a029ab07fc81dbc07d909a8fd803ee4d4147f4f407bacbbc1afd013dc293a081ff00a6bcba1bf81d22476063a01fb8581c59f066b14e4067913ac28b507ba82921) (cond (Nat.blt j 33) 0x10a9a41a3f175637062844981ef9062881ab5874cb3b05ac11ac283a07bf958c1c3457f4aa4a90029ab568570077f4288324a061edbb41da1068d419fb068955a95914801e3f3e007184056756f077f3ee594a410a5b88b4010c84012c1f6c56618707bda596e52c1653f01afb07dcc19e16a038ca54e0e8d4881ae306dd418e90bb26d063f49bfb67ed2c1a7d942a0400a691584d0a5a4fb01de83ac066c028220659819b20a099d0a88419ea1262281c0195090100954240656d50a815ef3ff07db41ba1219e81ae706b94df418ae17d06e9c1e271cdb028e44611a70c19bb061b81df300b654504282e060b01f7606ed06c138c00a5fd2ec484015084c100543250436d94e01066e0282a43f4ec4e04a44bf06ec800a5ed4e140fd1ff0094325041ae00629cf881dbe3a2066981ff8078f81db8075901c645bb95b642a0428bc0a2e81aab37a062ec8f400a5e14d510a7f41d362240a8e82aaf07cb1ac41f2807cd81cfe07ce1498c868107ccc1ebb0aa89acc28f20a3c019bd066a41aa90f9362378079b41ff5062e47ec29be078ec1d61068b48ddcb01b6136407da48fc8b819bf22d2250029765333c29f7074c9198293d07c9820a3e4e1bd074f819b873a3b2066f01ff40f81f90029755320a4f01f2539ab9ac41aa7062dc1b3f0053210041e340a9d45c028ef7ed0a3c42aa17ee (cond (Nat.blt j 34) 0x14fd150f03b618601068a81af25231419335f9065e818e10648d6b01e41c52d403a1d10106e0e84318040682a2f0a8b4352a079c57d805bf57d016f90cc05bd5b9016f01a67016ec1ae2016e81dbb016e7fb6a5241016dc1de4016dbfb619241016d0dfc05b3feda9290405b1078e005aefeb95290405aefeda4290405ac079bc05ab07ac805aa07af405a907ba005a807bdc00a2acd0029e84240028a91e00029e73ef002a7a3f60028a600ba9450400a29002ea50c1002a3800a86230400a28029bf57c06a701e01a029a44270788cf9c19ed0a18419eb0a0f419a1595062c5700fba9504307d902a7a070a01c381818e5061fc24b40a7a829e83f04e5078b16c400a6f55e81c27141a1a0096525041f62070d81d41c787fa078f140650a6850901e203e4067a0283a3c2aa6008741604efd2e419bf06a9d4d818e8062e060084314041b2a0df9dbc00576064581f2507b956cd5b829ae0018bf06ca019f67e54ae0e8743804192b0029b65730a69c1857e0291306f7c297b3fe077e8ef819e40a0e019e20a0d0197834c062a0e06bb212994e81953b20b041ee04aa4b1064a169c3a1952010fe8748054e118819ec3f6dcafb9b0428a2e8fdc6a0613194e81062d4056b0a6b992c19d70a5ccfd81df23b6066f02830066e8282c065c051018a00a3ec2967078a82aa07ec078b80372ccc1 0x42a2b18800c3b00a4b03f0197077c06d9c2a2a07b941c6f18fa802cebc19e8067b819f80a4ac2ab10fb0ab9c198036dc98100d8722041c2207fc01b82a271518f63ae5a817c1803265065b01b6307b841c6b659321a04f9400a5f818320685bd06fac00acfc1c95d81fa857514ea419e80a4fc29770f547146056c072981aee06db88d97c5aa9b982a5b901b82a31073811c0cd03214c2010c1c7f009641304cd8dd88ec1eee06e801cf00659d9901c601fb1b91bb3701ba001ae3072ad5e06c000f10e367a0e10a7f52801941c81a660699028ba0a2d819fa0b56340b0061d81a82bc2b8192a0a7c429a507a0ad9c707e901b82818c9b8a596c82c10a7a829e806ba41960581b3b43a065912064d02a280a7d8288290021d0d810c79d50ec86c1073cc79cba41ca32ea2fd001b81a600a2c819f60618078d4c6c82c10769c1b6b1e0432137002f42bc3ac2ec29f747a7c1b01a600a2d01a3e0a2c019f40a90a806490297f061c01901dc1fb80aa62e0abb8c07206fa8029949410da621804329886010d86218041ae200da964052841969301b3b064e8192a07806d9c1965065bc41be060e86fcb85ce988681a74db2b04bcc006f8818361b9060f9d0e98ac11b6428a73db2b0400690acd82c82903802c029ec46f501841a350a2a41a330a29419e907e07d063e41865641fc2ae3064b818e8))) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x41c79072bc2a720a8b8a9c1ee70a3d41e610a8d81fb506fcc06051c2bab06aa003b619016630a1d4bbc2b7d06cc41f27070cd6f41fe132007fed7b41d2d074dcedc3b594601660066d594f6cac166a0a99800d4069e8024292d0090a4c803c297800e0ba00e0a5f803429b900d069d40301a7a00b06ac40281ab200906aec020297f0070a6e001829ef0050a8980102af10030abd00082af701c0ac0689c19ff0a48524168d09c1c350a08c2a3a34907c842b74141baf081c7507c8d89d8a406cefc29751002590cc15a7067f4e5a106eb50941c330a0842a381d9a41eff47506c8dafd00a4e929419605a837e653942b047c0283c07ea1c856fd9e806019fb311cc1b210c19630a6f0507bf496bd1284a4074ace3bc18283b07c8c1af906becaa8193f4a33671edd8fb96a055e54989856b000c1efb0adb871265819f9292881d29471301a210a3ecee81a230a662c26e065880150c80106dd0d894ac1efc622014067dc83ff070b41ffb0a8c91bc1afd6b91244a00749ca067f428f33b806884197806ec41b6f009432705ba9db8283607ef0262926b064fc1ea407a88193a36056707a995a02a23073c88c878c00054321041efc5bf010067cc446b06be5ad55dc1b79120fb95439049b18941973fb94329041bab00d067e82975067a819f80a4b42ab30fd46706406509db09a81ff4072 0x4cd428a862c42e069a8994292a0ca6328051c5952a4ac1071e028f60a6b53cee9be4ec10e500306a0697c2072060ecda019b9266066d01b2a064f819b60a2910c4ee81bec06fc0ec51cc29bb3eb06af02836065ac1c70001a820717326b6061c90c0007006906b8085e0282be50a0b83e17ed7f01d6a0c1b6a06db88ec2a7b541920b04006b067146202be30a0b17e4036d490100b5213042aa5073a8187e0f407dc81de467d0095403041ef90aaa8006a0640840aefc1af40f7070801c245f40a9ec00610640bb081b6707cbc1fad072f41df50aa88006870181e7c1841882e92f43d418690a8f42a270a79c28ba06988bf429b10aa84e9c1ce6071a01f3c0a0b01fe806f801be27780a9e4197e063fc00670635019560610600f40add41ab75b767344907cc41ff30739c1c69008642304282ac84db2b056c41d3f0759418775fb0ed64180430aedc19e366e07d982a755a15b1679fb93109041f3306eb42a225bb7730018920ef0618c1d380a9a41a3c0a5e41d3c22d061d01f6206ee1d7210e8107fc610e486c16b95b80a9ac1f6807bb99c4050c3840a5f119450c1bf708287d2f70ae941b3907bb41f2f070ec1f653286705f53bf019072c86071f82a770a8cc1fba07bb01e6601200ed874042979082baf1430140eb06c841b392f30a8c028ad00f695501aaa666460072b802550841) (cond (Nat.blt j 38) 0x162643e430323068bc1fb6071a000a70af06030a8c1b67062c11b819f04a84ad6350a1cc18ec07dd44854d41cab1330a0e4a88db828e107ebdfd5be5cac19640d0f4632267007ed4a859650c68142d4361362e1002b5e74a2a106d9418ae46c4a64ab6330a1c509802a5910175c864a04fe58f03902863002901e028876c2a86141f7427e06d8818ab469067ad28d2a18c0286e0639c1faa7263690a2f1fc01f700fc530072984b802a508c1071c5ab82b64278437fd86429058c58809804c19b84a98d21b690e81278279003134002135001c42901f1506e80c289621060dccc42be6201b3c06e9018a5463067944067981ca80a1a190e486c1063818adbfd0c6482c12720a0881b660f4528001b81bc2852079141b390628918019e2069d49197f82be306e84806df4183406880717a0a3ac28bf7a00a2f50c032990a010a1901b64653a92b0549429b80f1ba6f94b04006a075101b79142060c019fc5fa0c5d89c428bb0788ddf01b6507ed428610ef072958dc0309a45c81b340a3c09c0007507207b06ddd7c01c297f232b06b942a22001b41c420a490293e061841c28001e41c8a066241b7306dd528c1862211e4187a0096547050dccdc28aa62e072e824740c18aa0a0f0006406f211d019b906fd428e10a2d41e2b42607f9c1b3b0e94fd001c01901d87063181b91d81877435 (cond (Nat.blt j 39) 0x59f99f53a92cc5b81cbc078c14e588681001dcf1852d20e10b309a801a270e90a884292e0a4a99e84e85ad3e01e22079a92c59f000bd08189113713f06e851d02929001d42f0d0614040be56a6b61360e706e801b7c0a4a01f227620020b06a50022c1d3a0040e10720b50b9782bc1a604e106389280e80256753613313807d9428253384a5079bc1a2d0a6841bf9002ec2dc2e81c430ad703808068fd38018e147f37f0a3c99d8abc2974466111bc18310aa853c09cc4e81c260a5901d2426d0a7b821671352740a6801e70074b15a44f12ec00ba0700ac242b82e420bf0b67018300aa813bd2fcab82973063811f91941c250a58c1d2337e0a3c59d50fc9c89b95a01e6f46a0789528c59429a1467007282d9a0be06f0b90ad19b071d81c60070d06dc1f620e73b413026b4be5640a7b02bec27113a6e74b9567079b91a41e2c16500906d0c292707aec7e41bbd4bd0a0cc1a3c071b40182a52e40182c0361d0a010055028f30045428f80030b00a4a40082a028f8002d419819522a906db4a062d91d12b92cd8ec2879076a50b83423243b818f90a1b401504081002cc2ac19100c52a706dac18b44724ac4b107de44954e58e42877072bc4dd1841d3300643240418e407ee01a31071a8007e0b10a90620a03832a506da418b24704aa4af07ddc48d4dc1cad1353700a38d99c21908601 0x400830eb6b40032874e80030f707a8000c19c1e37002414b00085f8008775ab000966b10020ee16800307206ec40085a000df0a4dc009e0a4e80083ad176f003a030bd0bf06b3c2103a8e06f881f2e0a0e05a45881ee86aa6a66a54f2073912eca176078e00103a41a2e0030e9063cc0081ba50020ec063b40092a800bb07b4ca0b70b906524390800cb86604ea01a2a0ec06e8456a311d9c32d90a010a0c05841ee0))))))

theorem ok : empty (outer blk 40 700 41 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 40 700 41 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1434 : CC8.value h 1434 = h 5 9 10 := CC8.value_turn h 5 9 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1930, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1434]
      cases h 5 9 10 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,false)],[(18,false)],[(1930,false),(2220,false)],[(1930,false)],[(1434,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1001ac0372e4c1001a4036ea54101c00edc860406803b721010018c036e610100184036e6081002e4036a6081002dc032a6081002d4032a6001002cc02ea600101700db9720400b200da8730400b000ba8750400b300d98730400b100c9871040000004f0403b7190101700edb670405403b6d94101300edb6304010036e598100000023c100db9640401c036618410019c02a5d941002881e002a1d941002801ec0261d94100400edb57040000007f0403b6d541002c0036a5541002b8036a54c1002b002ea5541002a802ea54c101200d98510404002e6144101100d97510403c0325d44100d00b97510400a100d875104007f6c02a1d54100244007c6002a1d4c1001e9b009875504008e001dd8009875304007200a965604007000a965404006e00a965104007400c765404007200a76540400700097654040000003f0402a6108100000037c100a8745040100261d14100000007c1009874304010021d91c100000003c100876450405802a551c101400a954504054021d514101800765460405801d9510100c00a95350402802a54cc101000765340403801d94c8100400a952704000000ef0402a549410000002bc100875250401001d949010000000bc100765160403802c8414100c0052105040280148404100800421030401801084041004003210504000000bf0400c840c1 0x1009eae4c84241009e2a4c84241009da5cc84241009d3d8c84241009cad8c84241009c258c84241009bbd4c84241009b394c84241009aad4c84241009a194c842410099bd0c8424100992d0c842410098990c842410098150c84241004f83fb72a01004f03fb72601004e83fb72201004e03b72a201004d83b726201004fc3f6e6201006dc3faa6201006d43f6a6201006cc3b6a6201006c43f2a6201006bc372a620100516c0041710040e9003163002164006a038832ea6201004843fb71e01004a83f6e5e01003f43b721e01003ec3fb71a01003e43fb71201003dc3b721201002d032ea1201002a832e61201005d836a61201005d032a61201003b43b71d2010028832e5d2010028032e59201003c83f6e4e01003c036e60e01001e832e60e010059836a60e010059032a60e01002f43b71ce01001c832e5ce01001c032e58e01006a031d94e01001b032e50e01006901d950e01004d832a60a010019832e5ca010019032e58a01005f031d94a01005e81d950a0101e0cb932804017607653280401280ca98180401720c76518040170076541804016e076531804016c076521804016a076540804016807653080401660765208040164076510804007100fedc40400a700fedb50400a500fedb30400c50022c00a106900edcb404007f00edcb104006500edca4040000005f0403f2e801) (cond (Nat.blt j 3) 0x4c906b2ea5d424100de0cd2ea1d424100dd8cdee61d424100b83b6d9424100692ea59424100af3fb6d024100aebb6d90241005faea59024100adbb6d5024100d945eaea55024100acbfb6cc241005daea5cc24100abbb6d8c241005caea58c24100aabb6d4c241008a372d4c24100cdc5b2ea54c241005aaea50c24100a8bfb6c824100a83b6d8824100592ea588241009f3b6d4824100cac582ea548241009e3b6d08241004f2ea508241009d3b6cc8241004e2ea4c8241009c3fb6c4241009bbb6d4424100bf44caea54424100bf8afe61d4424100cc3fac8424100cb899bb6c8424100cb3ae48424100ca84a2ea48424100ca0ad661c8424100c9bb588424100c93ed88424100c8bad88424100c836d88424100bfb6988424100bf2e988424100beae588424100be2a588424100bdbf948424100bd3b548424100bcbed48424100bc3ad48424100bbb6d48424100bb03a2e948424100ba8acea548424100ba3d948424100b9b9948424100b935948424100b8ad948424100b83f908424100afbb508424100af3ed08424100aebad08424100ae36d08424100adae908424100ad2a508424100aca5d08424100ac3d908424100abad908424100ab3d508424100aab9508424100aa2d508424100a999508424100a93f8c8424100a8becc8424100a83acc84241009fb6cc84241009f2e8c84241 (cond (Nat.blt j 4) 0x404a5eda95390404a3dca95390404a12b6fba953904047f2b4eba953904042a2b2ba9753904047edc8753904047c438ba8753904047a43bb9875390403e4edb6539040362dcb65390402a6ba965390403b7ba865390403bcfedb4390402a0ba974390403b8edb643904027cba9643904046527aba9543904046642798754390403ab98654390403aefedb6290404263fcba876290403aafedb529040439eda9529040437dca952904043526afba9529040433268eba95290403be266ba975290404323eeba875290404303f1b98752904037aedb652904023eba9652904036fba8652904036fb986529040372fedb429040236fba942904036eedb7429040232ba9742904036aedb642904022eba964290403f722cba954290403f83b99875429040362fedb329040226fba9329040224ba9732904033cedb6329040220ba96329040338edb53290403e71fcba9532904032f98653290401f8ba9432904032b98643290401f2ba5432904032cfedb6190403bbdca95190403b91eefba95190403b71eceba95190403b8374ba875190403b6377b987519040320edb65190402fefedb4190403ad1e2ba954190402fafedb3190401beba973190401bcba943190402f4fedb2190402f2fedb6090402f0fedb50904037feda950904037ddca950904037b1b0fba95090403791aeeba9509040 0x1017b1486d02c1017a8c86d02c1016c4f9aa56cc2c101799486cc2c101791086cc2c1016acf82a56c82c101781c86582c1016f8c86582c1015a61d2542c1016e9c86542c1016e1886542c1016d9086542c1016d0c86542c1016c886594281016c086550281016b88658c281016b08654c281016a88650c281014d61e54428101699085d42c101690c85d42c1015cd09d94281015c4c9d94281015bd05d94281015b55f085d94281015e885d50281015e085d8c281015d885d4c281015d085d0c281015c885d08281015c085cc4281015b9085942c1015b0c85942c1015a9485902c1015a14858c2c1015988590c28101590c85502c1015890854c2c1015808550c2810149ffb6a564100cd51d3fb6e164100cd11cbfb6dd641012bb72a5d641012b0cd3eea5d641012a8ccbaea5d641013fbfb61d641013f12e3f2a1d641013e92db72a1d641013e12d3eea1d641013d92cbaea1d641013d12d77261d641010fbfb6d964100c8beea5964100c83aea59641010e3fb6d9241011ccbf2ea5d9241012bb721d9241012b128aea1d9241012a9296e61d9241010bbfb6d5241012f772a55241012ecbc3eea55241012e4bbbaea5524101190bb2ea5d5241012e3721d5241012d91caea1d524101083b6d9524100dfb72d9524100b8aea59524100fd6e619524100fe3fb6d8e4100fdbfb6d4e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x1013faa6d0ca81018be192a4ac101a921cea4ac1018ae18ea4ac101a821ce98ac1019fa1ce90ac1019f21ea58a81019ea1ea50a81019e21ea4ca81017fe1aa4ca8101ae19e61d658ac1019de1d258ac1019e99d61da54ac1017e619654ac1019c61d254ac1017d619254ac1019b61ce54ac1017c618e54ac101aa19a61d650ac10199e1ce50ac1017ae18e50ac101a8998e1d64cac10179e1964cac1017961924cac1018f61e594a81018ee1e590a81018e61e550a81018de1e58ca81018d61e54ca81017f1d654ca81018c61e50ca81019cd0dd94a81019a6a576c6c10199d1f2a56d86c1011eaa5ed46c10189e61ed46c1019851daa56cc6c1017faa1ec86c10188661ec86c1018ed1c2a56c86c1011baa52c86c1011b2a4ec86c1011a656cc8681017ca1ea48681017c21e948681017ba1e8c8681017c61ce546c1015d618e546c1018b17b61d6486c1015c6192486c1017a61ce486c1015b618e486c1017961e5946810178e1e550681017861e58c681016fe1e54c681016f61e50c681016ee1e588681016e61e548681016de1e4c8681017c509aa56d82c1017ca1d6d82c10108294ad82c10188a486d82c101881c86d82c1017f9486d82c1017f1086d82c1017e8c86d82c1017e2486d42c1017d9886d42c1017d1486d42c1017c9086d42c1017c0c86d42c1016dcfb2a56d02c1 (cond (Nat.blt j 7) 0x40060821d76cec101cf7236e4e8101cee1f6e4e8101ce5d36e4e8101fe21d728ec101b861f2e4e8101fc589aa56e8ec101fbd892a56d8ec10188aa52d8ec1017fa952d8ec1017faa5ed4ec101e9aa1ed4ec101ea661ed4ec1017e2a5ad4ec1017daa52d4ec1017d2a5ed0ec101ef57caa56d0ec1017c2a6d94e81017baa6d90e81017b2a6d50e8101ee1dd21d6a4ec101ed9dca1d698ec101dc21ea58e8101dba1e950e8101ec1dc61d658ec101dbe1d258ec101dc9db61da54ec101dae1d254ec101bbe19254ec101db1d9e1da50ec101e91d961d650ec101ba619650ec101d861e594e8101cfe1e590e8101cf61e550e81016b2ea794ac101b936df94ac101b8b6db94ac10169aea790ac101afb6db8cac101af36d78cac101daea576cac101db21d76cac1018db2df54ac101c92a1f54ac1018cb2db50ac101a8e1f6e4a8101a861b6e4a81019fe136e4a81019f5d36e4a8101ce55baa56d8ac1015b2a52d8ac1015a2952d8ac1015a2a4ed8ac10159294ed8ac101592a5ed4ac101bb2a1ed4ac101bbe61ed4ac1014faa5ad4ac1014f2a52d4ac1014eaa4ed4ac1014e2a5ed0ac101c854daa56d0ac1014d2a4ed0ac1014caa5eccac101aeaa1eccac101af661eccac101bdd4b2a56ccac1014aaa52ccac10149a952ccac10149aa4eccac10148e56d94a810148aa6d90a8101482a6d8ca81 0x1001872edbf65b04006485cdaea7d96c10018ffca9ed5b040061b36dbb56c10018fbda9eb5b040063e72a7ad6c1001866db6eb5b040063d76a7996c10018f3728ba9e65b040063d21fb5968101ef32fad96810018edca9db5b040061cf29f6d6c1001876c97db5b040061d2a5f6d6c10018e8c87db5b0400639818a2a87db5b040063872a7596c1001867ca7d65b040061ab25f596c1001868a97d65b040062f321f596c10018ba061daa1f596c10018b5a9db65a040062da1f6d96810018b487da65a040062c8186ea87cb5b040062c01871987cb5b040062aea72d96810018ac87ca65a040062bc18a7a9c765a040060c9aeaa5ed96c10018a60618aa1ed96c10018a40619661ed96c100187fa95fb4b0407ecedbf64b0407eaedbf54b0406aeba9f54b0407e6db6e54b040061d6a576d2c1001876875db4b0407b3a7db94a0407b187db94a040061c21d72d2c101a82a5ed92c100186967ea95b64b040061aa1d6d92c1019eaa5ed52c1001822a87b54b0400609661ed52c1019d2a5ad52c1019caa6d9528100183e7fa875a94b040060f1fe21d6992c101fda1ea5928101fd21e9952810018367f7875964b0407fa7f5876954b0407f3879654a040060b6a57ecec101debb6fd8ec101de3b6fd4ec1018f2ea7d4ec101dd3b6fd0ec101dcb6dbacec101dc36db94ec101ffea576cec1)) (cond (Nat.blt j 9) 0x4cdc1a003219501c8fdb6a0407f47e61625220fdba78056dd5b54c59c4036d95410e40628c187d062841873061fc186f47c6b47246a667a98b721a05617f2792662d90a814a86e9d2d4ac10cdcd74a97a998b632a046f000cb7438056f32bf6de810ca74380405bd161076421805d9000ca97280432a5ce014a5ced4ac108732180407b41307e90608418777aa4ba0feca8805eb57d52bc38c2c5300fca84043f2a1201065a0e0655a35394fd63d061c0186a061b81860061b0183c4696a16f16736670a97218040354c941984b53b045ab2a754ec1202a4c8601084321804cf42a5d0e01974b52b0421d0860146e73293b642a044b4046e76e97b632a0468400fc8708043f21c60142e33c6a00018bfcafdb9a040064dfb7ea628101eaf236e9e810018b9c8db97a0400648765fadac10018ffa97eb6b040064eb21fadac10018f6ca7db6b040063e725f6dac10018f7a97db6b040064cb21f6dac10019300649aa1f6dac100192e064a661f6dac100192cc87da6b040773c7dba6a040771064a21f6e9a8100187fc8db96a040061f71f6e5a8100187b0648a1f6e5a8100192087da96a040063f818f4a87cb6b040063f018f7987cb6b0407ff063ea1f2e5a810018f887ca96a040063d818f1987ba6b040063d018eaa87b96b040064a72a7f96c1001927ea9fb5b040064976a7ed6c1 (cond (Nat.blt j 10) 0x418bf2ea701b03198d15a9ce5486810b301bc18d8a1e0e58868106760185db41810940641a8fc97903faea2015e936706a7f900183e0f8062e4183c065a9bb9ab98d17a87815b802d949c17b5359061941e8d9ca066943b58dc1d0971d063839651a044009873104b86a5facec10647f4065001840321cd01317520a04320c4201006dd784fecb7610018340ee6a41b67ac401c4cf98a91067ac196056410183c12a5e00f006f060c8186d0c2e43f21ce013f946173f5fd59762d1092b906218721fb5e0018320ec6a21b47aa381bccf18a0f067a4193e56200feba404183962f1275bd0ed06c060bc186a2cfdd0fdcf57ed4558ac03aa594119d7c32194e01c7da65a06997acec1ba6532905f99701d8d0df25b6cac10c9653806d97acec149f893001dc32a5c6016761a877e007521004188cbd88d7ec31d48601c7d865a0419ba0f95af6b30c871080401d4400172700952100432a48601483f6a5e01c7da96a057dc900eb65507ad944241739651a04321cc60123727f00eb53507ad94ca417b10753218040c8feb6a0763fada81dafeb6a04321946010fd87180458ae9944241016e002594841719520a0402a58901eb65209076a7adac101ff019747e800fdba405fb5fc5a061f81870060c9fd480a30a107f0feda8805566a5b00ee466009852304321c86012bc72e0628cfc832148601 0x17fb705ccf4127510f2061f40066d81a750ff066bc18e25f213a063917e019c18e675cb9ac99998b17a08a07f0025d44c1009752304025d4cc106800db52304182e7b837800d65270419a00bd0096523041a73ca9db6b072a7b5ac10606b67f2260236067881935064941e03fb66201839521a06125486810cb841804f16600eb9730403b65dc10ced65fe3b04388186d0212d94e8197b653a04bf02a5cc60107d0843108041f42a4c4201437521a04ae3235d0e8193b621a044ac03b5d14136d501829557001d03a4cc90fbb594ca410018bf068d818aa0638c18b82402d94881065b81968064e01ab977f7f316b1e91e70ae00eba550438f2bfada810771af0ca65280418ae062c02a82e2a5bad6c10d965180529802619441067a42bc4a00062e1b062814066f5371d7b07ec47c0a407e09a5c0065c41a300ba061fd6cc032e61810628003f6d9416771ff1fd0610ca9748043b99b98897a06b8cc1d25486814ab6c025d50c10cb87180461e512797b654a07b5950a41d65fe4b041d5086017f1002cc321d060107d4272f187b654a04bf8014c84c10743218079950ca41007c9366800300eb9650419ad2110018fa1650a13d8f401ecc9db65a04d0c95218058e80061fc186912300b952704b0feb98805dd518403ae55417b00620a306190187f281f5df87063a4312eeb96529040)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x4d884898b12a8b721a046f83210860162c3ec1a4c8db74a046e564f55c6a002ba97b651a044d805f80611a97e66e02b85fe7eced65309047ccefc18c4897bc1900066067f41b68061801b61065c419e72201001d884015f5061ddfac32a58a0100196b070065b818c19e41fd4018819630668019b0067d05b81931661064d45c8021c84816722721ee1e01be2280ca821805b85a95f976dbf96c166a067d419e7067cc19e3061d83d1fe9fb85f80394c94136d2f1a8b642a04cc85f97f2a2d8ca814231ae5fd839721a06125c86811730ca83180432a10601a84b53b0469938aa2dd0e81174b74e52b072bfade8100ff8ff03803a3ae594e4163d06c8019ba0ca963807ae58ca41b96e53b041d8c8601063bc03819af6c1920064e49a8300d9651041a741236377b30e15bd3f513c001aaa2682819790678c1b2e07c839652a0529c32194a011390fc8728044a0485ca5946811697a66a05beeb6530904dff23594e810c8732804320c86015ac00192b00b9651049d09c91f82d858c4c5df95d000678c1926064a4192806a88e00ba5230402e548c100b7523044a418ee622071063b018f000b65230500feb658049c09b81a29067c819650a8064cc2c1273a6726381fe281cc18620ea0ef0cb521806129486810a144032d9501481b4222d0ed06b001a79209a003594941d65e32b07b5948241 0x47994cc18ff0e30ee0fe001a7806cdc19a66ba1290669019a80b6060060b9ca1bb9aa8ba8025d40c10e512c641ae4314c46060e4ca419ee0630cb8428042068c48c989878c0147f19a59941b7b59502410f00f112b0a97328048818e54ec7fc0066e42c0752c50197e69ba0dd0ae1a901a610bd1bb6ae066899807e46fc8ba5ed94a8172f6f3070069901a36427068c8dd418e5061a48887cc7b4f1f297b642a04f00feb9404f66b1610fe9738047d07f65d394ac10741fa1f95350019b2066cce065e146e236e2b267e6fc0608819b50aa068ac9901a3b0b71b56a8065f02a772a596414002594cc10096543041a18dc1a3c068b81a2a062f47c018611e506942900b964304de802e588c10a9642804d8802e58cc14bb6611f40a9632804f986c59887988818bae5f94ac11f100eba95072bfae6811ee1331e75290680843208040065ac2a83fad4a0106af01f01a2d062d06ca9d52b05fcc19a6067f08d59e4196d2270af06c80025940c162a1a94644b212600b962506e5b94ac1061e018ae53a2641ef1bf001dd20d9652804300ed965041aa40ab225001d0f4f0066c612594a81067801a41981973067b819fc068a81b75068902805f8196167106597b5944241829651a05128681a847f47bc7b487f56f16b54a065942815ea067de12594e81067c8cd418a50ca8108045886b103ec476) (cond (Nat.blt j 14) 0x1069e8acc1ab0141903a07bc186f2f3da9e53b07fad482410ca932804566e0e8001801ab00678dbcc8ec19e7068801a28061b5ecdd9dcb4d8cbf4bc4bad184ee4abcd24a94a844a44ac1b7a12807c06e06f06ab01aa66a5069f01a78062f4192d064ac8908fce52d261ca9d54b0765b94ac152f52d66b6690e5232963b52b06592d4ac1c4d963a04eb8310c86010c87438055e00601aa8066edbac8ccba45067e0ceca9cc85cfdeac1afe06bf0f67d107f03feb6529043fcd816068cc0069f159c192106346d5230670019b86be319e88cd506a95ba08c0b9803fad5417213ad2bf2f1066ec19fc26729ecdda5cb41aa0069e81a70069b018b10648418ff23323c00d54250489b21f54ec122bc87d54b0592296726a42372362355700690c432080612a5ce81c4d973a048af65f94ac1cafed9a04006d8419ae6b4099c08a47ac4d01aef7320f02f44840eb1280fc1bd065a0006a841b601ea13306bb81af0066b5bdc4d9cc43bdfe43b4bcdacddf418372819af6e3132066c7fad942410653320689c6227208f100e9084983e86ec1966001b3e069fc19ad6e1130331067d819ab77b2f16b1060d5fdc3adcbc3b5bd44d052263c19250f50f6068983d039c18e30e906acc3ccc9c3b019af0fc0fa00ed975043fb5ce0100d973204006ce8cac19f01469d8ac1921068da12a5ca81185001b380e6 (cond (Nat.blt j 15) 0x162f065b40060f068c1c63060b0197226663c06fe41afb0c7510804025944c10659802fb27a068fcbe41a7e00dcb61041e02dc1a7706bf41aed0cb65280419ab325109e9a5e700ea5220419a000fea55042841a633631b723f001aff071a819620718c1960064c81af906a941ab5124065b1be0197a00c87240449018ed0c96528043d003210801487f58b52f5c8401cc8401b65310904906485be5eed2dca906e1abdd2594a8196c420a0401d08481301c6672a426b6541090402550801729541a0432a50a017ec063f1ca00729531a049ec18b8778470068881d50ca010d29cffdbc6d950c241000321d1010c87428043a9aec006a844a84c07bdce594a811302756bb062c4006accb808fc1a242be068f49856b8247e5b60c3d018b8680063bde841ae62277b5001a222bc23f5ac06880ae0325c860106b9818f92bd23c2bf165068e81a6247b5b30f15dddfb6a5964106fd41ab12365bad6c1149b01829c7d964a0525747d6d836ec067b83658ca0143d003f1c060d1b01b9c19ad0d9642804ef805a376f06ae96ac1abe4c1c91feb532907fad502414eb4373bb1f217a2675a75a36e56e3193d4025cc841749321a058943fc6847d11f51c5c64c82811a3432650b04006adc18ea068ac1a33c4da93a071f6a4e814031cc86015a7569407dd595ce5086810c74218053a71f6a5281001a24 0x40062b192e2065f0a904981d80068a41af23752f407b07806ae4dcc3cc1b241790d2b42c83e83210c601588a48ec18aa001c6606adcdc4025d49c1072dc19e6009721304bc84b8dcc7e41aee3712f0077074071a16dd2c7d965a054e932bc341ca7259831f6d9681066ac3b41b2e00654350402d95141068f48ec18bd0d95438041b819ba654b21b05ce550681839541a04bf49d4187f0018b6d96eb4b041d908201feb4209040070ec3881ae17f4478c75db4b04bdc18b100db4250419a02ad066c8866e739510a0400729419b467e067d01abd3602bf066063070dc1aa433e0be2a1064061d98897c889cbd019781d4a9d2594e810c8730804aa838c01d0c0812a8475543620b052470468062a8197c516420a040071fc19ae067b89ed7f0025084c1621342dc186f2205eb677741bfe06ad8ce4ae1f701c3033b1e1069f4cdc3d8930365952010db6548051bf65bacac122606691d2594681653b21b043254c601381c6e4ed065dc18af516320a040060d51950f4150c8601061f818b4536421a053d4a001aab32e2ad5110709419e226f5e00659819b4071cc19a25f60093213041bf2060eccbc6d43a81ab20c754180431d50e01546321a0550d886c106294018c80c14e207532080431d4c60100c75320418a5531620b0403254d810c9310804310c4201c4d953a041d3657acac1))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x106807d06e063a81cb33be26417906d844c01a2014193c32b576c75d93b041937d93eb2b042a41a28749510a05b94017506cf5d254c6810b80a40b906894013444bd41b333b63350bc0b9077067626072b4ee08f81afa3b41734ee1429caa418b8572064c81802b7facc82416fd546320a04bddc6550281001ca506cbc1cc190199e3b23310b80b506306bd8ec01841cf706898188ccdbc17e01ca93b423a16f06bd12101d4bf9106f07f073a41a2206bc95db2b05a8432550e0106a80192027e001b2a12d28bb9b06cb01c01857d4ebccb82d42c81ca600ba96504ec08d81af23ac16b57c0738419325742fd064b8b9cb943067f02c369bacac14d8cc48c0063f01e402d084c10d9531805bd89e3657ad2c12ec4bd065719530a0418f6536420a040071e5206c8ce98c942b02a419d7601aea3a4541ceb067e963276e45ec5f6071f4ea08b84901b35163060d818267d9d870098741052f418a14a1063bc1a750fd273063d71f6552810a6067c802cc84c1070276007531006d950ca412ed56f001c73061a818b606bf418523002d94d413a122713c0a512637137f2fe0a2401ae337d381ce4067ccf3205ef066ec1a330fd06cb81b3e06c90021d09810bb26e123417520a048c8321042011ca9818f410bac3c818fcc7d953a061254c68107c067067a0006a941a77849632a0765bacec1 (cond (Nat.blt j 18) 0x1001cfd06e9d0a8ea44c04b5588f6419aa009653605794bf02a42f419db8c1b6d4272aa06b95d3aa06dacc932765968177a36b1a606f9cac4025484814292af1e4074f81d50c6011dda0ccc021cc981334317420a04c5d50281b654209041a24839542a040073dcdb001cc40815e9b6431090594ed0ac15e90b600b681b793fc37b1220ff073cc1b603fa06dfc48c5e81b3e06e852f8bd82b832d952014af2e22f600c952204182e0053212040314c941067d8031d4d8152b16d0c7542804031d51016b306bb71361ce8116c1786ae743952b045e00401b6f3f23710f80f5073a41b750f906cd042ec0a40cb653804bb01b270609c31d4ca01067e96a80073881d69349c01b6c3ef36e0f50f207398fc49dc1b333ed16d1ac06cc45d81aab3e1761009521404ba401d484812bf0d9721804cbcdb40194c9016e106d575c95db3b041af606c901a2c6be6e4634067d0ca4ac4d8cac8ae801d04081521541630b05952ccac1009541005ae032a506010639c19f70ff526430a053e018e4001cb606d80f8cd883a4398f949ac1b273e1072074a18cc1a370733640a407507406f065081aef06b85adc1b4016074aa41b81b3f0a30740749c1a3606c98f80d073dcac859c01d50c81743921b04400c5431042fc314c86010ee064f88004ed82a406ce8ef4cf038c3801b213bb20ab42a44b4321d0201 0x1061c0025d040100e1ec481cf5064901da70718cff88ec32a59201064fc1c74069f419a9071c12dc1af70698c186f4bd0739cfb86c59bc6e4fb06c80412d819220718419a8071bcfa49fc1af4d54e52b04193d0719354f94ac10768cfe8fc41afa06980186c1e806ef01c2906eb01bae43a4381f61f73fc087431805a850e5c868127f00972120432a50e013ac6a66e0061d90a418623f03f52092fcc9d743a04dd0324c8601319420a05a9432a4c601005064cc1c3a065f41c643be27406ba49d569c18f7075e81c363f1071a01a71071a81a7d3e806bc41a370618c036d94c1073846f81bb206fbc1bff06e90aa0182c2645781fc3a642e6ba6bc061c018724232af4203ea73c3ef2f6cafed7a075d394ac1001d301bb1fa06e841bba071a90f50ecef058c5801ecaf81b01881af97af37e38e80f18eb00254c8010649988b1d7acec1009432304de4c844ac010c84811aa321064f4c9c294ca41cd5c40074ac6d81be707613e741af42e243a2e01f51bf42a0672b906ed50e0edc4ec1b7a43206df01bbd20325d06010c9743804bf72365d2812ea0ba0e2843952b048e06e2d94c82411e3417320a0419aa001d24070f81b7542f06f137581aed7a300c8712043fb1c6013722b037006eb10bceb84c86b47b0bdcbfc600975410418bec75eb4b04025509c136b3e0719420a04cb439cddcf5f5)) (cond (Nat.blt j 20) 0x163206a99df864291e1001c2150be08955a50ec1baf3cbd59c41bbd56d073bccbcdb81ac1d2c070d8790ddc7941b731b820ab97fc4bc1aaf6f7062f4dbc007080e2244d5a0db50e4bdc1a85072a5bf9dd06dc3427062c86ec1dfe1bd081aae062b02fd9a86f01ab8066a018e4001cb906ffc88d211bf4019509411b91bb30bd5dc90941be6063e8da4456643806eb0bc99b81e204370685fc5fe1bd1d4c5902c1141a7f1bd5a3001cb606ff0f2f322056443606ea8a2f066c06ee01dfe36943506606f9018f8367181dea0cb8728050882d41b35062dc18b506aa41a7d5f95a1749532a046e86cd950c424106dddca50c6811b35f81b5001bf728bb87ed4fd0c41ba514bad99c1bb3077e4d90ef01848e8fe9dcdddd7d41aa55e1db6fe3b0418b206debfacc424106dd5bade859cdfb4d8cef82ccfd02d02d82ddaac1aad0710b8542630b04197876c578007dc653b42d360236741cfc00feb65041cf906ef0192a52646800ed65304ca0d8bf9950e41e65f43b046bc1bad0181f23f106ee019b0069a819662a73fb4be071dc1876071b41afc06c90aa0b5ba1d190881099ab0e3ba09bc018a6007c41c225c1a69061d419af071d8fe81b23065941c6c06edc64634bd3f02a606beca1ff4256ab2ab068a41c7e06aeddd419f1076c81cf42b7d63e52b04776e43209432180721358ec15f60f50ac (cond (Nat.blt j 21) 0x49b41b6723d6fd001c622660755aa3af3391aa0ac071b41e2d6f606cf01afe00db625044a07901b371e77f723b001c600735ac074b8db89916a11e8cdc1dbd0aa075aca8db4677b425790036d914106b841a31063e5ed421a84314303e7078a9cac1b3917e06c8c1823077f06ac6887a40070f9d0953218049841c1695088cd1ab54c9902c111094021cc54113a0e323213b7c1aff009531205ca01fc0060ac18311b172506e9404d0fd767e3b106b5a407491688643d27b0a20758419c1c3b7b01d4c054742346ac23300c743405950c82412350698023ff060c0182a1b406ce9bc0023906857d3fa07f288b0681bbc1af1001c340675a0074815f8036ea00143827607d074f0188e43a7abfe65429054a81bb03297a6459e0eac1daf2362c42300c7431805dac1b3d1af009543005a905ac1c46001c2d0708c8cc1895dcfd01e4036e9981070c48b44c41a3811ce9a881b34fda6209046ac5e01821719430a04fd40795dc1cf933922f57346507526e1743fd1682283b36e11b306b9c1aff541620b05ef9ce504281008b1b570462072070ac1b62006521305d9ddac1b2b2253f92262246bd001c26148a9956e4602fd07006c8801cc8481077cc021d09411ea0be1bd062f81ba206a99ce550a815a7001c22226555a90f10ecbe41d7f078901bb040bd99c81bbe09780306f901be2674 0x402e580c1062a9d8a596d8ec16ab3205f95f75f50f8071060a599c032e600100cba80041d2807ab41c79071de4c6d82c15b60ef4e33f76be063b82c41c6c4b10d87218049a440874328053c4025d0cc1063d5a9c990051aa018b087ca94a0598e1f6952816a40c94328046edaf65b055b01c78c9db54a0550ed82c1063e91b1e8aa76cca81070bd984000f653507d950c241070b018f677e468005074d80372e0c1004074d00372dcc1005064fc0101960003074a80081d2b001c732770bd0a636a5bb077c0f801c84198c44f8fa49a479424680be6b36ab727069d41b3d4c7a01b69161060940071c89d82956e8efcda43158c09f46e88d88a4fa04f56f81d3e5bc0604772b50bc075ec2841a78fe65329045855a4e725401b2d347d0006f2740a35b84aa4730ba3bc070e819e25a44e6465fd6532904e980071b81b49c82856d90cc2e0700b9535059f59ac1afb069b47a8400b43230402e4c8c10608c7882e4186512c067d50d04b4efdd8c1e039c00690b40d9a01a6a1e7069c10fdad98d09b81f56c90bcab403acc94113b06cf44f1fec4a84ac1a731e0067c4183713d432001c6807b5b4074d16c9646d26c5b03b533f2ab0b2075c41dc90788c4ccef88b09cc01d500811371fe1affe65409054f836fa141b22749310a047a002680775ac3b106323a0ae071bd1883e1d2588681))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1065c13f2a76d0a81001da96ec577641caa2eba9db54a04007a941de70ba37d0f0062a01f40372d8c15e5073e43254ca014aa5aa432007532204325cca015e0073d01ea543407ca8af81d3d849532a041c40254c50122e072e00254c88132800b65330418a21a20d95328041a03a1c86012ec5fe06246f12978195a073e0f301f9b821f2d9281204679a96db4b05f096432804b813553ac1975065e565000ac06df81a7e3c1822065d93a800ab4710054212059d81da5069f196d0ca81002a19258ca81071bc019509c16b246c070e86e138c1c7a4e4065200560429531a04acea76d92811c1c6b002887f01ca6072d01cb2a9db43a07b5bd0ec106dcaa758ca81653b40b052f01968001f41ea30680764328041a3fb590e41a94d63b06a7590a81fed6309052d81960001dd2feda64904fb65f43b059ec1ca52a7fb65439041d616a4066a14bc0073981cc1e621be2e996d0ec1072901a64c95db4b042550ca01181d3d6a0066914ac0073881bc1e3e1ba067dd7cdbbcc97a632a041cb6072801a62feda639049fd8c9da65a059f2e9950e41001e35072f41a8cb41e391b53e4065a89ec5dae994c241fb65309053cc1bfc0da6528057afb6bedac1072b804be27500191e981c3800fb53507b5becec1ed9fb5b065f58ca810ed9748040796076f41db706be81a3e067d019b4066bbfb594e41 0x4606588321952012219768ec10049d89dda5b06dcc0078cc4981d6e0e906e63007591c06b89dd01f39074901d20301af442d636075ff236a5a810904a2060061b41cf9004901f39075b0b06b881c2c077fd1941cae06bd1f93b7eea281181b2107cd01df0068dd6b018e70ed8648061976cec186da52a041bfc0c862180419ad066f400065434041a3365da94a041c26001e28075b83ed107cb81cf9062edda41cf576b073fddf41d2d07cc3fb694e4100da650042f41aeb0bc061623074dc1ab5070858941d395eb07ba0036594812633ee3460a610ca9c9325b6d2c12fc2d9768ca81073a91001d6807b909801aef0ab0c9542805c901a285af001d6607b888f801d50801ba654290432595201749632a04be325b6cec1a65b32b041ce5003b12ac2b81aae067b0ca0182e181ce01c0077e01eb6074f83ac2b935f7074ad6f57d41d294653ae1216d4641eba00d9654041db923546800ba937041ce3402b4efc5074c403b6994107d0a0076067a0584c9129c2a8182a97da32a041cbbedafb3b0400e507ac01df20e3062cc2a0d5f107494e4b7feb653904e9c3e96d90f8e3d7b81d2207acd1881f382ec075ad00a05b2077f83b61ca01292069ed6dd2884f080800e20c1cf4073c9976d0e816fb06ecc196d0640b5066ad3fc00e03d56aa071654db3b041cb706eec7c402d4c0c15019a8) (cond (Nat.blt j 25) 0x117107d8990a707e981db9078071e44d02e59f41db1009742104207d5621250fa001aa3062ec32508601c9da54a040076f41f3416c009854304f00ba654041f377b807591ee81d6e07ef81bb6074f89e403ed8d410a40761242c6f890da632805bd9bfae98c4241601de0066a48071a57841a75001e7316600dcb4304ddddc5da5cddcc41b3d071bc1dbe58b069d41a7b066bcc062b419c1d3920280007c9c5901f3100a8651041b297f57ef061071943dc3b61960100dca63043ec3d9bdc1a6f534076e818a9c8da65a041d345ba07b85da32a061b68ca810ed8548040261504107d9c1b3607198db9da01b340864328041a6bc86db4b05c004e41da106f06bdd6801aff7f77eb7e55c3b4307c99b9c3699520106eb09327065e01f6306cc81bb4321001e6413706d06bd55f81afd55fd48dc1e32181d7f07da83e81fd9841d754482c19a30659c18a5241ba329e841db011d9c3b59520106c9003b619014553400769c029950c107cf01baf2fc06cb43a4fdc9f81f22004c81a01f67075e9906bc01f6568d232579078b41af87f040c0c197e062801b7e09707406eb8bec0131078f8c5780f407963b075bc1d7906706bbc1af73c1f66619231078b0b0ed8718041960feda3290403728cc17780769c1f61065e81c6a0ed874805976a4a81071e01f3d0788dcf1054c828106be41d904201 (cond (Nat.blt j 26) 0x10ab006a0182a076e947f6076881b7a06d98613e0bc3ba075f01b347ba0a62418c1d00077e069c02e99441074e81abc0ed6528044ec300690e0730ba06d881cac06fedfba6a043073c41a7d06a8e996cc2c106da01c7e0a07e40e0001eae07da46841c01b0b0b707ed01a41d7f06585fbc1d7b7f1076941de91640e96ab076fc1b3d06cfc1ca96ad077859ccef47141b6f6b1edfa96a041df95f97b207c075d01e018e806390036194415f707d0ed852804017d079a81ab17ad33e638fed9639042a82c4007aa05ec2c41ca3079a01aaf141fae063075e4193b7e9075d5fac1d7f0778c4f838da941db906cdda9c1dbb66d009653504ee9ea98d42a14e42bc18bced9fa6b041d6da65fb3b04007a905dc2b5fe5f076a437e5075c5f9c1d7b076fc4e82fda841db506ccc1dfe06da41b35071fc1faa6a3076dd9a41f68505069dcce4180ecc4ac48402a58c411290a8535005d41ea27f706d9d1071f402550c410659818323a6069d1d997b4007a805cc2a5f85b075b5fd41da5076ec4d82ed9f41db106cbc1dfa06d941b31071ed9fc1db3401a73081ab763707113d7a5062dc1d67001f35172079fc4d42e99f81db26640a8071e99f01db006cc1fd01b6406cb81df9076e9a07691f801d6c3c1a723ae07cfd07e2075d91341b6c1c18ba08dfca9079d591bf95942c01aa0064f81c74001e7e 0x4e001e661f32c1c6b4b607f88cf9891ff41ef000dca90041e200c95308040254c08100543010432a4c201087430804025d0c41a94db3b04bfd0654c281110c8cb018f63af06fa96f001e9078ec1ef61ac1316e16f30789c3fcd073c4186b06e941ba106eedd06c85af5dcc18297b32d9d16a01ce5071f41c350679c19311f020507b918981a335a9652b30b058982e44b01a7a13e2fa7f26a30874108041e106548281064c0be8007ed81d79069d4fbaa76d4a8162206aa9952cc2c107ac1fb41af767e001eef1e2078d01e350f81e8581822070b87a819a2060c802d8c8c10618c1bb37ab009543405fb81cbc1a31286ea077f81b7c6b457f6b806be003b6a10107dc3fb654e4100b9533041b7507395ba41dfd281eaa06bc599819a10bc10036e580100ba9670460ef26707ad81ba92bb0e91690e7001922069a0036a58c10ed9628043b6592016e7069d589e592ccac1078bc1eb16b8069982e21b6d4a81001f6300da65105df69976d2c100d6545040259504100da9670403659081001eba1ad0e3060bc1b7f0691700f56b7077ac1b697fb06dac1fe007f89ae41ded077d42d01f01d41dab076fc1da7065b595ca07b654a32b041fb5072d8607a9c369486012b7065b41fe6073dc46f90fc065d41ba513b3bd57e06cdddf418f30a9078901d7f06a0e606606e0ca96180429802588441))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x16f666407081bd42881e78062f019722f2086c01c6e7a610e0150ad82c106a064b9bd81bd2bcbf819742ff0099c1c002d509417a240026506afc1e2b1a90609c026407c081af636006689fb8cd81bba6a2066d86a01e2a06098026307ad48ed506dec1ec0194c9414c1fee071981bfa06f89dfbfb54ca415ad00b6521056b802d94c410b5421807d94c824100d6533041aa67f67e47bc5fe5fb6e807e5fc63612d0ca741804536f94b521a04182a060a188803b69d01183b5d0601001839065bc6f654209061ed50e81062f5c2ec2eb00da0b9c8881b90e5486812e348187b064fd806600183406293d950ca412c007cf48c01abe00dca920419c1ca700dcb5305e9976656b95ed601c7a00b32050580a1d5541e37e06021edcca4fc81ac1c69095310804025500017f51ab431b30b0432a50201095431805e3a00943208040226781c7e5d9078d01c2606df0192c064d019327fc069c17983294c20146c0954218058ff72950a416b1062cc36be742d1064c8281064a8cd80641e2f071e418b987cb54a057ad50ed8ac1007f8758824a7766aa6352c585ea2a76d4e8106ff502b40648c02e4c0c1319520a057d41a6566c0873108058d41866001e6c1f90db521805000b53210402cc81c100b520304283d07185db5a856d01c6d4b807f90d81899ffc3653b30b05df9fd81bf4328063e8f5b4 (cond (Nat.blt j 29) 0x4d883a9bac1b2100b9325041c22062881afa06199ce0283d0a18fb63d96c1078dc1f320748d5b8287a3f66bc066bdd36d4e8167536f0ed84380419ab143b61ce011e617c063d0196e069c818b207c8550ee4ac1079df236d52815a5021f6d4e817322f47c7aa1f6d52814b273e06d8c027a2a208183e060b09a81ffb07b80998182000a842e41cf95640a1c01bf1071b57fdeac1ebf00a802e01cf8741d7c2c1bf077463f081974077a01aa44652b906b90f88cdc3009fca06fbddcdcad8f9c075ecea81ae963f67908cd914a73790a66ba48027e0b637a072e8186806fb9dc9ca41eac1fe182d0c984653db2b046a9d654a0538cfd1ca81962009ec2ccddc1cb7061941beb76f72763a073cc1de30769d18050700a9431b20b04fc81cc027906fa5db5c958e1ac02c4cfceb493aca93db2b041de00769109994ec82c10a5009c89d828270a0c41bae0ae060c8183006080ad9ab58d5c881d32073e01c760b8069b8197c06b818d99c059cd3aa32906428307a066894cad82c114027432b17b5fd96c17026b76ae062e4db48f0032926014c881e418ba23b00e952e81c1ab02ac8fc032700953100453690766aa87ca93a04026d0a5073941c717a9511060f429c010c408106bf6531090419772a4322009889a9fd01be0061801d26073b01a626a76a8066f06067071a8197006ad18b01824 0x5807cdc1d675b20a2f90e9c80187d2aa2c187b0719418e5076ac1b3d073bc28203818a977b070dc283507cbc2b81efd06306c3a477d067eccfc19f9143079f41b672e074db52a04af5ea41bae07af93f418f0001f602ed581f3507ff8c3a412507beddec1d655b00a2f10e1bf8187b2a8241879073b419f3075bc1ae5076a418a77796e706cdc3d01f83cc1ecaf81b3f45cf694a81001f3e2eb123501f330758d6b828ba4366fc061e4a987061dc1ceb07be41ffc070cc283107cadf3a0067dc1a1de419f1075b41ae30769ca06295ddc036a5c816a9141b626aa6e40d95218041b330b207aed9f65b0403b65d01001f3907fccb982e43f8f07cb81d3e5a90a2d50c5bdc18742a1fb653290418710739419f3feda6090402a580c107fd00372a4c1061f1db41b7876e6a1feda6190402a584c107f63087db52a05cf6d4a81079b1cdc1b0abc1838343b5cc60100dca53041f3b743961b05cc6582c184ca53a05990007ca8ae01fe50f0074c15ec02e5950107607b94286806fbc28720a1b960a9601e6b079a41e65061c41861060dc195fccd762075cc2a89f01b2506cbc1b6d283d0329c86016f4a7db52a041b290eda7480460ed7408043b5d0e0106db1d0ea4ac11a5769066be132d4e8172907cbc182a001f222af0e707af4e0be06e401e3d7eb0798c1839075ac1b2700b532507276d4e81)) (cond (Nat.blt j 31) 0x107984da52a041afb87ca52a041fab0c1de4064a00150840107be40067d81afa076c01f20c8da54a058b8007e8428f632e16607cf01da62090a3bd522206799be47fc1b725f10a3f51e5cfc19380a707707dd8283f06de01b3c068d17074b81cc7501d76067d01dae4a687ca54a041fa6c8db65a05e98307a981e7e85da62a04b98007df428f21620768841428eb447ec1b6e1fe067897b428f947573b064d01b724fa078e81d0c42014fe0028f007de4ca05801da00098533043b614e010a39cd1f706dc01a64075889901fc1bc1f6e0a0dc1c6e0a1b01f665e90054213040150844142b541a041ebd07afc1aed00ba54707b6bed2c1063dcac41ee195da42a0617690a8107b9e1f254e810ed953805ddc1ae507dd92bf23659681004cc1d735be0a3a9b85394192707584007db41f6a2fa06307d88282b644c81d725bd0a3a5195cac2e45062a0ad48cd61818b40629877316b97a6075f01cfa06bc81a2010c00dba56041c79060d7fb694a410bc07a981b266b86f20a90689019a00a80e7001f6a2f712f06007cfc1d6f5ba0a399189ca018a52b24c18a3071b418ed073dc1a25067f41d7906bbc1db30a0a16062c5e8dad9e89cb80194c8c122ffed632904036d8cc107c8819c2801b6c6b46ee06cf822e50a5068814ec291e8838c19ba003694c60187da53a054c6d82c10f7001f622ef127 (cond (Nat.blt j 32) 0x418dec5627f06da41cf5001ff43a26996c1ce60a3b87901cba0a2f80372a1810e000feda50428f000dc986041a8f0618c1cfb062cce0a280287a5a207acc1f2936900a5325041b6406ac01f2200fb95507b6bed6c1a96fb5b0418b333b7323694e814267ba00dc9530428320a0880321cc0100c874205d067bc197507e8dd8ae590ca410f63aa5a81012181d280a1841f627fd06ca036190e01010372076881cb60a2f86d01caa0a09c28e27428ae00dc8730402d94941076a036194e0177d3c9afed94824107b801da40d96538041a2ffed962905dc1da00082933065005079c801c28280060a0e401428600040a19400c297c0020a5f4007ed41fb60a4acd8c5ec1dbb07dc41dbd6260a4c82b52b9dd02b01fab0a1d01cab0a2a41fa340287f347e4c281fc03ee5941ed8fb6b04bf3b7ee6281c8d865a07276196810d86548041d6f0c8543805dd52d1dadc9c1fe574c953a04033a0c7071f828c1fa20a1ac1e45c818f6063d08e1dc5f981de007590187806e91cd03f83ac361c42010769d6880338145c03dc1eec07b9818f4061d88d8033711fec280287900ed984045b81dae075f81cbafed95490418f52334a4063c5b43107bbc00a3f01fa733407d07df0286507ee45b01dac5f70a48d1fdd94e0f307d88f0a3d5b0ad272228064f819ec6ff1c1ee007af81ee207180fe4c941e2a0ac 0x4b061b9e89309f1c186c2b7061f818e9274201e2146f476074d55f57b11cc1f771b100283507b481d22061b8b0a3d403f2a5c107594900543270428ad2ed43006a99a9327e59681061b4d073c7ed95024100283007407b076069d41d61067ac1de707a84564186606dc444703ab4200a0d95a019ed074bdb911a41c7bfb964290418be0c8643804af567a607f8c1c7d067cc1b6300282d074f819e85818632803eea54100fba93041df600fa943040259084100964230403e591016bb00fb967041d25fb654290419e20028230a0881bcec41cf1060f5dc0183c063bc1d35076ec1e756fa22c0db6538041a34069c802594181569076bd1998901c67060f579cffc1f3d2dea5fcc6d82066e4df45e81ded465010f8186917c23f46106ad8008296e0020620a7001ffd0693ab0a39c1cef6c28f71ed2c1ce30ea0dbd01967065941a6d2a9060dc361cc6015e1076d018e87a407ce003a9073b428f51eb0738428e5243a082a7076cc1ce97e00860a7cdfe81bf307100ea0198181f061076c81d2c066d81cec0a3d07a81ce00a39080e7079b01ce8060cc1c6437206dc84060c41b3c60292a701cfa6af4347e80719828310d86218051068fd5643952b05dc41fae071a019be06cb80079a41f6f07194196b5b400e901881ce80ca881e680a3c07981cbc0a38040e307390182f07180dbbfb619641)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x41a3b3aa86db32a041abe3230028750bf07942307b8402e540c10a3ac1ce0064c0287b06490c9028af07899db81e6c0a8c5cf9fb41bba07d181a01bb6062ac1fec0729819e686db42a0400b94200bc0760a4cc1ee4078a81d660a0f9e065f819720a6b01ebe1e0062d85fed542904800d6543041a2e6e077b6ef0689828ff073e0d4428e7064b019246ee072f02877061dcbbc192006e901c2a320073801c7c73a06bf81bb60ed86380403fc0a4bc1d620a0e9a065b81d7c065e828e90cb54280402d950c1fed65490419690a5c0006e0a1acfdc2c4180bb018fe0b700fdb6704292a074f42835541975078841ebbfd654290428b949ae1dcdb9c51c1bea0c1ffe07482e5bd4ec16be00fd02c02927074e82832481966077e01d3e0a1d5cc018ac66d84a963a0400a1941d7606881a5ee5bd52c1061e81fbb0019828623f02244a00087434042922074d4282d738074fc18bf061d8d06584297b077e5db028f0fed520905af81eb26bf6b02e2063d01eac0a4d0282e00dca91041d250a9643805acd90ed42c1431650b041cf2a7db64a047c018a40eda73805d2a58a8173a921a05ae01c640029b03bd0a23e50a30a3e01d2b0a08c30658c1d697a6079adcf41d2507aa429b406a9dd8c293e074d59dffb594a41061dda80287f0a1bd7f15f818723af07fe800a0d990a10759c19f10748c1ded 0x17cf77f07643180402d4814100b5207050c5482c10aaa81d8c4201963b21b04043f0fa0a2c5ea170c1daf0699c1b23079d500a4e81ce1003d43e4296b0a2c10f81a6e7a7076b8e9819680a1f0192e581d381a900b530504223e0a8f81a370a4801ea70a9b01af50a7a41e6165f50182818e2800f30a2b829690f743c0f80a8f41a36069b1e941dac3a406598287a064b028ff07a982a6b06bd08bc1f620a7a01efa07981e501d36063bc69d84dde018276b534a009643004407006bfdbf418e90639d3b9a89ce590a8106dc81b740758990ad42c16a84f02604ef0028aa0f44387746b15c1ea20a99c1a386b27710da9638041ae506381ab81d6f063942821073dc1cbb067edcea50a81a7db42a041b800a5850d028a677d301d2e062b41da40db643804dec193d0a1c41a01af706fedbd41b69061dc02d90941062f9ce588681072c400a4f428a20a60a8bddf13d46a0de0900643250590ed4ac1068d81d3687db64a04dfc1b632fe0a2981c75c8db64a041cac72b84db62a0400a4dc287c0a1f438d0a89c01a3a77300b6503041d23075e4dc419330a19c28ec0a0c4283f074cc1caf068fceba592d4ec1a64b53b041a2f6e906a8c1bf306280fc4de4fd61f699281701aa433f073c8286e06190fe800a1dc2f90942f01ec1ee3101e6f0a8d028ee064cc1ce30a1f819273270c282d0a0ec1cab) (cond (Nat.blt j 36) 0x152407f80052307f840522fed650904052007fc804ff07fec04fe0a0a804fd130013f0283a006d02923006cc2926005bcfb404f00cb874804016c3f5013b432e19201005a49b004ea0cb87380401660f4006b458001ac0da65380401aa1a0006a418ff006a018f8004fc98404e00cb843804013c424004eced8013a0ed84180404bc0cb731804017c7fc005ec1fc04b64a6012e8036e1c010029e842300292d32000292c6240029e52ab00292906080012b33800292800ba9470400a49402e550c1002a7c061c8016e00d653404016c00b653404016800764300401614ed0059801d50c010059401950dc10058d8c000a3d9fc000a3c802dd49c1004f401d8c881004e07c8013700b53230401350ff004d02f0013300543220401310054320040132007631204012d060f8012e00b530104012d0e73f60b70a29ca7ad075070a400a38839849c4b152710a3a4293307ae82a7f06ca01bd32829390a4b428fd065c81d2e37209ef0af01d0dbc1c2806ca9eb0fd428a6004a828e11280e54c1b8186427930d073b41cf50095200042ab6060e41c721990e546c107bac594db18c6482c186db53a043218c601004942fc50af221b6d5281201b01ca4003f848828b94670a5d02f448ca1e51e000db542041a767af076d8eb819700a29019b8064d9e075806c4a0a4a41eb00a9d41afe741831201a66 (cond (Nat.blt j 37) 0x7236992816a4062f83dc8001bee1280a412406ba029fc06ba829fe06fa02aa10a0a02bed0790aee868cefc2a3716f16c0bc0e0c96db5b04cecce329b6d6c10f74081c1be407692a5b6d6c107fc428ab07b8c2a230aad818ba0a59440f30e10e94ac10669400e007b8c1c350769400a58a136d4a812a50a4ec18001af2610bd0668403300c964380432990e01201bb3a6db54a0721b6cec14ad0086430041d43b210e01c8eda6a0400a9a82a3a06abc308013c0afa428e00a3e059000670b70b6105842c83b218f6cac10a3c82b618ec86c10690eb001902cc2fc3218ca0113e0a6b419722220af9029330a3cc2aa2643921b061976cac127d0a8631950b041e3800980183b0068fb3eea28100685683b7ee9e81015f94e4057ded9fb6b04017c57b3f9008cb1fb65a81015e07f40577537007a95dbb5fed6c1015d3b5bed6c1015c81aae015c49c4057006e98022674d953a04022b06fc4022a87b653a04022894a653a04022684a653a0401fd06ff801fc06ffc0222070980221060fc02206fc007ed4c6c82c1007e01e71007e0c5508281014f01e74014ec1eab014ebfb699641014e3fb659641014d81eac014d5380053407ad0053313b014c81eea014c41f31014c3fb698a41014b81f32014b45a8052c07da0052bfeda42904052912b014a01f740149c780b9c052607ed8052507efc0 0x1c96d65b0729b596c187d654a04036d8d811360aec21f1952811390a9dc1c81a93e81a428ee06180199d067a403018028c2bfe06fdc1c2d1670e316306c9c2a3b06ca42a3d0709c2ae00a19c2c2c0b80aa0f10fc0abe01ef70a6841ab017f1c1c25062fc1c7906aa440fb0610c96428043258ca0107c8c1f256819e6001c220aa9c5f01ef40b5087d07ac19e512007a801882ac4d41a731ee1f55e82300e1071e01ee60a9881a385ee015f879c1cbd0096432042a2e06a99aac183f1bf074c01d3207c8078018676af3ff6ae006682903ac2af20a5ec5e41c271610bd13d06c842a3506b9c3d81ef136200ed655043b81b220a8d81c200aae428600b0942c725b552c1083cc7c46f81802a2b57a002bc4f4036d4d0160fd02a6c0677de001c2213c0b813806bf02a3006ff02ab50a0f02c210ad0bf3429e006d9170f9069ec19bd3910a0e0192b06c882a6b302a3a06cb02741a01af4002a390a9a81d90c2011ac7950ec82c1543b10b04c0f10f31300738a9936cac10778c1e21076843f88cc037219c17f1936cac10fec878043b190e01ecfda6a0400a0b402d50d410ed066c42866fb54329042c82a81b9385b22b1a1074f61b695281b54310904292f0f4125077fc006fc84b02a04a01aee0a888606fb02be10a9bc1bea3e1f2592811281c1ff7ba64329042a390a8a02ae10aaec29c28f4))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x47b81b37070b41aef13e138963b41b041da0065ec1a3c07fd029f6061e80079ec1dbb0a6b400aaa070a4e848801cc8501070d47946d82b201ab0acb01b3f06d9c1ff10c1a2507f9c1c65070ac1aeb12b13a06a885ca996d06c1005cc5c84a05bc2ba10a9f429fd0a894206ba418752240a7c559c1a37132075ec00a3c81d780a7d83b003ed9141142fc6002b7e0a9e87806c42afb1a60ac9c6a90dc1e240d95428042ca70a7e45d01b391c3fc980186506cadfa01ae506cb42aa1141f35061d41d750a7cc3a403ed514197da42a043843b65ce01009e2e99502410b7167006e41cf906fb459439c1abf130062a1a8c1ea107bd41ae1002c330a1e8d1ae6a71b91a9073e058430aef84943fc3844a86bc19a0070b81c2c3fd0a7808d46945d4010c80c10a9bc1baf6e406af4fac1a2b00b0a1e12846a89945e158058c2a201ac1b70043213041cf506af44f4699a902c301783ad06f841bbf00b5423042a6e0a9b048c1ba406e81b84816027d7250a7882c42a76a97db4b041ab806ae464340818746e44313b60ed13000c65502816e1654b20b06a536cac112c01edc1a227b6073f049003e21a50a1bc4903dc3c81e7d079fc1d2d074bc1bfb0618cefc1ab30688400a1c02c350e10aba41c36070c05c03b05b01b3206cc02a660a99150690ade8a17717106590037194c100db65104036594c1 (cond (Nat.blt j 40) 0x173e00306ea80081baf0051b00041b00030b2a80102cb40040730030a3ac00828ec002b6e1440aafc1bf306ffc2c2d16e16f2a400b6541042bf7d5eb64a0401e106ea01c3a0a0b800ada8c201b7d082ae506e94282f13a06cac4fc297706906b0032c8942b69222071991e41d6206a0b3a81b2a062a02aae329541a057ec18f000506e8090ad9c5ec5bc30a0b04dc1b2813c0a5d1952d02c1067002c67066c6e5950241344e46e001fc1ed7290ad8c6906c84cc1d3c0a0a07902970066bc1ba6065f458c4e02aef1b71069c206de15c8c071805ac01ac865db4b045d45a41efc076c81f3207af95d81efe4e0001e31077bc29ab0a6fc4d81eaf1b500f1b10aed82ab21f81e97250acfc413f06fa056e20c6804bc1e28077b01e2e077c82824076c029be0a6a81ba21671350abac1c3c1b40aae95b81eae1681a91a3865da4b040342bb40aac06bdced50a8113c06f94325cc6016be071904e4680025cc8c10aae41be10ca7318047b02b391b006dc85070d85b45841daa963b42b041dab873b42b0419a372147107ff11c018a2652b40b04006da1ae01c3e0acd42ab006dc01ffa17e062803068b82a3022f73a642a055c44cc4f05e83001b66071b01c3213213b179a65b42b0400aea02aa40acc4b1b20a4f84c44981bba184172085062801aef07d801fec00293d12514317106da41c3912e175 0x428330b0c42b2b0afb02d370a8b45383082b216b66bb6b73c006706a77206de01ebe0659deb41bfa06006e942ab8073901cea06dd8ac4192207fc829ba000250c941075981ba01ef002b6a0ade89843951b041d642691ed1bf0043210072536cec157701c0ad982b760a0ac2c290ac8c1e2d077ec6f06d8417a0a4fd3e41d610acac1beb1ea1aa22406dec29371a11270a3e429b384c963a042bbd07ef02b610a9b02a6606ef85ac1b3b87da52a040742aa206dec28280b0982b201a606ec802610c4118021d0d811028ec0a481e840325d10107ac43250c6010a9c01a690180094324041df21ad0a9f01b75077881a7906d99a99da8193706fa896200ac8820a3c02bb50a9902a3e1651634292c040c0adf028210affc2af90638834e027836cba65209044ec7ac01ed06be831ea13a1a80a8a402a588c12a600c00a652506996c86c10a8b429fb2a306b9803c94e67620a9d01b6d142b7507fe82bf80abc83b83903c04f403ed95411b44b84200a90abe44e84d1d3694a8174da62a042a390a8a42baa27f0a3941ae21e500614b38c07fd82bf40abb88a9c8c2a7eb965429056f48908941d7306da02c7c1e0085ccad0bf1e902a61068ac1b7f17a1307607700abd430a3bc2941b391b00a64b40a216d7644b1009302a7c06d9c8a089088c1c661be06d942c2517c0097423041a6f076cc1c29)) (cond (Nat.blt j 42) 0x11e874db63a05710906bd00365d001070a0036a5081002bc2ab600b52130501bb0a9e5ef41c61964db2b043b21d2013b91b61ae0fec7480400a50aa06184025d05c11ea2ae066981be643f7b80b1d88a81e62076a01fac74d962a058f41f7373b849621a047cd8cad42c106bc723b65e814b80ec8418041e6184ca93a0400a20b0802aaf7b8064d0d3097b5066881bac070d402a591410a7d0a0a0b01bbf1444730750c1e3a437439621a048841fa3007d42aa61681ab0ada801ac1a20aa941ba301d36d8a81a74b62b051b45fc007507a27207bc41bb50c843280488c19312f5070b0025908810a7ac1d770a08c282506ed98b407bd06ae41eee0a7881bb207fb08859941d70001d90e594a816e306ec06dc7fc1ab70a7801d6e07fa998c00700740aaaca9021b506ebc50a4941ded06ad82a3f1fa281efb7a752b24720006f07307206e0a4b01a737a2070981bfe06af81dea0076412042a3d964b21b0400730700aa9cfbc1bae2a03a40a0ec2c390accc6e41be5581bab1c025d0dc115e88196f5264e0070882928439651a0590ace41de50a8e47d01ef5651b20b050e5442810019898c6b4de4292477a001a81902aa127a401b7b1b37b006ab01a7a06f84293d069e02b350a006bcce816170220001b01a428340b0c82b2c1b206ef8a07a9820aa80fa1fe01ba7064a15f40068782bae (cond (Nat.blt j 43) 0x41d7322f26e2612aa07efc1e77081cf1073cc1cef06cc01bfc0668018242300a0c41e41bf8070b0f901c42aff07fa538088129000ea0ef0ed2a226d07f802ce9225074a8ae89907b82c2b0afec19a822f06ff9cec2ba6003b03bc39c3ac2bf00e20b0c88d41c3f2c1ce14ae0a8c4297706bb42cfb26d26223e23c23407bf42d3e269267181abd0709428690b1c12e89cc1a3f142070a82877068d8da0ce1bd02ba5003ac3982c42d3d1428684b93019e83a30c1c2607d88d85ff81bf53a63a506f3a757500b962704ea01feb009c8282e07fc87f461d2e400e60e30e80b4ea596d42c1008643204ddcd8802e58d41067841a2f2a90a1c09b82b6407fb81c231f974a932a069f6cca814b3003888ac1c350a2b42cab0ae941c370b2b42be807a065d1fe01bc2da80b18018488c2065ec1c20071d41882a3506b0a1b400bd0af947f42cac0af9c88801d90801303081c6b0b3d02cf24800bb0abb0b9c2a320610a0f129c2892a81bbb0af841c38002e42e02e87fc28a90b29c2ba1070ccb8c19bb7ed0a8c41e77076f4283b065f41e7106c800365d0c16720a1aa98ed4ac110036a58412252270ae991e069149c8f019a676e07ef81e7887db62a05806ed82bbc070cc00b30b55fc84da63a0613298e812770aee51070d82ab406ece1f698a81002d42ca00aeec7d8021d0c810ab84af1d3694e81 0x400c226c0032eb0030758000c1cad0022e50020aefc00fd1200f80f30b18d00b3b829a2074f09981c78071c03073c92fc2a6206bf82d2c27e27326f26d2650b5bc9e89e1706bb83b6a1201070d428790b2801ab24ea2a3069bd2070e890a29ca06999da8da02bb5003e43dc3ece074e89901c760b094d0b1e4a588f043203210ac89d277060a81cae0729a5936cec106f4270b4b81cb7ecfda8a048981bc88c00f60f30f42c297d1190b08872390b5b13282c76074dc9841c7306ab8dd0036a1081060980361d1c1619003d42bff1c2c790aab04060f41888074d08f81c680b3981c330ca7428041837a74b53b049f400f2105074c48ec1c650a2f42cbb0aed41c670e80b0e02e01c41f030874208042aac0ac0ab7600aea9cfc00f00a2ec2cb90aecc3074bc8e41c65081e81c6306f0b0a83a4197c0b40770a8ac1823003c83bc2bf90b0a428ba0b2e02bb2081d2e2380719029fc0ac981f11b81baa060942cc1c2d066b988c00ee0e40b0d028b90b2dc2bb10b2e42bf40caec1d2b2a3))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case4Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1434 : CC8.value h 1434 = h 5 9 10 := CC8.value_turn h 5 9 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2220 : CC8.value h 2220 = h 8 10 12 := CC8.value_turn h 8 10 12
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1930, v2220]
      cases h 7 8 10 <;> cases h 8 10 12 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1434]
      cases h 5 9 10 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case3Proof OMACombCase4.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_case4Proof
