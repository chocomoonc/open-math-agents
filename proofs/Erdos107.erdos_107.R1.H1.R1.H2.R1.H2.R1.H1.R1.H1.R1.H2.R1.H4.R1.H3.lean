import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1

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
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  ¬ (h 5 6 9 = true) →
  h 4 5 6 = true →
  h 4 7 8 = true →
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
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  ¬ (h 5 6 9 = true) →
  h 4 5 6 = true →
  ¬ (h 4 7 8 = true) →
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
  ¬ (h 12 13 14 = true ∧ h 10 11 12 = true) →
  h 12 13 14 = true →
  ¬ (h 0 1 2 = true ∧ h 11 12 13 = true) →
  ¬ (h 0 1 2 = true) →
  ¬ (h 9 10 11 = true) →
  ¬ (h 5 6 9 = true ∧ h 1 2 6 = true) →
  ¬ (h 5 6 9 = true) →
  h 4 5 6 = true →
  ¬ (h 4 7 8 = true) →
  ¬ (h 9 13 14 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 4 7 8 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  by_cases c1 : g 9 13 14 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004f403b72d01004e803b2e8c1004e00372e8c1004d80372e841004d403b7250100b00dcb95040240372e44100900eca950401c0372a54100500dca910400e412800cba950400e212600cba9304012500edc8404012200cba7704012000cba650402c0326194101c00d97650406802e5d94101800a97650400b700a87650400b5280261d94100700f9855040140366154100300c985104038000007c100987570400bc00f96550400ba00d96550400b800c96550400b600c96530400a90b400976520400a70b20097650040000003f0402a610810029c03a1d1010029403a1d0810028c0321d1010028402e1d101001fc02e1d081001f402a1d081001ec02a1d00100700c8642040140321900100d00b76400402c1cc021d900100500c85420400c0321500100706d008754004006e00a654204006c064007654404006a062007654204007800cba330404802ea4cc10019c02594dc10019402594d410018c02594cc101600765360405001d94d01017008743604054021d0d0100000023c100ba92504010021d894100000003c10087623040440259494100f0096523040000002f0401d94901004008742604000000cf04021d08810000002fc1006542604000000af04025940c100a009210504020014840c100600521010401000c840c10000001fc10032101040000005f04000013c1 (cond (Nat.blt j 2) 0x1009cc3fb71201009c43b72d201009bc3b729201009b43b725201009ac3b721201009a43b71d201008cc3fa1d201008c43b61d201008bc3f21d201008b43b21d201008ac3ee1d201008a43ae1d2010089c36e1d2010089432e1d2010088c3ea1d201008843aa1d201007fc36a1d201007f42ea1d201008bc3b7192010069c3b619201006942ea19201008a43b715201006b432dd5201006ac2e9d5201006a43a1d52010069c321d5201006942e1d52010068c2a1d5201007a83b195201007a03ad952010079832d9520100790369952010078832995201007802e995201006f83a195201006f036195201006e832195201006e02e195201006d82a195201006d06b031d95201006c86a82dd95201006c06a029d95201006fc3b724e01006f43b720e01006ec3b714e01006943a1d0e010068c321d0e01006842e1d0e01005fc2a1d0e01006805e01d950e01006bc3b714a01005e43a1d0a01005dc321d0a01005d42e1d0a01005cc2a1d0a01005d05b01d950a01005a81d94ca01005b421d0ca01005ac3a1d0601005a4321d06010059c2e1d0601005a05801d950601004f81d94c6010058421d0c601004e81d948601004f421d08601004f84d81d950201004d01d94c201004dc21d0c201004c01d948201004cc21d08201004b01d944201004bc21d042010058403fb7101004fc03fb7081 0x49ff72e4824100d80e932ea4824100dd7e594824100dcf6594824100dc72594824100aa66194824100db6594c824100daf6594424100da72594424100a866194424100d96594c424100dbbfb48424100db3f708424100da8db32e88424100da3fa48424100d9bf648424100d93b648424100d8b7248424100d80bfaea48424100cfb29c8424100cf325c8424100ce89ca61c8424100ce37188424100cdb6988424100cd36588424100ccb2588424100cc08fe6188424100cbbf948424100cb3f548424100cabb548424100ca3f148424100c9b7148424100c93e548424100c8ba548424100c836548424100bfb2548424100bf08ce6148424100be8bbe5948424100be2a108424100bda9d08424100bd25d08424100bca5908424100bc05bfd508424100bb85b79508424100bb05af5508424100ba85a71508424100ba059e5508424100b9bf4c8424100b93b4c8424100b8bf0c8424100b8370c8424100afbe4c8424100af364c8424100aeb24c8424100ae260c8424100ada5cc8424100ad258c8424100acbd4c8424100ac394c8424100abb54c8424100ab314c8424100aaa54c8424100aa03ed50c8424100aa43fb72e0100a9c3fb72a0100a943fb7260100a8c3fb7220100a843b72e201009fc3b72a201009f43b726201009ec3b72de01009e43b729e01009dc3b725e01009d43b725a01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1fed96590404aafec96590404a8fdc96590404a63acdcb965904008ee804a346c4b0cba96590403bbed98659040468feba9390404664aadcba9390404a8dcba6390402e5dcb7639040465da876390404633b8c98763904043c4a0cba95390403b4c98753904046ffd9653904046ded9653904046bdc965390403a3f9865390403a1d98653904037fc98653904036bfeca92904042afeba92904042846cdcba92904046adcba62904042937ec987629040466dcba52904033ddcb95290403fe462cba9529040376c98752904043ecba652904042ffe9652904042dfd9652904042bed96529040429dc9652904042732dcb9652904033ff98652904033dd98652904033bc98652904042cdcba4290403e642acba932904033ec987329040426cba6329040331c98632904033898753290403f3f9653290403f1d9653290403efc96532904032798653290403b43f8dcba9190403e9ed965190402effeca9090403aefeba9090403ac3f0dcba9090403afda876090403ecdcba5090402e3dcb95090403a43e8cba95090403b9fe965090403b7fd965090403b5ed965090403b3dc965090403b12b7cb965090402e9f9865090402e7d9865090402e5c9865090403723b6cba93090403b4cba63090402e7d9853090402e698753090403a1f96530904037fd96530904037dc9653090402b59865309040 0x405ac876a92b04013984a972a04013887a962a04013684a962a04013474a962a0404ee863952b040521753952b0404f3875932b0404e8865932b0405a1437652a040573a9b531a040576876a91b0404e9875921b0404be865921b0404bc863921b0405a0653921b0403fc543921b040571437651a04056f427651a04056d327651a04053fa9b840a040562876a90b04057d721a90b04057b621a90b040579521a90b040577321a90b040575621950b040573421950b040571321950b04047e865930b040562652930b04056b721930b040569621930b040567521930b040474865920b040538653920b040536651920b04053f421760b04053d321760b04053b421750b040539421730b040521437650a0404ff327650a0404fd417650a0404fb317650a0404f952f217650a0404b452d217640a04052b217630a040529217530a040527421650b040525321650b0405233a2421530b040374431520b0403aa415320a0404bbfedba990404b94fdfecba990404b74fbfdcba9904033afeda7690403384f7dcba7690404b6edb87690404b4dcb87690404b2eda87690404b0dca87690404ae4edcba87690404ac421ed987690404aa3fffc987690404a83fddc987690404a63fb3becb987690403befeca95904047dfeba95904047b4bfdcba9590404bdcba87590403f1fd987590404ac) (cond (Nat.blt j 6) 0x101b8a1fb69a81014fadfb29a8101afa1fb29a81014eadfb65a81014ea9fb65a8101ae21fb65a8101ada1fb25a8101ad21fae5a81014cae9f71ac101ac2e1f71ac101ab988e61f71ac101baf2eb65ac1014a32df65ac1014a329f65ac101a9b21f65ac101a92e1f65ac101a8aa1f65ac101afeea325ac1013f9af6e9f25ac1019f2e1f25ac1019eaa1f25ac101aaba5bf96c101aa365bf96c1019beea7f56c101a9325bf56c101a8b65be56c1016a32a7b56c10199eea7b56c1019f325bb56c101a9f2eba56c1019e365ba56c1018feea7716c1019d325b716c1019ff2eb656c1019c325b656c1019bb25b596c1019e72eb652c1018cd9deea7152c1015bae5b152c1019819ceeb21d28101986e3195281018aeea7f4ec101982597e4ec10168661fd4ec1015da61bd4ec10188eea7b4ec101292ddbb4ec1017feea770ec101282ddb70ec1018ca59770ec1018f72eb64ec1011eaddb64ec1018b259764ec1017ceea754ec1015ae61f54ec1018cee9b24ec1017b58c6ea714ec10159661f14ec1018b6e9314ec1011f153258e81017aa1daa4ec1005e21ea58e81005da12a58e81014c219660ec1016f6ea7b4ac1011829db64ac1014ce61f54ac1017ba5974cac1017e6e9b24ac1016cd7deea714ac1013bae5f14ac1014a661f14ac1016b57c6ea70cac1017bee9b0cac1017825970cac1 0x41821ea54e8100e53250769f94ac1781872f69d28123e7cf2e0b4da73a0421cc860173a952a0400fedb880500fedb48054e4cdde07a2f60a05b11b85b73223753e93f172f62d5a9065cbfed8a043df2e365ac100cb744057da196a46c1865a92b06196a4ec1865a90b048c59a18e0aa432d0c60179f4b74b5b4d953a0761ba56c152bb4d863a041d8c8601863a92b040401b14ac37215c3f2dd2010e900c854a4e06a2e60702ba2f20ee2be6ea3793ef33712c0fcb848058f99918b92b002ea1081ed953090612a54e811d8f5d2a54a810ba7438047c8210c86012a34f80a963280765b94ec100bdcf952dc9fb65b952c10a964280404fc2ad6640fecb78043fb2e2010b92af56419700fba72043ee9d20100fba860403ea1d416ee00af8ac8d94eec3e1c62b26c47956d0b87218061ea54a8101de72ffb6a8101ccf6ebfa6c101cc5dd72ebfa6c1019bbb2bf66c101cb7aebf66c101caddbf2ebf66c101ca76ebf26c101c9eebfb668101c96ebf7268101c8dd9f2ebb66c101d99c86ebb7268101d92ebb7228101d872eb662c1015fbadff5ac1015fae9fb5ac101bf321fb5ac101beae1fb5ac1015db6dfa5ac101bdae1fa5ac101cd2e3b71a8101ccaa3b71a8101cc15badfb71a8101cb95ba9fb71a8101cb1bb21fb71a8101baa1fb6da8101ba21fb2da810158b1fb69a810158adfb69a81))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x1077438721a041c82e9cc601c4da73a04c90310c420100e956b42c83b8da83d1894dd81b02a54ca014642b35b22f55a20c87328045b91c42b0cb02ac06f438b5aa0af0eb3670f16226283733a83e64627a05fa0b60feb748045a01cc5999a59841d81dc1e1afdabcc802d8e0b752d52ba86e95b072ffaa281ea6f95b06dfa98a812b00b862180443255a00086324061aa54e8101bac500fdcb6057c01a56802943842b01a9980cf439d7f8ef01b5ad97e0da50e01bcbdc2b42b94901c99d09bcdf87fd6d81d0310c8601074c4d863a040642882f95f447735eb0a92c1cc4f03b82c10fcfa45b8bd1acd3d432dc8601db7e52b040595e8ed81fc2eccdc3857c88dd0c8a84cacdbd680cbccb4a074544f5db1a999e1780b84e2c2b612e58a812032104201417620a05d06a42c1fe962090402e9d0810e50fdb74804057242a38c943f6e12010760b232e0b806b304b95dc4d1d8d7a49e19bcae03210860184ba62a049e8ce212a54a813235b400fcb84042817acea612a4868184b621a052b52a403654941db6e92b045cb23f6da8184ba52a058949d1467d00cf81ac29d598bdccbdc9ced90b0dd05a41a19f1a899b13a99f818418c1881908d4194b9d4f019819c033d56506a0a63220ac5bd2f632e34c6c1f81e01d0b12a3f73b542b37316806713867b2bc66b4e9fe95329059f12f02e9c8601 (cond (Nat.blt j 9) 0x5db82e01a4ecd8c9cf0bafb654824107d83a952a07136a0e81017e9da81f04a57e03f44e4ed44fd9c0f850987ec18dcd3fa54c2410b606b0bb003ec4dce09edd0903c5cc8006c5f77670791265f50fa1363b213c66d3be5fb1b867d14db191230dd168b87e95b05180189cd005f34ab06a1b05f91b60cda9764bf83e04d0ec04e99acef0485f95bfcd981f18e57d5d941dc4919c50bc3b42a42a14d54c42a891fc6a587ba52a04bfdca02fc96b01005f71b47e35f14a90f61323ae1386692f86ef3380a242d6792c6b9aa58ddbf41a17cdd8c1d44899bd96a482810bf4b2313c9ab858d2b323fada815c2a4284bf0be9c9594aa42c1417520a041da12e486810a252e52acb6d92b06d97a4ac167c001817adcec1b43e97a43b84a8e984c1984ec90952857bc2a1d0ad506b0699eedaed9c40321cd016a0875a92b04320c860120183f4a800a65030528c4e12843fae0e01320ee94a8184b953a04bbc3210c601437521a0405bf0e412037c1266373a807e5e54c28ca1a20c8731805ac1ec05ecef08f42c955e07300620ef3fa27b4765f433532d3330c87218043210c20187ba62a042dcb982d50dd886810feb84804c12cc4d963a07fa58ca41016e1ca1a0e75ba72e00fdb95041c403b6e9415b40b90f53710fb62c36537d5ea42447a1b706f1a76f46ea32bfe95209042ea10e0152a0700e0 0x152066a7ba20d00a653304f912fdba539042a9df01d4dcc006206e66516a1a64221ac6e34636b50e512f66172576b133001859905a46950846adaf11899a81b489dbb112216fc6667b61200b14f43372e34fc67a007621004ee8f80dbbb6994241653a90b05d9d8f44d438c0298c94106301c9d8fc1a07f1bdd994889a94591eb41a916617b10e31700fb0ac1a03fc1a66bd47b67512c06049bfdbf40369d9414b23fb5a816ab382bc8653a92b05dbb13594e81d65e92b055e14ea4868173a921a061ee94e8107a003c84ede9018486367c7cdbb891773f317d6b44721236f629a918f07e5ab9399af8b5e2301e90d196a4ca81875a93b053b01d4c8201075321807b64c824136027c2c00ec13577e6c03fae94162f607b1b9ffa994a4116f3eb1756ac46a0fb6eedb8ea6b059ed8cc7c1a952f5ad61d6a46c15b80075210041bc981bf41941b02e90c6014e274031d0c4100ca431041ec18382a1ee8ca8106a336873a92b0431cc8601018904a4594f845ad9f11818a8d1e76ac78785af1bd8fb52f18e838c1e019c3c4d953a04294bc96bd6064141d806224b21271633bf16967a2f56282c794fac38419401d8c40143d6a96c6f9ae5bcd88ddcc2f41b92e58dc6061b56b54eda6529042dc184c5d48281072561c4da63a058ea48681001c188851bf5fc12113d3b91636743e50bb5576ee5fe)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x1013896c9a911a725b552c11ed012fd0fc2a5c860100dc65505be08a4a27f7194a4106097f7148241974c52b05fed9e518b71bd52c197c642a04006297f71942415a7222ebfdc9a043faea2010372dd0a41cb7d54b05fc99d00071063e5f85adc5f5ea48d9eb5fb4826a2a42a61b76e1060a55c52889e09d9188b1cf91cee98a8174ba62a04a7efb7d964a04a67466a13b342e990a0142e3592a54281001ade9de8c8c00372584127f6ba2637ba6b04b00a9321807fb64ca412fb060810e48bc9b5da09bc32dd0e017a553f3a247856727a1ad063bc5cdf8c1b44d030edb73804d4c2fc3a9d81656a4907e43bb0019437e51aab74d92b04d5ee0cea40063669661b7d954a048fed950906df650a813bb01f5e93c025484c11a37e87be0094203058ec03650901ed9f54b040691ad4e802e9cc01166fed952904aa5cee94a813ac7b500652050508c72019d7802d2d9764ac172f014dcb650905ced94a810ad0ab3fffed92090421cc42010ae73b621a0400b70780b4310804046c4e253826d7aa3635f61721717ac62a3f3d96f54b045dc016fca7d54b05ea58ac00eca738043b29d20113374a953a044c5dd59ac03b56680cb732806df654e81019bd9ad9a5eed4845b83b45e81c88b1cec198509e941cc9a8b77f338376181e02b40119a05b46a50946bdb811999b81c48adbc152257200ec4a4 0x55c4db8da01c12e018a1061dc197d061f4186753006f6e124a89f078061e41908d41858294c818bb00ec98405ea0e42f23f7cf8ceec1843b2a120106819ae436d3e93e0bebfdcaa040c87d52b049ebfdc8a05e9c00f206952927b56a06180d856b018706ba61d52d367063f4187a068061db7254c241070061c5000fecb4054a464275cecc197422c608dceed90616204af3634f900fd95504cb89bbaff262810eba84805e853c2e1f14ac140052a062b4197306307100ec974043b1d0e011edd314ac10eb7438049e3aff71e8100fd655071d354ac16a60018b17390bc4f4015f023f90608174e506e00384c539060bccc15ec183f6a91d84f85f14a04ea20e903fae92011538eebb26281baed98a042a1c86013243b06a1002f14d0182a32b576060e9a900314c94118290c860137d064f87db7258ca412203a400ba840045a018e306180e5e847732d778103eea12016792f4548b49b88b004f652e06091799bd91fc51fe013d02d53d55bc184a3ec775313b08f97951d1752d0608c0354c941c97d52b04dc96d53b04eec7e8dec89d1ec7e42d0c86011bd37c1f30ecb848045812b6e3b65e8172f973d52b06d325ce81002b13acb060b018b7566060d37254824100dc9630538418282ff0a97438045974d52b0725b54ac13b41edbaed97a0400a5667fed520907b5bf56c12e82361e81e9) (cond (Nat.blt j 13) 0x13750e84318047bc6a81a43b6e12010e8410805994bd212d94e81b84c21b07a3f6da81b65dc2b05bbc00747e062e061b818766280658892f77e6065e448c3c0bcc3dcda6a3ae5a810eb9638041c419a00628818387f40609b658c8241c974309043a10c2015b957ae8fba6a045f01e97e18ea12994e810019714c031949c106b7b75eb2ee063fc3bc29003fae9015650668818a0060d9ff03fa9d2015f15b33243380e46f77291f0062fdacd0d919188c186ba8feb6a04b177634005320304600a743104290c42010a73208046998902a1cc601004e818b43fda4b653a0714f486c1b65ed2b05adc0005321104cb54c68176200dc53704068af5e98193f390bc18ba067e9ab030be073535061c018260764695a44f7678062801e0fccfd42a1cca0107847c0187a442d5b8064f45533061e9fb01d001d908014ee964c52b059819983ae59201060dc2e0bb02dc051e816d018ea0638018f07a42b70edba880450076212053a5ae9b998f03ae9ca010eb962804c9c2c40061cd598d3a03cac9b00a984004193300c65230418ad067b5de5088186777f7a90a70e8721804ffcba490ad0af0a5fdc653907f714424107a009742604187b061bc0314c541437984c53b04999ced3a371bd4ec194c632a040061a14f0031509412f80eb9748058b0dd4280998187a4e1003e419245225346295b3 0x134a12b067a818a6064d83254ca01661fed95390441850079418a3068951b3b67d4ec1edaf98b043b69d201a7d952a069f64ca811a053d01bd58ec1963064b5bf6d3214e810b43208044b55d9ff49ed1e00348061f0fb418e6062c019fc060f0dad7f97c5bc8d955ec3fb2d2012e1338a7c852a046d4000dc8550418a00689000c18a3003065f0018fa00141830004065ec032e58c10020668c05bb066f419bb0b8065b8182433b065917f83b6e620107e541937064b41a7777777f775729132061dcdd0dc9ecc19e70639c03a9d1814f50ea4218043a90c60128ba19e095af067b018680eba748041acda8ea818b50edba480692e54a81a4b863a076e7f16c1b86dc5b07abf6e281001cca06489db0186c7a8066c449cda419ba1019af7740ac06588193832f07a0b83f127f002adfdc193f066c01c8906485dac498e983b661201061a9e98d9c19b80e84218066130cac1060a819ab7700ed95280418b57e17ad7ab063b61254ca81d95fc3b057ed0b8187fe8fd96a040066b028c1939064bdfbdfd418ad068bc1a2d47e63d009752705cd818a472c19eb8018c84417a732c631a0403718d4133c336061941d018335aa87a932a041b108c007d7e9637061dc187d061fc1a277316e757c5e35fd064cdf9419292b128ce8cd0cc819ab0639c18ad0618dffc1831060a489189579d6a3a3f71a81)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x41e81ec1d818ea43b064d01a6a0a016c063f81abe066a0e5e916e330199b18fd3f4ecdfb0307010e9e9f254a81224001d01e01e41abc06698c5e716c113edfb1fa8f06ab0197648d914dc196653f1786018e8439064c81a6807e16a37914eec9fd5b047bafec8a040071076072225301aa9065ccf3615340658c1ab953c1755419a3063950d8192f069941ecec85a0ed18f018a5430b4c953a04ab4c963a0418b300dc9530721bb56c1009632504781f915e721b54ac10a8621804006906e101aa1065ac733952c064ec1ab153416d062f50b81927068f41cceab72194241732b4c863a04ea8187b001ac7e81987062e90ac1924068e81c0e9c18b8069e99d802194cc167313cc85d93b0564c65d85772fe5b7001a07dc18c18b7428064841aab065fc1abf7735622439c1a3706d062d47060dc18334b247c13a558b96a7d963a047060c06d82a18ca0106ad915b42fb0019f80651f47818018b4425063f81aa8065f01abc770064c94acd068d01a818b2063a0c6561371c1ab55737281b4fed9309051493a75d93b04be16ddce819601c0254c941529f654e811600ba7328054e80067c9f6818ae068b8190ffc18f8064b01aa25250638861d3404c4032195415ac2f3100214c9413c4f16d418280c863280470019ee6d61ea062a81a2a0603fb063d01928069f948418be00c875504026148c1 (cond (Nat.blt j 16) 0x163a1203ea002274665002068b400818e40040e24a8003673002069a400bf0b80ba26e06ab819ac064b8192c0e447f065e01941906c48dc906cd018620618018385f57ea5a5069b01f02b02b41f421be5b90a007f062c819bc7b61d8cc19323740c5002f82dc9b42e4192d06ab438c18c6c019085f407b064ac1837069ac2ac2b01f0183f3fc063b4fe82d51f81977141931ed8f95b0403721441a7d852a042b4dc01fd8bc19b87b2002d89a42e82d4192906aa42fcfd91e819730607c6b08c913f8063a41bc1a0198c14cf86117c01dd3f88b1fce19764ec1863d92b0419b53a3062ac00b70b20b0266064981aa60bc3f3477065c1d706a48bce3f5063989fedba8904ce83b6dd2010648819a2067895e5c887f42893e428c1cc67ee2340093213056897b09e96a9ce419bd0c1d8c42012365a3068002b57f94c6482c12f9071002c02ac8fc2a418ff069fc2d551a2470065a419bd5741f8063f5bf41f41f81b819330dba748055227ba8d95b042a148601008752705fbcd84021949417f87ae3e7c86d95b041a7d063ecfa018af062e59c002e9d101065d94a619764ac1c65d92b069d764ac12e4063e49d08066be93194e81b4c653a06df194e810fe062d08942dcc860143a0ca7318069cf64ac1008b93edc90994183e06193b63e4ec1a7d832a04007c0818eb43c064d41a2b6eb7f9066a40 0x419e428dd0b94013c2f107e0a407a66015ca3fb6a5641241a3e84b432a048fc5f9a8019334fc3f61801392ee13f0a107763d00eda9505c90727d0da65380419ec87a653a041bd3c0193b520066f42e1cca010b8731804dad9e88e588018bd060dcaf002e81335dee03feda929041acbd019e3001a26069a0b984dc4cc1e41b66064a88d9ee13d43d80254c84155606cfc1b63066341ba96706280054301042d4c4201069a432d0c2010eb4308058c6482c100b743304fc9b4e64a04b44ac064bf7194ca412770664f353d00dc9330419bd068cc19af57a2f284a631a0505d4c2810b8410804006806c1252b91237ab4e8693880194c941062b018242e5268843a92b0419b7743a92b052ec4b03d41926baed96a06e329d2812a40b84318041fccf000678019f2064067f848c194ac802d50c4106cc402e54c4106ca8f9819b4066e002d94c4100b7633041b2c06da40150c8410b53208042d4c860174b532a0612d4ca810cb4328043ad0ca0106dcc032e110100eb7440403ae1101060892e56f419762b92e143b63e5ac1064bc83f86662e166800963030418767e64774b10b016e3b69a810eda84804884a652a04027e0e9edaf96b046065e4a9403c39c9f01afa062d849e1e98ca81062ac18ad00ba63304197aa65d93b0519bfb6a4241edaf93b057ba1f68ca810080659caa93e1edc18a5)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x46a83bc6bc3c4cf82fd5b5d573068c0c2a82cdd4183006ae1ea91e81ba04337754e70ecb748041b6600ca842041ba22660073212044ad19d2c04aadf258e8133f658ca41fed5329052d55ec3fb1920143e4ad953d21b041924062d81ab4c65ed2b0400e70689b6a1d4e41060d5589b901a85a87d93b041972065901aa0061d9bdd29c6f6a1f4cac15b2064e400e31a1069069f99182a4188a802ac19705650c2c41832a87d53b05b801980067069f0427e065c17b4197200843240612a4ca814706a9060d0017c0be501901aa506f9972d580197b060adebdcf18c0a4266360750cb843804253152f2ba42406c67d43d3b9462002f0ca45d42e15065e5eb4db1ce81b327602fe0638c18f74b206a9d1e018794a6141aa5069851bdbd93f3729d0a412f9dca652904c841a2773a621a05eb000b816f0b417162a0703b43202f9dca752907729cca4136d3bc002cc2d4c8828d1914c49cdce52ac00b4068f419f3638063d440a2530da875290418702f3da87329057001a3a63506ec9eb019f006ce8606ea018ac061a818a263b1599610e886c16aa0b84308050dd4428100bb81a02ed0f800ac068d58c018ed067ac1b3537b0633a20670058c1b6c2f81690ab441bb33120a172f5fd2a8007643204afeda65904662d00743210590ea4ac1063a0dbc029949413366663a242bcbda64a041962527 0x1169062068b038079c9a329b656c1b4ca63a04ecdbf58caa42c11777a000dca7306d329ce817be0e11cfa82fc02e1cd010683b7731a90b056c0192f0b83108041ab816f83c621a041b216f8065b71b694a8168012e1ec3a112a0bb0b506efc4f81af706ef45c505cc82810e747d064a85ac1afe6f5065a9562df694e81004bc4b87a84ac7a44c04c4df81be00634e000ca844051c80329d00106f881a2222b139068901a3e542c02dbfb6a46410ac7b25a85a64419fb74efa1cea46c14a1213bca06be12bc1a7e181af41680b016565c732a04029948c10648bfb694a413a7c7da53a0401e0128375181a673aa0af08eb0e881865069c43e401271bf374147fc3f5bac19a41200fe0f20ff0688001be373126101a653a8007321005cdc19b606b803d43f801211221bd0fe1bc124371123283e9b981bb346612e4b32200a57a857e1c19f10a2feda93905506ef81a384e6064e81b77200372944187da52a06d3294e81067e40294c9410ea06ae81a704a2006d83f43f8dac1a2307f7a207c0f40a547d572069cd2812881ae972a6e04e04384e1b7da52a041934edaf95b0400f80f90fb1b93682b2349c83a419ded15dd5f5dfd3c554a42c1a861ae2059803b65981fed63290403658c4196ed93a0400f606db1381dc1fe4186f06badc8bf65482414b74b8003fb212011a64f5b4c873a0400ee) (cond (Nat.blt j 20) 0x16418ee4b05bd5b10e1073070b0195aec1b666fb068aa1298ca8187d632a0403718dc1067edbb002a481013bca65d92b041aeb0649ee9b64ec16eb417630a047dc4c1dba12988681005e02e01a81c2371ac81a7900fba84041ab800d963505ae818b70819f7067b42e999801773fb5203f900963230418a9005cc5d01a762c1a740ae6b10d3dc1aea005c85c0f845cc1bff069d4a062fd2856881bfd581a73064071941b3b06cbc6bc9f41a254fd186b02ed85b2062f435b606fa82b019610ad6b0b8fec6a053d41ae800efcebc03b6494117f064f85f698f486c1005acef01b6406ce8025480c1066a41be4456c123aba63d92b04016a16c1680aa712d01bf5393f48069b403aea101069c01aaa06fd9afdb8c196c73b07194021d4941063c4ab801d4848167d3eb065c019aa06691ded7956fc4e32fb6a2812c1e56f01a353cc0c18b34755a2065b76994c2413bd06c893c019f801c90eec306c841e419f7004fcec87f458459428c1bee1c1bf016f55ea44ed80e30682d3d92b41a3230352772306000a73250580e8007ecec058818424e6701ab4005887e84f0584ebc1bed16c065068bd206fac40e04f30606761380e90698c1afd067cd3ad3b06d4300dc865055ac1b7a06ad81a3a4e306cb1c8c1978061066004f04e87e0580eb44d9e674401be900b8432042f53c01afa067c13a01bea 0x11e306ea87941c6e06898d381b19841ae607b071c0462717e4f206ccbaff6a281fda653904006e9d0bc1c6b0688ca2c4802c8291be81b210c6dd857b67f4ec106b068d8006e946f09e90b47071a41a212090738418bb283f82c0289be01f01cbf06bfc1ba306cb41b2b186b1ec802a4c0010640eda308045c803728dc106372b721ca6d92b041a37066d4fe5594199db018f3063dd416e16a001ba01bb1b6428071903101dc1c7a481b280f90ab07d6f306be81b7e065888d90f5f681a62065065f943f8066c9ecddac5b9316f16916d001b7f06cdc6d81c63067ec015084410b84218043d8307f7d8b801b506cd06cc1b15e43d429d3fc1c6007956807306ae01b41c62064893917c4190318029d8d4107d758b001b50f30a506e821e994a8116a7a81a9005321204193a068c83d401ac1b01b23ff06e070f41ab3068063f52fd7b01c3b76c1bc06bc41b750f00a272a070c866e66ae6aa064e418e57a07a4849320a05cc7fb4c824147900dc323069974cac116206bed46fc006ac6b4fe819ee069070e01aae063063e12e979c3ac1f41c3606f6e506bb01b70518a57bc03b6a10106a94a5355818e7da6532904196e071a81af80eda5480418e10cf9c19a17a273a13d0753108044f44dc4ec01a4078a53d92b042a329764ac174a521a06129486812301381e3072006845f8fc1f070b81aa4))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x54b03897ac187b12b567007f04f03b81ca706e9cd7a20b84328041afe0b3095956b82c81aae5bf06ee01a404691f713a0ec071f01971062e5ab9f98bb04c84f9c8801f7072901bb0281bf0074c3699442417b006377213806ef42b02b9588036548010bd065bb72994241ca6d52b05ef5ffc1f46ac01f60076322055f85e41aa67bf569065a804610c1cf706edc1c7d431067ac025880c153d5321a7001bb71ee1f206bcc1af7071ec1c7d073cc1a33063b5a6c4c02b83882d168ca0738c1be306ee4bec4e4822d0b61d9b82ac20cdc13fd8818b18d08a828401ef06ed87b47c01c7a068c99684bc3842cc92fa13806bc829c1c7c218bc1b664fe5730638001ef43d0e6062f7fb294a415710f006d914ea482811bbb8ed96a050a81c001ea1e806ec50e44071d41a2d51512a0889c2f02b8bd44cc1bb3073b418e757d06bb42881c770718818ef1245b8066e53e41e18a96d8006ec079c7a90e01c74068b13504a42ec2b432f413206bb01af006ae018bc56d06d815aae3b29a81061b83d57809f4006eb87a41c72068a91482941aee071d04081c0566506ad82898f43e801e21e606eb47a01c71068a50444982e01c680739c1ae907e071cc7c81b2706eadbf1b90196f063edaf9ed9ee9da12c45f01ba124c8681069881a3e735681b34007907941ae707c071c58806cd3cc1b3b061dd5a40 (cond (Nat.blt j 23) 0x5bb41b28065f002e90c81063a16c818fd1ac581c352d281981ab10a1898196d6346a81b106edc18ff064f43a4300ecb720518c02682642ff1a61387e0069bc018c84c10689019387b9073f002dd0c810ecb6480772d94a4156010d89df019a33694e806283729d4e41070f92add298868100be08f4be81d341a22d6e87e52a46ac6b13e159c02fe23a4ad00edb7205b841afc064c01cb56fd6b96a16b36b133b46547c068d81b7606eb2dd764ec100932030548d96a4868143a921a052f81c344b551a920a041c2100a53150612e94e8108431080418612650cb7318052880465069c01a2c072ad9dc0073d48c88c05c8491eb01cbf072f41bf706cd418c3c0c0f60076412043a41bfe00d962105da80359490118037299c100dc657041a6477570353c6710729658f54ac1069a41a3f5766e0008adc06fe01b2e0e3145ac3f57e418a9068895d50f406660eda648054e018fa5f764a921a0419ff0089c8a089459c3e41a6c7a10e5601bf406ca82fc1b2e072d0a2c3884e99f41af62198c7d81914d803add08100eb746041b7c073e01be2062e018a3065c83ad0860116856e7e8b4ca52a050068f01a60863a52b0772be56c127637e23801106fb41b61141c0193d081cf15ab007fc7f44fc3c5de403658941072ac2f01b25a84d92b042e04c19cc1aec387b81bf406c802d42cc50e3 0x12a64f435ca41b64065e0a071c98a41bf6393901a7c6ed37906df802a60759cd90a841c6d241c7131ca01b631e4176064917b8197f3419774a31fd6f806fcc19397ba00dba67044a2d9364ec111d2e98e8174b953a0551317d9e1e009eca84cfd3b8721c8c1b3e6f306fb84071b04916537071a01c72177065e019727f347e067b9becdf57a0186157d6f50eb7408046c59d92f5d2a482815650b232b0682ac069009e0cf06f05b8472006cec18fc5e6067ac56f837a061801ab95ed73c009dccec6ec5b436ff06ce819301bf067a846f7379061841afc84ba32a05df00074f09e41d26070f81b7c0aa13707306f068069131071981c16a01f819c3a5891fe41d6a00192733800da96004306cd9bec1bb80a806607c0719039d8881ab8753852b041d67013909dccd418fb66d1b51677ef078073b4192a063d5eac6e56fc1ab207188298197a6f9310d58cd9843101d2c416913065a998d400eba64041bbb00192262a5fe0fe06bd002742733324e1270073a86c859018f25bc06abc1c3f065dc18f866a0a36f663063e432662065957d81be3068c4a06694b0649dea1f99fb01a7b38506f846edad03b298e0106fe01bae06da802a58c0156e0fce8fcb6a051066c0e36f00ca4cad6c81cad0658cd43a621a04e070e01c6a74b653a05d2e58e81066b0dc818a900ca92e49a06a84f002a108c1)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x4ea8bb0e94d07294e9cba01d7776e06ea4197f060813981a3962e6e26a80ecb7280402e9c881062a10d1cc1c801a7b068a419abdcb65390419212aa6b3072d9d290ca8172874b962a05d2a4ca8174b652a0772994e4106bac1c01c31075005076fc018b802ea10a010040779800c1d76008642604037b2bd52a1fb1ad06406373f06de819ae065c1cc5cbdfc47fc1c2a0610c03658d014e26b27221ed06fdd116653600de54a07e46ac185cf41b78064e588c189cbc24071ec4f16b100de0ae8ad0dcc181cf01b77065b5fb9e6630689c185cd0ed9cb1884187a0709dcb81bf1066ac1da500a6535054cc5f858d4f418f506fd01f01cb46ed2e374b621a06d9764ec15f906ff9d2a486815a10779d000ad4dccabd489b73706dc9c727070898072806ac19ac0669818274b206889cbcec57f018755b17291f31a5060b41ca640a2bf1e600cb7420418f46aa0fec74805bac6a834f00e10e607c1a207d07e317620a0402b136f2ab181d660edb64804ae9673206db419fd5dc881bfd4c1c7b5785019a1060892b5ca8eb17dc18705ac72406f9edd764ac14e83ad87b653a041e189d596dcf64ac107800aacda8a981c73071f5272e06da536fe06fe4f071dc68819a3065f58b81bfb06ffd2a418ee74ba53a05e0be52806815391aff23b6da8106e8403fb21013a3063a4b8403b2d90106fac0365 0x13bf077cd935bf08dcc2e741ea01be36e277a075f01ab70679c193e6f0073ccfcc1da976e766fec9539041883073c1d2994a8106cfd5b0da43899dc19360019c1cbc3e12ff3ba24b90d7a506f80a6f96bf588d1ddc19e46ed06ad0193b3f007699d8c1801c70067d819ba077b81e2206ca9d698868111aac6b169909c21d442010bf064f41ae6569073f1d29946810018cbec1cb83bd74ee1219bd48c052e025e841bbc773077f81b2646367206185aec19e06e906ac019373ec07689cfdc071b019b4767073b01823077a81ba606df81b7474a632a07b27f4ec1565a7c932a0403b93826f122c068e8ac5dbc4a81bb877d0159cee0197e08ac04a5df01bb7067addb15d01c67015981cb23b72f974197d30ae8377b06ed81a6676d062d432dd0a01063d0f95da81d7b07194501b076801cac070d8580010c8481064b81e2d06a8c1ae1427531a0402ee2f456107784df019781cbf81dbf0698419a7768569060a05575072fc336f2e0063a01924b7d952a058b40070a6df64ca810b462b0648c02ea53d065d1d901c27068f559432fa4f62e50b372c5740648818b406db58aadf68ca812e600e9ceb0bb9253b2e8075e58c1dc01bab068ec19bf0668418220c19727604eb070ec1b15a158c1926072eceec94ed075c53d018ae7227ee61d2e8ca81070d018b16761b2064a41ce85985b806b900) (cond (Nat.blt j 27) 0x1003079980081e6f01d3fc0a70a23de690841d38074b81e7839bb036f60639c1b9bdc6b1aa5bd01dec4613e07e506df81c2006ac0a060841925258ee94a8100d33d074b02076dca06df1694068ce8fe0fe8c5ad0a46c8774074d41e752dba4a1eb074ade995bc036a48c1b63d92b0724f64ac153a2f55a60686f13e51a66a3b84c93b06132d8e8143906fe32db656c1001f41dbc073a90981b7e0125a50763c1e4ce0fd84074b41e6d0db8423a60748c1dae066f09b41b3f06dcdcb91f0ed5be9ab1ee95f9bd1c8803370763f55a43f03330c1d2c079b02074881e20061a4186d061bc1c6c6eb06db018bb061f41ce06ea5347b9076b419bb57906dc9cb55ed5f5bcdc840341d420678cfd0cd8fbccc968c1be906f9c1be3073cdb9d5fc4e8b0c1dbf6eb7b8065b01bf306a8c18f2064d019323b5155f89066e81aaf72c7206f200fcc1d81aaa066cc1e6306fc819617b76f700e2ccc0fb4cd1684fb01be10097630041bb83b2ca7d53b041bbb06f8c7181d73141b79064d01932064b83b65d201009730504025d4041063ad4f0c94eb4eec03e732807232e155ed9c0ce01bb71773fb2e8076c41beb774069ede88ee018ea57853b078f018f8064e9e66800f995e81c55d42e9d0a01066c01af1d96f53b05c8418e16f51746e72e5005073940101cf0003073e40081df8001cbf06a3e43223bd 0x400c247b6e80037c76780033cef0cac0091d8eecca400956260042c2e1d2994e810033c69400c717500364416b00406f0760c1958685a400c1901aaa0031c5b400c1d22004581bc1941c0190be40141c4ebcbe8014191cac01418dd94015d06b84019b7ef0060670a9121005702a12ac015c00a74210401097740045819c598011185bec011876300349ef001438d3a4015de80141841b6000406006a9400dc06ea00097b41a2400b257b1b31d0bd281dcde5f95fc55f16d41cec060f4be8193f67b1c5a54c6a42c1083d0ea0065224a6c81d7a964580750bb57a7ef073a8be0193d6797e31459ffb650a41061818a16c835b913d1aa3aa0eb5e80eb73180401d81440b818c7e0081e6d6f35777ec0739cbd4193a6761646627ee072c43b03b98c45940546074217081c835e65af060dd1dc5896c86b16d8010dc9eb00101a6800306b8c00c1df8005070c40182dd1800142d86ec0101d3e00942e7f20090674a8008074cc6d8024190bd802470096421040201840194c84100617700506ea00101e65)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,false)],[(2526,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x41d950e01002a43b658a01003e04841d950a01002943b64ca01003f41d94ca01003bc1d90ca01003c03e41d950601003dc1d94c601003a41d90c601003cc1d948601003941d908601003983bc1d950201003b41d94c201003ac1d948201002f41d904201003fc03fb7101003f403b72d81003e803b2e841003e00372e94100b00dcb9504006300eda950402403b2a54100700dca9504018036ea4410040ec00cba95040000008f043a4032ea4c1003a003b7210100394032ea14101200ed984040000003f04032a6001001ac03261c4100b00ed964040140366194100400a8765040000000f041880261d94100000037c100ed9560400c0366154100185b00987550400a300d96550400a100d965304007f00d965104007d00c965504007b00c965304007900c965104007700a96510401c03661141001c002e1d0c1001b802a1d041001b050098745040085001a4000007c100987430403c025d910100f00a754404034188021d510100c00c65400402802995081008009654004018021950810043401d951010000002fc12801d9508101600965350405002594cc10040076536040000002f0401d94d0100d00965270402c02594941009009652304010021d09c100000033c1008742504000000af04025940c100600521010401000c841410000001fc10032103040000005f04000013c1 0x1fd5210904026ced5210904026adc52109040268f952109040266d952109040264c9521090402621b79852109040260239965210904023eda4210904023cd94210904023a1e598421090402389642109040236121f5421090402340ffd5421090402320fdc5421090402300fb954210904022efd3210904022ced3210904022afc32109040228dc32109040226f932109040224d932109040222c932109040220a9321090401fe98321090401fc97321090401fad6321090401f896321090401f6f5321090401f4d5321090401f2c5321090401f095321090401ee0b554321090401ef0fedcb80401ed0fedc980401eb0edcb880401e90edca880401350fed9880401e50edc9880401e30edcb780401e10edca780401bf0edc9780401bd0edcb680401bb0edca680401270fed9680401b70edc9680401b50edc8680401b30edca580400ff0fed9580401af0edc9580401ad0edcb480401ab0edc6480400f70ed96480401a70edc5480400f30ed95480401610eb754804013f0ba754804013e0ed654804013c0ec654804013a0eb65480401380ea65480401360ca65480401340ba65480401320c865480401300b8654804012e0a8654804012c1350e7654804012a1330b765480401281310a765480400b50fed9380401650edc9380400b10ed98380400af0ed96380400ad0ed95380400fc125) (cond (Nat.blt j 3) 0x402e9d9865390402e7c9865390402b237acba943904036ccb8743904036a323f987439040368321d9874390403662ffc9874390402bbf9864390402b9c9864390402a3fdca9290402a236adcba9290402a0368cba952904033dfd9652904033bdc965290402add986529040278360cba9429040332ca874290403302e9d98742904032e2e7c987429040338cba64290402a1d98642904027fc98642904026a332cba932904027bd9863290402e12bb9875329040323d965329040321c96532904027398653290402afd9843290402f82b1987432904026d98643290401e5fd543290401e3fc543290401e1dc543290401bfda543290401bdf9543290401bbd9543290401b9c9543290401b726598543290402e427dd9874190402262eecba9319040279d9873190402e1d96531904023398653190401fefeba9090401fc2e4dcba9090401fa2e2cba95090402b7fd965090402b5dc965090402b0269d9874090401b5fed54090401b3fdc54090401b1fe954090401afdc954090401ea2b2cba93090402a7d9653090401f998653090401e42accba92090402a1d96520904016dd5431090402a4fed21090402a2fdc21090402a0fd9210904027edc9210904027c1b6ba9210904027adc82109040278d982109040276da721090402742239872109040272d9621090402701bd986210904026e (cond (Nat.blt j 4) 0x100dcd50ea4ac1012821d28cac1011f90de1d254ac100fce19254ac1010ce1ce54ac100fbe18e54ac1010ae10e54ac100fae1964cac1011c90ae1d24cac100f9e1924cac100d8cfb61524cac1010961e54ca81011a9d218ca8100ce550f486c100cdd50f086c10119d94e4c6c101188fee1d2486c100ede192486c100cecef6152486c100fd61ce486c100ec618e486c100ede14e486c1010e594e486c100c9550e486c100fae1e54868100fa61e50868100f9e1e4c868100ca5524c8681010a9d218868100c95520c8681010c1c86a42c1010b9486a42c1010b0c86a42c1010a9886542c1010a1086542c101098c86542c100fe8ece1d24c2c100fed94e4c2c1010814864c2c100eb61e54828100ff08619428100fe88614c28100f8cfe085d9428100fd9085942c100fd0c85942c100fc8af50854c2c100add0c5482c100b85054c828100fbb72ea1a4100a94fb372e9da4100c8bfaea564100c80fa372ea564100ef7fb25964100eeff725964100ee4bdf72e5964100edcbe0f832ea5964100efb2ea1964100bd0ef372ea524100ebbf721d24100eb372e1d24100eab72a1d24100ea0ed32ea1d24100e98cfff661d24100e90cf77261d24100e88cecb8f2e61d24100b93faea4e4100b88eab72ea4e41008ff72dd8e4100af8e9b2ea54e4100e932e994e4100de7f6594e4100ddf72594e41 0x51e6dfb21a81017832eb65ac1011d72df65ac1011d6e9f65ac1016eaea325ac1011c56e2e9f25ac10148ae1f25ac101482a1f25ac1011a6df2a1a810169f65bf56c10169725bf56c10168f65bf16c10138aea7b56c1015ff25bb56c10169e9fb7168101696dbb71681013c72bb65681013beebb65681013b71bb65681012d2ea7716c1014b549e61f716c1015bee5b716c1015db2eb656c1015af25b656c1015caea3256c10148ea1f256c1015bae9b256c1012ef23b65281012e6e3b65281014f13d661f552c10159ae9f192c1014e13c661f192c1011e958aea7152c101582ea3152c1014fae9f152c1014c2e1f152c1014baa1f152c1014b139661f152c1014daeb259281013d2a3195281013cadf195281013c29f1952810148a1ee99281014821ee59281013fa1ee95281013a29ed95281013993ea1ed95281005953e21ea59281013da1ea55281013813d21e995281010d72a7f4ec1010d2ea7b4ec1011a72bb64e810119ceb5dbb64e81010baea770ec1013ae59770ec1013cb2eb64ec10139e59764ec10109aea754ec100e8eddb24ec1010893aaea714ec1012f21d2a4ec1012e91ce1d258ec1012e11c61d254ec1010b619254ec1012d1d2194e81011ae61f4cac100e965534cac100dfd50f24ac1012e2ea30cac10118e61f0cac1012d2e9b0cac100ded5320ca81012921d2a4ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x56a91c92b11f1356e3120eca6480503c684056462878b904e11a82a5086010098427050902ea086013e30f5361415d57fc03550cc100d943704194c9d784accbc568c5a41aa5934cac1301d0c8201067fed3209051a12891c959192a4ca81c65ed3b06df29928100eca650772994e414ff1735c3b2a1e013aa324ca81ec9fd3b04034ccc49d0e42dd086013b40e6755996d16f8de0db9eb7c954a045ad587b27f56c10ba873804f3e31f737f0b7310804f92df190e81c95ed2b07193b4ac164a952a06ebfb1a810ba643804069f5654fd4b347d4750feda780570fecb8804bb4adc9e49d480fba72804aa003ee1c013e70f872180442700fba878044ee1ea4ca813664362805d48d3fd1d43cd0954ccc94dfd1b49bd000fba74043edd020153b46d2a90fec9880403550d4100d542504b883fb2de0147d4e70a8643804bc8ad94a9480f990f82b01d0c8601b7c964a076590ca410159bb2bf66c101597aebf66c1015e958eebfb668100253600253b00327a0edb988040094a8057353c624cbaed9b04062353abaedc9a04056fcaed98a04056dbaed98a0405fccbad98b0405fba8edc6a0405f94afb7edc6a0404adb7eca6a040563caed96a040561baed96a04053fc8ed96a04053db8ed96a04053b4a3b7ed96a0405394a3a7ed96a04053753487ed96a04047db7ec96a04053087ec96a040 0x1d96f54b058853c4012433c36067c4322260600626300f8006432506e3259281142d43dcf81199890cbbf65482410b8421804a8a12a54a810a0010801a43c90c01d372a14a41a8c964a0772a196410ba8428041ec0210c841438652a0772a0ca414b94710ba8318050e148681318520a041d0c4201003c96e90c8ca83b2dca0100ba72204b8838003fb254132b0e15e1287bc7c402a1c9c1153810f14817a98fd6f83b54ca010cdbe59364ec10770e106f016cc3ad8dcd94c9c7b402550d414fc5ba865a93b055f50a4afc49520e872180460b187ba32a053947e400e10e60625a84ea60bf802ea1c010eda878043b2e1e015003fb29410b7096c8d90a2d6f95d8bc90e003254ef4ed4f3ea8f53b048883aa19201a86d53b044422d96f53b04bac2a58ca01015fc44e50b863280400ae3f92af33bcb8d96b043f15b15a36a194e410ba8648048f92d12ca99764ec11bfda8f93b059328ca81ecfda6a054b14eb19764ec100c5724b40ba8328056ec18b2a354ec1ca8d93b072a358ec14ba4aa4b457c2360ba85480772a14e410086531042a18ca01ca8d96b04fecadcabd68cf2b2a34cac1015b58c4294af4b84bb58ad7e4ee4cd4bdc584e0734733d68401d08401282e9c8601290b4b201cc1e03075187ac7a469402a1c88100bcc1d84f57d4ebce94dfc68da0ba8438053a8c954a0402f8) (cond (Nat.blt j 8) 0x4ddc3f43f82ac214c8601151f8ba801a52e53ff280254c9c13bc2e00e00e2290f9ac07a03b486381c600d9535054fd9f41b4021948c10eddcb8529048300194c841205d44cc2902a83d8dc0017a17f3b73f92bb0bb0bd0e874b863a058c8789d2e98e810a93218042e5d2ea0e816a739274b853a0439450617652a6476085bc4b41ac2903c0da8000d9325053ebf64c824132f3ab67b005c42cd0c12d9a898caa42c10086323041faa0f64ac11261684f532d32b0e9677853a92b04e98073117116c16142b4b167d0076436041fd691288b9970e60651b4620060597c07f95891f09a99b02b80372e1410b8cb8d95b0588b21b656c12a18ea4ac1864a92b06a1b656c10ec8638057ecfda8a0590ea4ac1da6f95b043b699201004fd7914d99811c11d82e82bc3b2a1a010eda868051904dc7936a3e56c16391223254e3a64d92b06a1764ac10ae0b85218043b190e0133164ca52a04013613b66756f0763218051b02c0a5b63723763f446823c0760770ed07812f0a300fd955057b50f454f500d95250586324ba865a92b04a0a22f54390763108058b8da00643952b04ad02e190e011aa1b552c1032a3656c1502a82ea18a010ba863804021948412ad6274e900dc10f8288da8da18e1a910e88b896240a964380451200be3c20ac0ad103910bc02ac5939804f74f1ca8d54b04f03f6590a41 (cond (Nat.blt j 9) 0x47ff72994a410feca680401f823e7705b46f27e65a81bc43067c4b272406342cdca7539042dd042010feca7804f8c7e772e18a412666a80be007cdb9daec6d551b743f06b23976b42f46d532df652c1061dcb742904b8c035505411791be5be53a17a007421205bac9ac2e1c86011e1179156a9ba15a0417a1e00053203045e97adaf596a4ca811b517b67c1b41ac006b54d499c6f9d8c6fd3e5b8c68cdec6a15a406b61ac1750095425042a54860187a952a046985fc035484411a01ae56436400ed32507257b4ec10a95328057c46d42dcc86011b617e1a31a01a201095ab489dce42ec8d51fd49446e36bb3ed0e157533b1b0178cb7d54b0404235c895cdcff430b947d5230a96428046c5b80fa85d42f8ce006a95488d0dd3f5ba46c8a19ab5abd4c4bc4fb5ae4377b13308ecc3e16eccd4b845ac5d05bc5b406a8150d9ba06b972f813316f01a9d9d46ed300cb7650476aadcb653904adc3dc1ac0150c8416aa134190c83c372194e417231f90f263907532180772dd4e41006bc6a44c3b3f662812c7e50bd0b5afd2ac92f32efdcb743904bdbfb254e415e30ee0eba8780458ea1b256c107600dca87046942877218ca410feb748047b806730c7c5c8cf9c2804dc5f59f7654c82410e50e12ac006a5da508dad43b2dd2011786001d90c812e72e334388c1036ff5636a146517c13a0b1 0x485bd321bb256810e86438040515f0781b77677813b17016e57813d0e930fa9db0f01cc537774bd683b260e0177a4a477466c67a6761ba17f1bb36a1fb01bec182576345dd52ed823447f4a35213bd2372590a41b8ec96a043ae15201084a95c84f8d986802d4d23b0098cbc43d8cf46840060883ccc7704b64c8bddd13f1db83f04fc798a984a1bcb29b656c101290a76e4b4448b5dc91f1289db1ff04d903603386e00ec954805efc037259415a44fe0af1f1dc643290518dcfdcdc598797725482411bdca8d52b044f57bc4f048fb1bf56c1231b8ec64a043fae1e0101c8dbfc87654ab46f77623fbaec98a051b1e81398bc83fae9e016eb2242236234f74bbdcb865905cc1cb9c914897a19888943ae19201225ebfc98a04898aa03b25920101bf1be07c88c11b062384667a477a4f84e04a22ec6e61ff1fe5fe57a4f24b672c1e72ac72a7204fe5ec5e463e22122222443a952a04888bf47fc2e9086012231e7a4c952a043b290e0101bdd19c69c28c9c41b591418ce94cb47887950ecea55fdbec0254c94108da800b7432804863c0670089dbec7ac9b5dfd385fd578d6dc015084417201bd5a037a1e025ae93738621a043dcb863904d8853b2181822002dd0c60100b7434050cc6f0047c0e726633e364d963209053dc801ae019772d94a414b772900b86530439802ea198126d6ab)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x43c88f46d401e60629868862f3060cc21e11ae5af43b2bf6772e97b50e2009f0b98bc86c9ed94a04ac9d1fb94b9dc0ff8b2ac30032994c10e0738652a047842c08e4b1b16225bc349e4e1bbb7ec64a04ccc1f8a900709e07846b9ec949049c02ea1c817e95293818a017c34a9c3add0e015e63a6b7c854a048a4037215411a31a21b65e000dc967049a4876700ca8650772990a410b67a91b8667230008431206a1314ac11a61ae5f75b1ba6ed5b045d09b4a8f7190c6411ae07432707327807201ef86c04a45f5eb10a81bc0441835413dc3e80372a141061cc5bd6a14d8fb04b82d0c8601dcaf98b046b03ec3add0601b4c653a047bc9ed0e80261904117d625173ca8d92b042ea14a0122966162977bb65c82b0719764ac10eb653807aff71a810056b60046bd0036e20026f101e993c873b83b4243f43d427f653875de802774f118ecc80687a922a0610e85317a32b525be5c9c456d653a92b04183f3ba13d17c1680086321045fc3ec3b83a82d49b004ee0cec050657a622779e802fc2e5d6ea0e811e917d4630050634ec7a019a98a764007432405d8428d3d4ac41846a821a723a1a666f01df887604f46939018496741e20ddb1e893a9df038488eebb25a811e36ff66d2211fd1f30187de812a9de9980598dc08840060b48fc3f84d1e77f4a952777b7691c422012b36d36f123 0x400608c18a76eb12a060a5aa47062dcb9802ea1d815f85f476e2e8104b02e9d0e014e9a74c92b05ac000608418f646b46f1c81f606d1fe7bb4e9a65c92b05ab800af060a418a16e50608da8c014c80417f8009532105ff418f218acd6e519d1aedd324ec1766d953109072a194a4100c9325047b87d9a9d38400a82e4061e9af9ff17819f16f98c1090ae81b802ea1d012bb17200c952504c88bdda90037255c15bf0e84bb6272f20ba731804bca9f258e817f552f1e84bb963d21b047bd9eaa1b152c12b81e90b700af01fc28018e51e17ea7f0060b95a01cc7c8198d16b7f630892a3194e8126c0087321042e0c86014e71a4fed5329040354c54100b863406e3218e812691e636d00dc8650478c7887e10d8b903a98807e8aa82a1086011f21ea5f51b92e80ba091127014d1590af42b02dc2ac2e07982d002ea0757e37b72b15331e77eb53d1600ba872804aa1a060895887e54062a018720ba65380402994d010eda54804d0f12fd00a863304037295c11ef0618c18610086530050b02ea14e012b91eb5f55ef21fa5f8501f00638d9fda8c2fc9a1a6cee49fc7807a03e0ad58c57ac03f59541ebafd6b042bae3b1528110ac42802affb14424107e0ab643c51b046e0006733d27a2b40f80019802ea1901dca8649054b04bcbc09e1fc818b06a057e638738521a041bc7802ec02190c81) (cond (Nat.blt j 13) 0x1061bd2fc5d98c5efc1d5cec187900df4de573b80a57e2601969265061d0dc0a583a8aec7bce80f7fc25ffa9f2552810828d9fc9c018754fd16207e5af72126853b00ded63e4502bdca8be87b4eb8df980e87f87e07e62e7149a55889a8cf5cd0eca99314ac1164061dc1b1d9f727d52c1fdc9509041995cc037a734fdc9529041871068074160060aceb40375060f903879cea0de0389ee8ec03a9d0e014697bf2ac6e56a1119dcb8079c18293ab13e066dc6f95b05fb990f24ac16f7254dc82a101d90186e061a8ccd4da99324ac16f50018380f63723a80bd00c5435059dd2e4037255416f200c953204c954c4186527b66f531920b04adff7248241a86dc5b05b7fe1333a0010ccff59c59e4fc51ac0367060d01bdeb1ec83b6ea201064c88b81837645fc4f929cce427a73694331b866f4693ef0018320eb3284e82e743617e2e8063c13988e41938061801868062f9ea82d81a1bf99b82e90b90c01b10b0c802ea1c6010781b64e36f30ba7328044f0b89412d30186052c26500b864404ff471bfb548241943d52b0725354ac1a7c943a04014ee99881bc00e306094192f060dccc03e659354ac100d521505bc5bbced6e3b5528107a328015f5c9c817c0b864280725b552c10f300d964505a6fc963d52b069f250a816eac9ed54a0400b86fc53e325678002dcca3aff72a8122a570323 (cond (Nat.blt j 14) 0x403f517a17b0626696f72f30640e4dc8652907fb219641123063d418ed1b87ab2e057544f983b210e014721354ac11e07a5467005a43060d00062fd4bc1a12841800065e85cc183e00dc987043bdbedbd41c52c4816bb86c54b05bb818e4183ae18e01ebfd98a0552e4074072062d159978818e60a8621805ed578c1c21b250a810159c1886b1dad7e5694ac8016b061f02a190a013b60b40f51501b3cb865290418e6062f86a5df159ae1314ac10eb843804016706b6212ae3b40059459818b6064e0193400dc9530418a5060fd1bcfdcf951c50ad0a43ae9d2011aa061d2e1b256c138ebc4a827615a1062d4badafc1c8c1ab073271200163060f1eb818b8064d2d9324ac11418b32a90eb6438055fa19324ac1ebfd96a04182873a10013d4a9060ddb8dae419461a5060c49ac193aff7228100ed44ec03fb2d014a6060d1b83b1be56c16e51217a5062bc99d1b7c864a044d9ad319364ac1275004dc18a006299d2a14e8174a653a040214c94156d46376d73100eba640418a6b65c92b041835004c04c81975271061e82c5ff1fd018c18743e20096321059ecc63b4e94e54ed7e91a0dc95329042ec7e47e9cd8ee89ec3adc8601060dc942b19cae18f24ac10a407d7f60a1062807ec02dd098176573f076b4c852a07723e56c1001878065b54e15803f89b5d2e94e81ca53109040 0x156b7ab0698998d9cc627c007b403aea1012b856706c4b50eb8738043ae1ca010c6065841837060d559d49de9e1ea50a8163e0158d59dd8ccc1bfd5961ea54e817b24f80eba64804bedf9dee58943d8dbc01e7560009642305c8e1ea50e81064da1e990e817290b20a4b64c52b04289f8188018bc53e13e6f87f4439521a040437063d82c5aa92062c018a8061e90f019bc7246ec52642c060a9d81d89da819365c037195414e57292c02e9d941a7b954a054ce9ee59281722db9fc5b052d4c07c064b50983a990e015e643e0fea87807abf71a81eafdb6a05ec6d9370ac1010b92e43b6e9e011fa00dba8506ea371ac106388ff6e1b716c1c964329047e018a60614a200fac6bc28019f42f067d06a0669441d0bc7d019736f16b94e53fb7f777306494f8003b595414a46f6ba8ed6b04fe8fe0fec066a472066907a5db1b9b7258ca412819275632682fb1ea3f76311e957f4e30a7421804007a064673067b803ae9d010651ee0eba7380402a1cc8148fc8216d00ffd98c690485c9d38c1b0197b6731599402ea18c14686be63e63c063e0c9c67b63432610ed12e71deb8fd6b044e01a1ec4d006dc39818f87ea00fec685ca4ecc3f5c8d2fc1a19bcb8818b1307063ccfb047b91e00fcfec95290418f462c77e00ec9840462e42b15b7005f95e15d95d08dc18f4b7c863a05f9721b552c1))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x40236235472077067cc18f0522063b1d06699ec01a5c1d6d16c02d53f860d6c9db1ba94a81aa262c37d27900fed530419a937d0618d3945d00065d88d48d1680f95ef1ee81a2626e53443e0d9c81834060c9890d90da03d0737c0f5372dcaf95b0538c9d92908c4182f0fd01eb019a43ba3661610609000634622aa6255ff767060c56b59bc022f4a52300715def1081ea8f9d0f4036a15417b30dedc1a2152b4e1b7ca54a047d404a222d22c06e4f93e400da863040372a00100dc867050dc19b6436a190a414d00ba8708044f90f1e8819e5063881a6d064886069c0183e065f36a194a41064d419330c7b92e418317fb27f63d27d06096e1b24ac10118489418ff060ec197973f571437472dc65209045fc2950ec182255ff18e92c91c819766b03694391a340022343f77d063f486655f75ff6a16635fb4342bc4350ecb7c843a04546f369438c64d52b04182f00d5213050cdfe1143800ec86504043a1fe4f46b61373c4e54c2df250e8113700196a271165060c89b97d001fa06585ae51c07ed0dddd5c066e018b54e700cba81041a3f33b006542104196f2b6065d4196d061941861060fc183b078063cc32a10a01060b8a42c3af42500ca872057bc036a114133f2af268060d02fedf258e8100a432506df290e81ecaf54b072bb552810fec878044a51f84d801ee060e54c54ac183b (cond (Nat.blt j 17) 0x54a4da000819e8004064a400c1af200206bcc0066e93b418490ccf5fb1fb819a853c090bcd8d2700278276277066e41808007543104cedfa8193e7e852823d5e2653c92b054f5fac19a35252b8cb65329041978dc65329049c468c3ae1c20153c87a920a0419277a301906ac5da02218997b1ef1ad8026e26f5480678d877b064a5db54d5de4197f0df959b4cd02521065ad04479cc061b5bf59fc19ed2f46a11384342b73334ef1342b5009b49b8197e7e4cb8653905de4192776b53377776908398acc19690fe38ad4794a061adbed9fc19eb009b1da1dd94e13a8197c7e277806499da93b12f48a10c41976094901968347909061a9be99f819ea01da47193ce99724ec1012f89a49a1080f00532100419bc06ac9177406489d99db81aa742c52c00da86504197517d3326ab2ccb07763061c52e0aa89f421bc5f93a82e36f52ec6776af0619418804a22661be0c406191bd0183e67606790bac54b3009952841961334192cb724c8241c93ed2b05bc4183b06786593486c1009809852eddb418fb7674f34f1064f4a92dd724ec1127fdc932907fb24ca411a9067a90c91ac0da6532905eb819664e8012d04767063d5ce54842a1fc5fbd9dd9a4014c8501065a8183a7ea23fba8d96b057bc19633244e5008e12b419a8066881e549034a45f25f6539321a04aa1e8d7b4fb8da11061b419ab 0x5ee029d0ca011ff064f418b9fdc6439041aa906c80197c37e5ea074068f02a1c86010ea721804036a19c17f16b7067fc1963065844f95ce99770ec113b136067d19929ee4ca81b65dc3b076e7f0ec1135014fcba81cd28419b20647b606898196824edc03f72941156d53d832a0ca010a2da8f53b04196d068c5f8ff6994e41570067b8006a06b2e5fdca86904ae419f4fdc865905fadfc4cd86b0006b066a83068a8e00dc937041935001981ae9069065f819a4066a1a7ac067f0193e5a6064e01936dc9321905cd40250c8811e0009743704193d1f423ba7c953a0403658d410659cecc1a7d0689419b5066ef597e4ec10710649803f719410678c1a2f066b55959320ca813a3dc8f93b055ec19a10679e19724ec101d781973065f4f7a157b067f7f64c4241194d15e19e83ae9c6010eba7280419e200a8720069f24c6816ae18706890193672c6b620f018065dc9065b55d5abc2e9d0a01a7c964a05084623a378062d54e529419b7a7c932a04ceff724c241dc9f53b0419fe064c1c99ac29f254a81200521068f114fd06598196c065c003f72541773069895b43d0032a4cc1061c9fc98e98bb727f4ec16fd064bc18f9063cc2e9d0201067b97c81ae57a06fefdc653907f7254e4172c065d819f864c952a05a8e9930cac16fc0ed864804ed419f3865d32b069974cac1066b419a7561)) (cond (Nat.blt j 19) 0x418818d8890a56801b7f009543104186100cba61057a0da0192a6ea6e67e6066d019b053c73cb86c32b055b1a9d6a0025909c153f0659019a8066a802188481c65fd3b055854e803f299415710fca8780559559005ae06c942f81b763c19b365a5fb1a2062069941835008653304192406bbdef83b60ca0106aa403614c411c18782ee34b00a8646056c41a292bb1aa1ee37706dfc19392250c03714dc106690032e32f0b8063fdee41aa50e36f938fcedf218a81064e9d29886813236791f672f066953dcb32b068c40068f018fc7b606a88182c068d8372e4f100a8642056ac594006be8ca82cd5fc1a3a063e9ed01aa05f606dac4066a019a206c4f00e1460067b992a0ca814f701684c9c1af80b10ad301a3806da402614dc106695bcc8065ec1b39063ddec41a7d0bb0609cc5ed17450b8c036e99415a636c14fa803219081727065f719364ec1b65d93b04c841a270019ec1e7864c32b04da4000dc8350403724d41067a01a40068fc29819b71198c1a2d2297ff0669c1a6701ee8295fe818bc06999e9019a44bbc96d53b040068f01fc28dee07066d15d8183e6606343e52260659003190d4100ba8650419a23a40698887f26e0067f8196c00ea9640403718d41eafdc9a055e44f4056907a068d81e41f55b55ad2acb7ae068b819b4066b95c0196e06ad01838060818e98b818243bf (cond (Nat.blt j 20) 0x5e13571f687964c32b0659314ec1964c93b0419fd068cc1a2300dc53505cc05ba6dc5b056bdbdc068e95c12f604ad11ba06ca99b99c06f01a3c0c1a2e060241b680ed63280405fd3185925c4b5a3a51b83ec0edb87804036e19411b806bb19254ca81061ec187927043506a96d9724ec10b5067e819f45e3b65c32b04196b06bcdfec024e5049c48e1e98ca8100d653105cb329b54ec106b956f95e41a277f164a953a041936007383f8489dee192a4ec1067d000c48019f70050ff067e80101b7d0097637040101ae90040f7380157a8a94018688015ba4011bb000c183700206cc8006ab43c4dac3c03d0da81e01bc1c18c4806ad419f7067cc19f57257275b33be6a15b82341c19ef114f94c2e1b14ec1c86d53b057a4ec4ebc8b8036706aa96f43b8da03b43c4506ac819f006c06d067d1c88eed6d659354ec14fe7235af67d06c883a41e699354ec15705f057300964350419e962d0726295225394305262b05f53a8016e41a01a53ed06280fe42f081aba7ee064c835f0069b803625b83630ec0670686293d89cbc0196b53b4fa527069c50b83f41ba462b070181a6dda65309041d54a1fb019b6066e9d895cd6bc3a65c32b055b41ab5067fcab0e90ddd7c41b33566065dc19b10b93f8016d4d803a53dc3e8cad5a8b568a64d32b05afc19ad001aa05b333f33d33e0e74f5294881a6c 0x1003085b8183b003401e989c00c197f0030727720030773c7e800c5a41a68002168069ac00664133890742859859059cef8b06ca0742142600eb874043ae1c601062b8197462d6cac21ea4c6817715fe060ac4a02e50b81a31b7ca32a041abe726dcaf93b04edd68c006606a06bf81b8406d1610676018b073446a06c8825fb56a068c01ae60fe66800c5f313e0690650668c1923739060cd6f81b2b5bc7b566706b9400819be007066070951891840141a6a005742e1cca0100362a3c00c1999e8008eb99dc0082cc0098a40131)))))

theorem ok : empty (outer blk 21 700 22 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 21 700 22 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c9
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,false),(294,false)],[(1385,false)],[(1110,true)],[(1144,false)],[(2526,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x10039c1d908601003a03cc1d950201003c41d94c201003841d90c201003b41d948201003ac1d944201002ec1d904201004b803fb7101004b003fb7081004a803b72d01004a003b72c810049803b729010048c03b2e8c1004840372e8c1003fc0372e84100428010d0041800c90023000b90f900edc940400b700edc910400b500edb910401c0372e441002c403b6a44100500dca910400b00ec00cba950400ae0ea00cba930400e800cba870400e600cba850400e400cba830400e200cba770400e100edc640401002a1d94100000003c10a4009876504007a00ed95504007800ed9530400c03e6154101507c00987550400a600f96550400a400e96550400a200d965504007b00c874104007900b8743040077070009874504007506e00987430403c02dd900100d00a7640040341bc021d510100c00a65420402802995001008008654404018021950810043c01d951010000002fc13001d9508101100ed9350405c0261cd410018402594cc10040076536040000002f0401d94d0101500874350404c021d0cc100000037c100ed925040000008f0402ea48c10040098727040000001f040261c94100b009652704024025948c100000033c1008742504010025944c10000002bc1009650304020014840c1006005210104010010840c10000001fc10032103040000005f04000013c1 (cond (Nat.blt j 2) 0x4026cca5210904026af952109040268e952109040266d9521090402641b4985210904026223996521090402601bc984210904023e230874210904023c964210904023a0f1f5421090402380efe5421090402360ed9542109040234fd32109040232ed32109040230dc3210904022ef93210904022ce93210904022ac932109040228983210904022687321090402249632109040222f532109040220e5321090401fec5321090401fc95321090401fa0af54321090401fb0fedcb80401f90fedca80401f70fedc880401f50edcb880401f30edca880401f10fedc780401ef0edcb780401ed0edca780401eb0edc8780401e90edcb680401e70edca680401e50edc8680401e30fedc480401e10edcb480401bf0edc8480401bd0edc7480401bb0edc6480401b90edc5480401640eb75480401620cb75480401600ba754804013f0ed654804013d0ec654804013b0eb65480401390cb65480401370da65480401350ca65480401330ba65480401310d8654804012f0c8654804012d0b8654804012b0a865480401291340d765480401271320c765480401251300b7654804012312e0a765480401730edc6380401710edc5380400fd12807654380400fb126076542804012407653280400f407643280400f512007654180400fe07653180400ee0764318040000003f042a608601003dc1d948601 0x100d8bfaea4a4100d80df372ea4a4100deb72e94a4100ce7fb654a4100ce8ddb2ea54a4100da7fa594a4100d9cccfb6594a4100ad7e6194a4100a8f72e50a4100cc0db32ea50a4100caffb64ca41009f772e4ca4100ca8d9b2ea4ca4100c97b654ca4100cdfe594ca4100a966194ca4100cb8c9e61d0ca4100a866190ca41007b7e550ca41007afa550ca41007a4a926150ca4100be0cd372ea4641009de6194c641008e3fb6a424100bcbfaea424100bc0cb372ea424100baffb65424100bb0ca32ea5424100beffa59424100be4b97b659424100b8ffb650241007a3fb5502410079bfa55024100790af7b655024100aeffb64c241007fbfb24c241007fff724c24100ae0bd32ea4c24100acfb654c241009c8ae661d4c24100b8fe594c241008c66194c24100aaffb64824100ab0ba32ea4824100a9fb654824100ae7e59482410089e6194824100a87b64c824100a9e61cc824100886618c824100abe594c8241009e7b6544241007ee61944241005bfa5504241007de618c424100a96594c4241008a2610c4241004fe550c424100aa3fb48424100a9bfa48424100a9099fb648424100a886b77248424100a8069faa484241009fb2a084241009f099e61c84241009ebe5884241009e06fe61884241009dbf9484241009d3f5484241009cbb5484241009c371484241009bb69484241)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x552a48681011f11d61d2486c100fbe192486c100d8cfda152486c1011be1ce486c100fa618e486c100fc214e486c1011d594e486c100fe210e486c100cbd50e486c10118e1e4c868100ccd524c868101199d218868101191d214868100cb5520c8681010a8c9d94681010caa6e1c281011aa086a42c1011a1886a42c101199486a42c101190c86a42c100cb152a4c281010c90ae1d2542c1010a61c6542c1010f2086542c1010e9886542c1010e1086542c1010d8c86542c100bad50a4c2c1010ca0864c2c1010c14864c2c100b8d50e482c100ea2106482c100fd61e548281010a086194281010988614c28100f80c5d9428100ef908885d942810108085d0c28100ff9085942c100ff0c85942c100fe8ac50854c2c100ab50c5482c100fd8ab5085482c100ac5054c828100ee3fb6ea64100ed8fcbfb2ea641009f4fc372e9da4100bdbfb6a564100c8ff72a564100ebbfaea564100eb0fa372ea564100f9b72e9964100ee4e97fb65964100edce98f8b2ea5964100e90f8372ea524100ce8e88efb2ea5d24100eb3b6e1d24100ea8e8cdefb661d24100b83fb6a4e4100bb7f72a4e4100de3faea4e4100dd8ecb72ea4e4100dc7fb654e4100dc8ebb2ea54e4100e84db7b6594e4100bbfe6194e4100da7fb650e4100da8e9b2ea50e4100dd0db7e61d0e4100aabfb6a4a4100adff72a4a41 0x4056fb7d654a0405aea87c94b0405a05bcba9c54b0405baba8c54b0405a8b87c54b0405a6a87c54b0405a487c954a040561b8c654a04053fb7c654a04053da7c654a04057c87ba54a04057a87b954a04053757887b654a0401e557687a964a04057487a954a04053157287a654a0404a6ec9fd3b04053fed9f53b04042f954e93b04053bd96e53b04053cba9dc3b040576cbad93b0403fdc76d93b0403fdb76d93b040479c95d93b040421a54d93b0401b3b7d983a04053a874c93b04052c568ba9c53b0403ef76cb83a040534874b93b0403ed76ba53a040530874a93b0403f1854a93b04052c525874983b04052a523874963b04047e521876953b0405264ff874953b040479864953b0403e54a0854953b040520748653a0403e3954e52b0403b5c76d92b0404fa874d92b0403bb543d92b0404eaba9d52b0403b954d852a040522ba6c92b0403b3543c92b0404e24feba9c52b0403b154ca32a0404ea874a92b0403ab543a92b0404e6874a52b04013387a962a04013183a962a0403a554a952a0403a354a932a0404bc4b5874962b0404ba4b3874952b04042d864952b0404af873952b040429863952b04043c843952b040425865932b0404ae4a7874932b040421864932b0403ff863932b0404a8748652a0404a6748632a0404a4748532a04036d54b821a040363543a91b040369) (cond (Nat.blt j 6) 0x51c1198fa101a4cb8d54b0470b842180612a54a810ba8438047d01d0c86012b74b30a96328044e802f13af4792b30e50a9642804056554ba41b5890cfcc942bc2b4ed55d15e959d19d0f44b4efc61c817b24a1eb2cc4b5015912d942e85a30fecb48043fb2de010e606a00d965704cecc842ac2a4ec55c15d958d18d0e44a4eec0354c94100d5425042ea1ce01174cb7d53b072df552c11e20b74328042dcc86014aa01a932ffb6a810199b6ebfa6c101991a832ebfa6c1019feebb7228100b8d9f32eb662c101487b5fe5ac1019e32eba5ac1014876dfa5ac1019d6ebb71a81019cee3b71a81019c53eedfb71a81013df1fb69a81013dedfb69a81013cf1fb61a81013cedfb61a810199b2eb65ac1013bf2df65ac1013bf29f65ac10169ae1f65ac101692a1f65ac1018f32eb61ac10138f1f6a1a810138edf6a1a81018daea325ac1013858d2e9f25ac1015e2e1f25ac1015daa1f25ac1018baeb2a1a81012dedf2a1a81017ffa5bf96c1017f765bf96c1017aaea7b56c1017e579765bb56c1017dd78f65ba56c101885492e7b71681017fb2eb656c1015fae1f656c1015f2a1f656c1017e2ea3256c1017dae9b256c1016d7b67d52c1017896ee61fd52c1017c32eb952c1016bf65b952c1017b32eb552c1016baea7552c1015df2f595281015d723595281015cee3595281015c71f595281 0x43f2e1e010a40715bf0f70ad06f0e1070741b0a1250a144a843fb552011c036a15c100ed8550403b695410fed8680418e19364ac14b134abcab4aec18d8a0f5f544fed1dc28cd8524c053c0a6507a81a08cadf6152814ef2ad5f84af701c81b4053a3b8a86d95b06192a4ac100da87206df6192810fed8780761ba56c1014ccd07d7c1801d039c2c43d41c49c4a00d9526052992e0024c84c12a32a12af0b852180565fb0ba64180579fb6a14a413ec4c1d299364ec174b853a0519b6a14ca4132f014a82a01a09a03b130740fcb73806df654e81cb8d95b041a02ec6d53799217912ed2b42ea14a01da8e95b06a1764ec1242e14ca01a64d52b053f82e990e010673bf01480184e57c0b457607e00865230699764ac1a85d92b043fb69a010ba854804efc1853ad39c2ea0ca01da8e93b0400620fcb72806df654a810fcb74806df655281572e365ac156f0a75690fcb718041c0ce8dc10e0ed05c12896f56bcc65a932a04f4bd2615edf4c8681464b74d93b040364c9c1012956b15a41accd4500d953504fd0e896be196a4ec1248a50940364c9412ee43e5b523a0159419cd9c6ac647b3fd00d9525056950f2196a4ac1142ea18e011ac23c57e076310804b9401a847c5a30622f6207d890ba8648047ee1aa54e81202e18ca012bd015b8be1e2f262d3b636832e0b80b657d5a3570))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x10e967e65ba82a0439d8c16c09075321804310c8601191e313594e81018e16132136603fb6da015bb1391f5245f43e4667a2ed159e02f42b8384cb54bd4b6d9764ac1d65e92b058a72ffb5a81015ad59c2c82cc057656eda8e54b042ea10a0100862f344a44b4f5b33e54314a1eda8659041a43b2df6a128107b66e07d3630e19294ac106266f572018ac1e818002e1910107b3a80f1fe95219043c406385ac12a00ba8660588589c51211251c3d4ef4fcd0a56bdb9c884994384856d4a94a70cb7438058e99a721b656c1216941c832190e01243b8a018cc3fb6e2010fedb78056943bcedcfb508c2c486e11fd1fb23f00954350559928998dbc46886901b41883fb6a2010ac0b1da6e95b057f82e190e01b7da64a042d990ea4ac162f0e557b018b15f83a003f2dd010a90e80fb3a7682ea1ca01682f6df6592810a95f73c02150841008542304021d084107a0fc742804463400b8544042e32e3b56c10e54fb018d55d03c8e995f82e1082010b60054201054d0dc14bb1f6552814a547b4790b8642805c808da1aa552816210aa56d2a507632180406e056d37728b0ae07b5e91215e30eb3eb43b52562c251ac28402615041008650306196a42c107012c0a80a5eda850904a9c9ec1b91f42892f596a486812be2b80065106058c99006310204d997f88b1a3fc4a036a01594dbc02ea1c01 0x11fa0ba6518040005321204010c8481686c4696e1354ec101bb9f94039509411a91bd471009542504ad06bcdc819cdb81d401d0c8c163b43a952a0401d90d81b7da43a043b769394ac163a952a042e908601245ff69b952c11ea0bc0ba6428057c400670ae1aa0af0b063417e47c4b25220647b5552f07a07b8589aa99652a90b0458c029948c1eda6529052c4f12137f37d3a50670cb7318042802c56b7da63a0612a4868164a921a058ea486810cb841805bd85008643604210c86010863108042a90a1b800b84d93b0612e94e8153feda5329050a006234f14ab1b767900a652504ec9507c17c07d07e06816c576574b86d92b041a0e959c5706a23b06901ab9ab01ed3401e85d85e81f18805a91a11f93b9b9daf4d894d3fa5482413b1009521305576b12b1fa1fc00a5425055c55bc6c44ac1e96fc32e1ce01b7da54a059c5ae9ce194a8107964ba52a0432dcca0107964a932a044b91129da5e93b042e94ca015f113b077b7d643a0432d90e01d64e92b05b036e194a41b86d95b05ad948c006816806a0fedb48057b44dd8cc5ad0d51ad7dd9a41884f81c9de55a432dc86014432dd06010cb74280418402dd09813373252f94a52ad00b4324054f14e83fcae003a4c94100e9525049b2dd764ec10b10b2b4d863a0431a60fa863a92b059cc1d96fc01385e21605fa336a3a4ac1) (cond (Nat.blt j 10) 0x5cdde385e4aac8d407686ba5a846c0be70f23866e1b50602247205386e4507189e8566a66cdb7e95b076e3a56c11a545d2e14a81519e5dd951a04c07646b64e80793e61684c4a5501addec1b69ad48cc4803fc491dd07ccf9c06b67af6996b45a26be16b16a27416c01d85acd6851942dd5208c599c6b9ad5eb99607f5395af58d41d4a148b403fa550113617037e6621f31e03e272e13c162c7d964a044f87d47971f6a128116616801cf5abd5f51842cd11156b94c9bc31665a372bdb8e96b04073b4dab42c4f0fdb878076e394ac106ddb8e54b047d14a1ad12802ff6df94ac10fdb748048edb86590462a374ba52a0436685a2765105cc5bf1f61928101a912d9ab84d84d04d431d0860147d012d16804d06d84cc7951f006fd4711032e08601012a52c44f0bb4bd49ed5f401bf1ac019fdde0300edba5059f07e839c398673b14eb86e840eb57046c019ec7e43d47d47c42b802ea1881176a3a5ac10e856d4ff2694697365fb0ba8218076a394ac101c903c07b07c03c43c99d87807d12a018d90a95208042a5486013a437e2ea061982ac7943f6a1e010e30791a03a700fda55046d9ed56d01ed7d803fa55411e15f327f49c8ce103c992a54a8164a953a05cb95dd1b404a606190183921c93f94c4241da6e53b0425622ec4681b3007fedf658e810ba6328058ca546c1012d7b6994e41 0x49d44f86c71f590e8101cb54fdcdd9858d42fdefdcac78080f6540061ec2a9b914a832e10a01653a90b06e13a4ec13f30c8432804031d0d017250c732180407b972706081e27d0ab0aa72556d5f372972f6bb5ad0665ab005421104ae01a5de81a83c88d048c3d12d1b0629de81df9df029c1dc03b61941344a08677675c86d92b06e17a4ac11694a53393354832108601418520a06e13a4ac10db84180406fc57a7261b54707e51431cc42010053100071f698e816230ee062a48d401e8061edbe1dd01ec32e152015757214f77af0d94ea4ac13e023c2c5e0c0118c795bd54f5bfc214c8601b85e93b07fa4c4241fe93209053d5ef031d0420164a931a04501e99bb95b1be001d0c8810c74318045bb1f6992810018286ea53257227e7601fa062c1bb1f94989ee403f72d8106f06e23372f2675676f32231eb2a92241bc0c7bd6b50ed8ec48c7c44a080018266ea7e306e06d6e82665305666f231e955c09f1cf87e0974376422210aa088dad002618d411ef6b71ee001b1b981a4901b9df801ac1a9b948bdcac98d58dbbc7fc79ca946e07ad6a50dceb51b48ad8e6a0f64ac174ba83a05d6ea0e811ee6c4908f0afe953290405682747360af5605281f057253e5ae33232e37642c3e26342261f747436465ba32a0404fc445f15908e0076b0636bd5ab46f0e17c3fae1e014403b6e1c1242)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x112656856a1380692b4136c7da43a044c8006081db16801a01829060cc3c8ad8ba95f98e860095211045b92e40255054147a1a03e02bb47e0c3a1ca95a36df952c1673060063e4d4332018dd9c19007682e657a3be2b947c77207e1f80f90609d5999c9c063e007f5063060b81939767635651a90b055e818234f816a0e80ab768061841fcaf95e16b9dc1ae080a9321805d8d3bdfdc2e1cca0115f8039c47266fc56269bb8e954a05fcd0b428c31d0ca010f4078011f5d856a5dac18200bf16b07701d80af9c7fd6f423b0e62aa5a876a0ac0ad320536276175063c83100761060e81e0addac5acdcfd5ccaf5b7fc6f323a0e52a95715bd7692761793e53c2b14d45d36dfa4ac108abced10f9c80d0bc01fadcf5695d9d97fa0a92fd2737ed06080aedbc48e02a838d8ad3bc5842fc28828c18242a756f7617752ca3391b5102ec2e061b472f73ba52a057e05ff136dce8101bf14d07b032190a01011a001d0c9816e73fb2247331ea4a18e94ac1c7d863a0406684644680b2214b8480073357b73d3dfc01fcbcc9a5fd9fe81a421e36671d19c07e073c39fbc1f8bc82e1cc98813904d82d01dc1e1cd0182d06b2aa5b06f462e7f11ff1fb0ae01efdef5cecedc2ddcc57fcd7ee4e31350b30760777f85af7ad7a94730b43c4d84e06369067c74d93b07597a4ec17f27bf0c6fc6b1bc5cadfb8a 0x5ec818ab135638364060986817e0b819f85f98b9ee8fa03987e1c88a806902ac187b0b81a50819624360bb6ea5b4018b59f4988bad8caa42c15ae5b2061982e48c11e0bd00062a8183b061b1500feb9505eb818a71321317ac2f67f22f732a62a67a7b653e1b012e1c7d9cf06bcdb018f70f47206fe27532e00db87004182127722a06b2e21e5431084a438449c1f030a90a62f11ba07e22d01ea99e14f1d817c9ed13b01ccb80183a01e9c183b7ab062904bc4b9ea56edecf1f6952810be1b364a532a044e5e8c0060d019767a65e00a94218058c418647a706280d12b00fedb10531295b67ae1674b413500b9540044871f6d52813ba0b823200edb530403b6d541dafed6a0403fad541724ed6510905bfcbb44dceac1860060b459da95016546113211dec182f0d5e5dc59cc02590d410ec016ccb884ccfeccbc077a5ac7a40752e0384fc0061e418275b177b061d03fc3f9de4bdd68d6ade8c2c803f6e541074060fc183572c2731802a194410ba652804fb92e0ca8b9c2e9d0a01063899ad78cdacaf4d9c5f1aa4182574a653a05be9bd8b9073a23f413e2bb13c57006f2ba204e40060841bc183a065941830775061b82b0bac03f6e9410f80f72bd7722f05a466077c5a634712c1f1eda65090769bf96c1060cc182066c720fe9530905bc4f950cc4c40394c9412bf3781391234a213a) (cond (Nat.blt j 14) 0x5af9ce190a81397a4a980063acce418e50762818c5d01adfc018e91737ee33862066c6bc7f86cf25098e204bd9d04946f06f46fbfa994a41371061a4186566d123db8ea6b0418836e1ce012b77270e923373d5372a453f1bf064062d018b6217bffa94ca414a274ba53a043f159d7a49e43bcc95cac3c58ea546810018e4061d5f9ccc4800cb74205306294cc418bd06e00feba505a7e7063805ac5a8d8d7dd98dacdfbc18a25771e91677803b694c100fea5505d9469459c1ece8d92ac2af13f08ac1afddcd0e53dccd00061c1ac0187f5741e6164060f87a459479c033f060dd0e43375332119a47a0035f80cf84f84060d802ea190137300a86530599948007bd33b63b4bd32e6f94ed06516369aac21e052b531061e83b83d06ad7843a129c3c82dd6f438c0062e5ef0ce98e92f0cb5be019a4738007321304c947c13ac18d01616a97e57f372f72d4a92f4c73d92b041f401d8c8013b5103902061d95ac1f84d01fc8c07f19d4006013e55ee1a99ef03bc6986dc18324a25680b70ed738621a056dc2f40784f137b66a47ba0065320056e43b06d0398182f5655390b401c13a45ed17f18c9a89ee08061c58f03acda0182e060a8b906cd590513207e47e0bf00a6535043c86d93b053d855b60e35205367260b101bacba16d5c943893fc0062b581363439c18287b00f1158d8cd0627c0ae 0x1b7c641a06a364ca8100db712043b6a1e01668edaf96b047b4af00065068064f1e6bc0688018f77e26a44fc4fe72a2ed3a03af00b7434052064a8186b06194183fb63c52b06df2592813ff0edb638051b7c643a045063d1fcd7d50ec0250c94100dc94306df250e810019337dc065c9acc19f7063e3fb54824151ca96c64d52b05586d9354ac114ab83ad90e013f13b5172ebfdc6a04263c63a10183447001959ab54f42a190e013ee7284a01bb0eba87804ca4ebc0064a5655aa99c93b0db95813a8aed4f86065a5c8876f8067d5c98192163a3a61aa62e36336d20ae8db0500643250590e54ac1620b8d964a04da006604419254818fd62a00da9570419646fd00da543046903b6e1e013b56336f1067b97dc2a5c8601066fd6f1a88c80a806c468c18bf1a17be5e0426b8d942a04030192000dc957059fc19e3062e9e9599c19ab062b40314c9414ae6ec067a57c8193d6f600dc54305be51c61ea4ca8162c0b8721805ffd0ec00818600023bd003063e0037258c100262a01ff5fd5fcc18ee17917819ed5ecd7d4cece9c22a31637277af0ac1bf1be0055f07f26e033a3a6061a03a424bc0c2c43b1fc03b400845ef6fb06685fedfc4dbdfcc18ec17717623c3b13393a55f37b16236bf7f52a85eb0b81bd2691bc0e50018a40dec9fc1889fe8db9fc818eb17617523b3b02a24663610ed7a6)))) (cond (Nat.blt j 22) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x400eb4a8063f00372a1c14c5b84c52b04f0a84218048893f7aff72a810b400394ff83ae10e0133ae3e56c13fe390d40066e8398388197506181765de148803719441ed6f95b041878065c002e608410eb8218041a705b6b7ca54a0403729441edaf95b041dae3b592813f3a84d92b045063afaff72281843c52b043fae9e013f142800c8f21364ac1438652a06df210e81002d5fededd90e486c1531920b041d0c42010019a5064bc500dc95304bfd59adf254e81b7c954a04fd4fd0187e01aec192b0a9066842a82b428c19e076f7216e9069b01a65068b558d9d4193c06588192f0a0581827fed53090428c1a3d53063a065061f19801874064c0fc828403d50d414f956333a615661f64ca815418ac062a819776a207c587f4b062a0198d68037218c11c35d0ca01ed7f54b07b63e5ac1064dc3b61c601358c43b5c420101ac419770a07cd069899ac1d81a3463127f64c932a0418b40096425043631002801fdd881a3f066cddb0fc0e80ed0ec07c40065cc1fc1f09b7c864a06df29928186c932a04037298410a86218052430447d4f00196d0756a76a3076079068e19841b01a2a6274e73280ba72180403724cc1a7c932a0418760658d9b81a2e364ca811e800a8722061f24ca81061d54ac1a3963f3ae12d0a8642804bd6593d4ec1641950b04037219414251e4c64d53b047a4186c (cond (Nat.blt j 17) 0x106588197c4f64ba00ca87007597e4ec112827500ca76507aebf5ac1a65c93b0419a3001a2d136137066e01a2e13913a5ddf83e938819fd064c93d04b0c00da953041a675a35675a14e7ba6d95b041932063b17067a52066e895e446047047e066995d02f0036e194100c653304cc9ee018f2c65d93b06d9764ec14ae065d09ac03ae99010fa7f1dc5f93b0772be4ec16b7065958840066984b04bc4b419b00688c4c0b952e019284ea067cc3b6e9e0134036a4cc106099ed1d91d896881aaa6e86e46a263c00eda840418e70639419bc0b74208043b619201b65c32b061974cac1565065a41977c65d32b043bd2888fc000953230418f47ac43e5b200197b1240668c49419f90669448819f8075009543105da03912b018fc4be00cb765041dd32b9063cd1a82f54fc2fc298456d531063f729b656c10a637611db81b819aa7ae432d94ca41065bc196147b0e8238003fc19a0067cc19f41200fd0710ba0737b2062d02f14f104a8063e12e8d066a01b0036a48c14190f64ac1357c990f24ac15e9065e5d064bd97b71be56c1c65d92b0587419aa582c818a1061d402e1490134d90188196a410bd2c0036a11417038e90f64ac122fbaed64a06df290e8134acb29364ac1003c5e837194ca410658c19614a946d0bd22a46b761064ec7c00065c819e6005432104037248c1c53d92b056ec1923 0x12354abcbeda6a054d43b2dd20106653c17b067802e86006b81afe0eda748043b699201a75d93b05294f9019f8060f15814a019bc0b6b4c653a0401aa1ae06da018fc1376b0064d0192ea7d852a051e88ebaf98b054c1e001a7f1ab0fc57f00da85304032a14c11ea1724ac117247c068dc1928dc8f95b07b63e56c10bd52a6001a51a163b7e16e56ef25d2a14e812b2a3656c10668c01a25361393b27ec001a7517e1a153712b56a1364ec10ba84180420639418a16bf73d10017a17d491d1bd82e9d06010b74108069d324ec1418320a04197a2a9ca8d96b06df2a0e81005d819f70659419f94ff6a50dd9c1a281c3a96cc3e8cb050920101c01721750095303041874061c81866067914a8bbc4a44ac183012c23d066e00067cf7194c2412dd88c9c2dd086010e4001a641704ec4ea0feb748043fadca01066f2dd324ec1b7c952a059e03d819fb060f9c98016a168067ac59d3cc19635254a34b1064e42f969c3b819ed320063fc19fc2c6103f53945065b419b90b200ca87206a1b256c14b7479005a1406b90183a06481c8818419f7003e419794e10ac0e6066d4183d673721067d80163068a4193e520138068ac9f43ae192010a400fecb4076e194e41b8c932a056b819b2060d818f84f86fc12c067c5de9b4644ba066a8016113e066e5f8c18fd06484d865c93b043c81a6c066c019ae)) (cond (Nat.blt j 20) (cond (Nat.blt j 19) 0x1b85d92b0494b30b63218040194c841cb6d93b041a6d46407111e942e0c8601326cb8d93b040063a20caa42c111ff5ab41ae424b001936008632306e0f64ac1333cbda86a056d41a65068cc02d948c143b74cb83a072d764ac1066cb8d92b05d32d4e8164b821a05cdc1aba0edb54805fcad4f64ac1001aee1fa1f66b0060d86919f019fc4646766ac062a02c831802e9d0810ad07f067dc19f956938ca400a863280549019bd5677c1a23b4c863a04006ba01ae91f5060f45fd9dc19f706be5969c66f0c46ab060c43a1a84498247a6fd41606b001ae81f41f0060f05f99d819f600dca8107b6be62c16a26a8066d019e0069d002194c41063c619764ec1a85c93b05efc1fc1ba96fd064f419ab178241a7e09114006b885e01d1d2a0ca81067b72a364ec1007ac1b3669ba7d832a052ffb63e4ec1068c6ebb61a810078c196d0c959a007981aba1e206ba99e0182e061d1be019ac1818f6061a0ddc1a341700760c192c1c4069d4196c74a852a04751801c901801a41a6c7ba061c001e31bf008632504193406b9b2e18ca41068bc186f6730669c96f30618c18f1863d92b0430eba74804d001ab21be06c9c182606b885a198019e000dcb8107b6fe62c10edb64804fd019fb067f43b03b6dd201061a02d0c86017c19b9dcaf98b04306190fb1eb8f99d067b9d29886815376a14ac067fc01b5 0x156b7a9562068e5eac2ec19a50f300b8731041a43b4ca83a04e8019b7065cdec4182f0f6009bc9b03e01a706ae0f47b07e8066e03a4026e06d8c9bc18b70c1f9df418f11f96f1069c41ab75f506cc82d9ba41ab5725062adc8418fd4b92eb2a400ca866041dc1d42a419b44f3530009b09a49b41ab55f306cc04fddec18efba6d93b05db02cdad81ab06fe6202232a100a863307fb698a412227267a000a86230418f3f9632090419b8060f9ef83b40267067ec19f1060dd2981965a8d954a047f87f4036232e2a5060d43d5de5ded0d8aa9f9c183b7bb0ea001b3806cdc1b362632644dbb04ddbc01b6c28183c2361661ee0f80698819245ea06ab0606ee41ab206ab9c80ee4d84cb4d36000da86706e1764ec11f936106099fa0ed47bae368ca81067f7b6be4ec1001b3206cc41b3323f6f5061ec7a43cc1a3d62d269063dc18ff39b9c4c9bac1b67141837231463184567863a91b041be206b995b14c6a42c1008ec1b3006cbc1b2e23c6f2061e0b6e412f6e806d9036ea1e01060cc8b50fdd2e18e811e40ee068e18a09917801aa26b0063e8da818a20ca86480470689defc1abb064e699764ec1060a01ae973c76864ba32a0419f307d00dcb670448c3bc1a78069d14065da8f93b04287b3f69a81573001b256a9063cc036e4cc16ba2240ba3218040294c9c100a832705ecdebc1abe523) (cond (Nat.blt j 21) 0x1069b019aa061e81b3b06af19320ca8123317622816a06ba41a6506ac49c3723e4ec100a98a901b2706cb4a9c1aef62d06a95bc41aeb0709c18e306ff01af763d57f0615ea2715ff185cdb8d7b42dd0c6012601361b6005431105ee4192f7f1067841a2d23d067ac2dcc420123b57a738521a04006c801b762a127f2a26ec06bc98e13e41c3506fd41aea62806a8018be1f317f065d01924060e80250c8c1137009f49fc1b7406c80a801c20062f07c41af063606fcc908426a0c1ae86265f8069f84d07cdaf08a90d419221397f2009fc192d062ec599cac1a7d062e4027b06dc89e89f81bfe062e87bc1aee63406bb01bf152d0644f50ba8718041875070c09bc3065bc18ff060d5fbc49c1a7b062dcfc95fcfc01b2cb8d952a041836001b6f101ae706ba41bf022516112f00ca867041a785c18ea3ef00d93240419bf37637553b37860027506db09e01ae862e06b881ae406b981bbb14ae021287a6063f818fa72422206179be96061c01a7a22f26a2b9064d018e27ae50dd4af51a8186e066f83f5ee002770688c18670eb742804cff6994c2415f5064c4027427027172a062c01ab86be08bc8490bcc186438197462a06b90027226f06d9c9c09cc1abb5f906cd85941a71069fdc94192106fe81bfc7a1063d47f486f5069d470f4141be806b8c1abf72f7a7629248944fc19fb0f5 0x100a8537042e418b70b80bb001b3e063b8b801c60063f06f50301c3306cb84066c81962009430305f062a4ac81c70061dc206af41baa063e50d018b70619d7850c81b6e061e50cc190ac402be06ec818fa22f1a5174001b3b06ec4ae8af4906cac1c3d063e48b8d6b33899c298706b841ab5b65c93b059d81afc1aa0d3c0ee41926064aae3b69a813f200ae81bad06eb8adc406ac99d01ab82802994cc126317f06aff29764ec11ab101b24070ac1c38063d01aa85fe17f6f41f81787b6001b3506eacadc726117d06af41ba4062bc280306c941c2c2019770649d0b1cb4e80ed0ecc18a74eb06da0183d0a10fd1a406be5becaa43b2e1e01075122061e90a49881d81a72077001bee06ccc1b352b5146070d4c0658419b5063dc7953a418a55fb069dc1b66081ab306e801975063bd89418ad060ed6f56b9795ee5f944069c41f9cac1fc3ec6882801af71a10b306bcc3902844842897d002b406cd01ba706ea019b4062901b65070d018f02252274690c69c8f96f05e99d01aba2380e964a832a0402b2066901934061b1ef81b61001ba506cbcac01b3106fd8ab4ac401d50c41070c018ec22106ffc1af86fa63606dcc1aae1a200dba6504932b064ec19af00a8546046f9388187e1e45f40074324041b3e009842505ba04e98907cc2065f8192e06191ef0588006f901b7f070ac02614dc1))) (cond (Nat.blt j 26) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x432d086012e443ba52a049b83b6d0e01b4da52a04009c5ae0181c1ba6071b4c90ca0c9c1af806bd818bc06eb00250c8815767bd067ac19e97bf250b5dbc1ae92775b606c941bf20679d9dc18ff6372f96383832e0ca0162606dd18e16bc18f400206fe4abc00cc9019a6002066a40481ba00719cbfc1bf43221fd5717b8341cea06bc81aee00c543505cc494270a94328041b7006db89d09c002610dc16b500db953041afc009832305cfc1be8066f51c97d818f5831a90b0432e0c6012edb8d953a04006ddc906fb01bed100254c841072c01bb1072f07cd59c1a2e061d0726c2681e026906bd98a5cc019b806be968558818e60c863280402f524364c860157a00d9634040258c8c1001ae2061b81b762627aa06bc18899880141b7300406de000c1ba4002071c8006dac1c322ea06f84bb41c6d1ea064a4193323e381b819ed062f41b7e33b009842704706ba81ae4b86c95b0447f97fb17b0b86418041b05f8a99924c86811732730628419bb001bbc2e80c1ae6241a4196e065a97c09c9aa05f03bc1a2e067a8494024c80c100b94b88b9870670679818b606ddc19a00086533041971064b41c65064841bb0063fd8d58859adacc18bd7715ed5f506cb42e94c6015737e87f42b64c2b428c3068a83ac2844ac4c4bc59e018be0fec748043c998406320668818265a4060916e8ef81b7f 0x46fc182d0608dfe48ac19b306de46f98c57847d8688037237306fd81d41cc1c81bf437537665bf81b6e7305ff064f8dc01c3926872c4d4ac1d2e0095327041c2e0709003654c0100c953004b8c03550d4106fb8187877406bb02e1cc6016b400b87320402e1cd010eb873804183c064d1ed1ed9bf0186687a942a0403aea1010b8310804ce01a2f065a5cc4196d063f418fb0eda83804cb43fadce0106fea0e98868183a921a05b9ee9b54ac106ab299364ac1637001c38363364067c97b47066e819b82b55fe1fc06cf9bb842262fb06d9819ae5ae6703fd06fcc1bf5063a01ae45ff071fca98b9dad87d03b5d0e0174da52a04033e360070d4d841bbf070d01c8dd819b52b21f906cec98046e9070901b396fb333563066dc19ef7a77a95b006bd42063941bf066d26306994ab418fd06fe0006fc418365a31f05b22e4643a52b04071733e581bbe06e00a865505facdc81b3b070a019fd066b4196132872b064d57999a55b57dc192506fb159018e15334b100cb87004cb81b3e5605a60cb8638043b218e013f362606fad6dd7d59bd6b0c0095325041ab9216b4e3c5cbeda8a046a19df69be56c1ecfda8a040335feda659049db2f69928128700b06233200a5325059a48accecba05e09cedf694a81001bad20cbc19ef062cc1bfa0649cbe9bf4193357e7e563ecbd954a05dd99981aae) (cond (Nat.blt j 25) 0x46a719364ac1184a08a9bf1aa5a9003fb29416f4ea6f95b041a6b0ea6438043b190e010751a6002c5ce819b2cbed86a043d56ddd32d8e8106999bb80073b01a3106cd41c64001ca7072a01c340b30ac3b03b432527c569062d818018bc4326e1a7d954a05c8c1bb132632326373a952a041b6225eb078400a90aa3ad3b1401cbf073901a2532537c075a418b3062e418b706ebc1c6a6be00a86340402a1cc813720a83218043ae9ce016fbc83d52b0403218c010709460eda738046e403b6a1417a3fed8659041b3800dc861041c3823732a062ac03a23a53a6069a01d65065b8cbc19300ba74080419e1060ecbe52ac19f9a7d964a04dc4db418a8070d41b34064d9df29f650a8100dfce84e89ce0273063c6e5067d8bd818a800df4df81f81bff071d0e80e841c7506472906de5cecb3018ff068f41c6427373733827561f9c85f038bc5fa502690699419f77a3072d01d6036e0629c196100a940404d8c19684114930087306043b61ce01069a0186437806591383a920a061f658a8187d942a051065f41a7d064ac192d4cab14070b1bec18655d9b4037937737a73606dd1f804068a1d722070f41b7273436c3af066e019b67e257e27906cb81c2b0cbf825ee6355ec001c6c0aa27b069f4b941935070c0006cb03cc8a018e8061a81ae200dd81c01d41ccddc1bda6ff06e8c1c3a6af 0x4e0086525041b7706eb53d01b2f0a4075072071234074cdeb41ce82f7206803add0e012b4067d9e9023be1a107b1003ff422402801c69d364ac12400730659dce98868106d9ae9b64ac16f40719c03fb073c81aac06ad066f206e36f3713bab7c854a04432ec85d92b0619724ac10708c0071e0fe84ad9a41afc366066d81cb1001ced3f93f50f207806906606522836a072a01b7f101bad06e941ba35aa1b4060c51dc0210c94163706fe8199da1fb32365528106e06fd4d88673e001cea071d84983cc3bcfc8fd81d419818c1ca55eb06cf81b7c3d0072bd106be01b760623670729ce073f9d99fa87f41cb906fd192a14a8172d324071c41b6f142e9d0e0173b0edb738048bdcea14a812a2066060b9aa899c826d0aa6a8776003b83a8494fc4fb41cf91f8729320071b5d841bf5b64c92b041bee3aab7c853a06df194e8100dc851049a036a3864c92b041a7c06fd0ea8ec9af899902253b3333001cbf3e773b06fa4cf01cf112106a3b436e2a7643c52b058d01bfc7382ef33132f001c690f93e90e60e2068656071e16f81b3106dbc0214c9410085425041ca00095203041ae806d98fe9bd9af836ea1a01070b4036a154123bda8f95b041b3f23e4640de8c7a8985bec1be9069ce99324ac16b400ef42e42e99dc1cef670073ac1bbf06f85ebc8fd8ee94a815ba0eca868043f6d8e01)) (cond (Nat.blt j 28) (cond (Nat.blt j 27) 0x106ee001440ba85380401c5a1e9c0291ac182400c1a10086532040285fc02194d0100817d0649401c1cb2006072cc0141cb4004072d400c1db7002076e0043e46213f13b1741750e1075c1bc587f6491074a41afe074bd3068e8036ea0c1060850ccaa01c3f23f0728cf1fe77906bdc9853a90b04776e141cef638521a059c99e08c819bf3fc0cb8538058ee0868123f004e44d50f04d02ed2301d2335ff01c3a23a39fc01d29068d0a8ca1f977406bb18f01aa6064c0b065901ab0060a81af806ef019e037e07db6da54a04fe0043643a1371331320b940c281d212dfb81d27068c8a8481f777206ba81ce406bc036a152017f9070dc8dc1d676e842b20196106ab41af506de41a2b06ddc1b73b8d954a0614aa42c10cb84380432d8c60172163b852a04012b43316416612c0b22436a18e01064e81aa60eda868041cf800dca8305fc01c2e7fe7e4073f41a28277069e836a1920100da864041b7406cc14ea48681065d4196f06843773b0da641805d9019fe6a0072d8012412742b13c13e0aa07b15d8c18e1062f418ad070b59d48d0206dc41b2d065ccde5ce4042a13a12312711d8926fe0085321042a01e41d81d48e14e08c1d32a0e817e67e81e5071c09d5bf41a227a6166004e8f6fb06cc42981abd081c257777376ff73406addbf41cb106db419f9065bdcd40426072b10950881ab4 0x1429079b9ac41c60251bc54271037b8072d90a88d419fe4f407082e1b24ac1001d16c82841a24341bfc2a9012d41b71068dc1c256a646d073e40076a0f4b4074c819c1cc1b0c06ca9c8c18fc7f76ad06ca01e32151ac206dc12986ed094306a981cb222f427012cc1b6f67306eec1cf746b001b41c12c989d3916b86e19c87318520a041bb32a4001da4074b81b018c1a12c01c386ff42100da86506a3654e812690ba831805f9033fc228831920b04ffc1bae072a9e852f806c19f9438521a041bf07a0012941d291a81a60749c1a044a81a271b0644a947b37b63e079844d41d62136138062ac36a21397ec13b13c063bc1837063c4a804f91d81b6d06a9c186f079a05807bd1b01a6f0668e0ea50a8113e068e01a3a161074e458dde5de800749c6999062066c44cd8f0fecfdc1c01ca50725fc0128d8061801c7e06bd97e8197a001d7717e17d0c1e3d63b952a041d331a7061c01bfe46f43f072a004a34a006bdc6081871075981c7b475060f40074892885fc1af6140255084106c84c1818ff063843ae9520100edba7051c4051917647e1af1b128da0694d078a41ba006f80fb2d8f486c17ab005e8e503b694e010eda5480402a54c01077a802a55001065b002a590010ff00c211d9116e1a70b700b8630041d3c06afffb694a41075841968069b018b446633eb8da53a06d8f64ac1066) (cond (Nat.blt j 29) 0x41da512706fb819b006fc019e0075ec1c6c43606d812f81bac060a01872062e99841a701b12370b706b9870b5063d212e94a811d0b41c7f4285be201d7cc8ed54a0723b592811a54ac643d52b05ee800a20624e64e707f0a17c1b3b4b9071bc8436141ce51ac06dfc186d062d58f01a23074bce232481ae1b8da54a042bd2d03fb21e010720ecc8eda6a05ee404e3076dc1d81ec44326c1b3743406ce42070a41a33064ad0d8182647d068a49800741d68076d41db607d07407a0750c1c6a5b1681e784b43e43f36b4066d8219a8dedc1ce81d0882fd1f0dc8186223f066d0e060953f800741f5071071a41d29064ac18244ab060e4f9c3d08f88fd3f5edcd478001d661f10724e0078073071a16bc842ef953109041be306f841dfa066cc5072f41cb7081d270748c19294774a9476060dcf9418fb063e48e9fd01bfd4237f6001db20763efa65c92b059f9ec81ce3ca5d92b04ff08dc2e41aae060f0a0174ba0761ec079592ed1e0342906ef5bd01cfd0718d306cbd2b41b7b0618418a963027f0748c2e9486015b622567a7af2ad3262819c7801a00501d3706c4b807407706b0780714b9441b2d06cbd2adca078019210a27fc078dc2429072dc1b79060fd8b81d215b51bf0a4423071859e4442838906eecab00076b12e13074d81ac1dc1c12dc1cd006cb9c9c19207fb078d92a81b2c0a1 0x10020c1deb0034ff06bdc0081de1002d41e07d82f02bc2e97467481cfb141cb1181c3d0769c01d0c4810084312046ac020c84016f33f6013e41ded0ac0b10b81f2381cf74c1c41b6d46a06dbc196146c060f12cdbc81860001d02dd3e02a82c42cc1cc7c4d073d920769c1c01db113306fe909c1d74071c81bfc067b01c78068b12d41da93a8290e01c7643943a1491ba1b4a64c52b052f4ad48f41cfd4ae62e1aadcaf95b061cea4ac14bc060f04e52cc0077a13d029c2cc2982c41da5241cf206c381dad12f06fd90f8182b06da119418ea064fa12994a81060d92f5ce108681008421205ba8186926e3ed1354af001b13c13b428c2882b42bca06890e805073b91d01a01da912b06fc92b41da1b64d92b050e4182606d8c1d3700ba64605f80fb5aa81ce800a84270418a9070e418303e96e6002ad3ac29c19c2993b01f81906)))))

theorem ok : empty (outer blk 30 700 31 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 30 700 31 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v2526 : CC8.value h 2526 = h 9 13 14 := CC8.value_turn h 9 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2475]
      cases h 9 10 11 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c9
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

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_case3Proof
