import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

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
  h 5 6 9 = true ∧ h 1 2 6 = true →
  h 5 7 8 = true ∧ h 3 4 5 = true →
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
  h 5 6 9 = true ∧ h 1 2 6 = true →
  ¬ (h 5 7 8 = true ∧ h 3 4 5 = true) →
  h 5 7 8 = true →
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
  h 5 6 9 = true ∧ h 1 2 6 = true →
  ¬ (h 5 7 8 = true ∧ h 3 4 5 = true) →
  ¬ (h 5 7 8 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 5 7 8 = true ∧ g 3 4 5 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 5 7 8 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1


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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,true)],[(837,true)]]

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
  (cond (Nat.blt j 23) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x40440365d94100f00c9765040340325d8410039c02e1d8410039402a1d9410038c02a1d8c10038402a1d841002fc2e80261d941002f42e00261d8c1004b4032e95410039002a61481002e803a1d501002e00321d481002d80321d401002d002e1d501002c802e1d481002c002e1d401002b802a1d501002b002a1d481002a802a1d401002a00261d401002a4036594810029c0325948100294032594010028c02e594810028402e59401001fc02a59481001f402a5940100900c86500401c02e1950100500b86500400c02a195010000000bc106f00876500400bc00cba430403802ea5141001840261d1c100190021d914100188021d90c10018c021d5181001900259518100000023c100ba93304006400a983204068021d4d81018008753404058021d4c8101700965360407403150d0101b00b54340406402950d010170085434040000001f040261c9c10040087627040000000f04021d88c10000002fc10087526040000009f04025949010070054322040000003f0402a6048100000033c10054312040600258848101600862120405001d8850101200762120404001d8840100e0065213040300194844100a006421604020019084c1006006421104010018c84c10000002bc10063211040200108414100600421030401000c840c10000001fc10032101040000005f04000013c1 0x49e83b724e01008a03a1d4e0100898321d4e01008902e1d4e01008882a1d4e010088c2a594e01009b83b710e01008902a610e01008943ad50e010088c32d50e01008842e950e01007fc2a550e01007f42e150e01007ec7c021d50e01007e46801d950e01008f03b724a01007b42a594a01008e03b710a010079821d4ca01007bc3150ca01007b42d50ca01007ac2150ca01006f8321d4601006f02e1d4601006e82a1d4601006ec32594601006e42a594601008903b710601006c821d4c601006ec3150c601006e42d50c601006dc2950c601006d42150c601007b02e988601007a832588601007a02e588601007982a5886010079036188601007882e188601007802a188601006f82dd88601006f029d88601005d821d48601005fc150c8601005f42d50c201005ec150c8201005b821d44201005dc150c4201006e803fb7101006e003fb7081006d803b72d01006d003b72c81006c403b2e8c1006bc03b2e841006b40372e941006ac0372e8c1006a40372e841006a003b7250100f00dcb95040340372e44100d00eca950402c0372a54100900dca910400ef00eba950400ed00dba910400eb17700cba950400e917500cba9304017400edc8404017100cba8704016f00cba8504016d00cba770400f400d98750400f200d98730400bb00ba9650405403e6194101300d98650404403261841) (cond (Nat.blt j 3) 0x403af325ba921090403adfc821090403abdc721090403a9c9721090403a733298721090403a5fe421090403a3fd421090403a1ed4210904037ffc4210904037dec4210904037bdc42109040379f942109040377e942109040375d942109040373c942109040371984210904036ffe3210904036dfd3210904036bdc32109040369f932109040367e932109040365d932109040363c932109040361983210904033f973210904033df43210904033be432109040339d432109040337943210904033564321090403360fedcb80403340fedca80403320fedc980403300fedc8804032e0edcb8804032c0edca8804032a0edc9880403280fedc780403260edcb780403240edca780403220edc9780403200fedc580402fe0edcb580402fc0edca580402fa0edc9580402f80edc8580402f60edc7580402a40fe87580402a20ed87580402a00fc875804027e0ec875804027c0dc875804027a0fb87580402780eb87580402760db87580402740cb87580402720ea87580402700da875804026e0ca875804026c0ba87580402ba0edc65804026b0fd96580402690ed96580402670ec96580402650dc96580402630eb96580402610db965804023f0ea965804023d0da96580401e90ed86580401e70ec86580401e50eb86580401e30ba86580401e20ec76580401e00ba765804027c0edc948040 (cond (Nat.blt j 4) 0x1010d53872ea58e41011b7721d8e41011af2e1d8e41011a76a1d8e41010b52e72ea50e41012df2e990e4100cff2e590e4100e8fe6190e4100e8766190e41010f50e261d90e4101087faea4a4100ffd2af72ea4a41010cb7261ca410129f72e98a4100cbf72e58a4100fdd28f2ea58a41012872ea18a4100dc7725d8a41010af721d8a41010a72e1d8a410109f6a1d8a4101095083e61d8a410108cffb661d8a4101084ff3261d8a41011c772e94a41011bf72e90a4100bdf72e50a4100efd1af2ea50a41011a72e9d0a4100bc72e5d0a4100fbbe61d0a4100fb3661d0a4100fab261d0a41010ff2e990a4100b9f2e590a4100cafe6190a4100ca766190a4100c9f26190a4100f8cefa61d90a41007d771d50a41007cf25d50a4100e8d0bf2ea4ca41010b72ea0ca4100ad72e5cca4100ecb661cca4100ec3261cca4100ecceba61d8ca4100eb261d0ca4100bc66190ca4100dccfff72ea464100eaf2e1d864100ea4e9261d8c64100ba66190c64100daffaea424100da4fd772ea424100d9cfcf2ea5824100fc772e9024100d8cfbf2ea5024100d84fb72ea4c24100cfcfaf2ea48241009cf2e58824100adf6618824100dccdba61d8824100f8f2e90824100daa61d0824100abe6190824100eeffb48424100ee7f708424100edffa48424100ed7f648424100ecfb648424100ec772484241 0x61658868101791d65886810178a0e58868101781ce588681016f94e588681016f10e588681016ea0a588681016e14e188681016d90e188681016d0e8551d88681016c94dd88681016c10dd88681016b8c9d88681016d5c86a42c1016cd086a42c1016c4c86a42c1014ea1d2582c100dc5d52582c1011f618a502c1016a4c86502c10169d0864c2c1011de192482c1011d6186482c101684c85d82c101390c5d94281015f485d08281015ed485882c1015e4c85502c1014d55dc8550c281015d4854c4281013a7fb6ea6410139ffaea5a41013955c7b2ea5a410138d5bf72ea5a41015b772ea1a41015af72e9da41010ed2f55a72ea5da41013d7fb61da41013cffae1da41013c7b6e1da41013bf72e1da41013b7b6a1da41013af72a1da41013a54ef2ea1da410139d38bf661da4101395383b661da410138d2fb7261da41013852f0ef72e61da41012954c772ea56410128ffaea5241012854b772ea5241014af72e99241011f54a72ea592410149f2ea19241014972e9d924100fd7725d9241012bf2e1d9241012b76a1d9241012af2a1d9241012a5293e61d92410129d28b661d924101295283261d924100dff72e552410119d3cf2ea5524100acf729d524100ac53bf2e9d524100abf725d524100ab4dd72e5d524100ab7fb59524100aaff7195241010e539772ea4e410138f72e98e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x404e775a964a0406b16ac876984b0406af6aa876954b0406a8987f43b0405ed986f43b04066fba9ed3b0406faa9edc3a0406f7cbad93b040669ba9d63b040667ba9d43b04067a987d43b04067d876c93b040676987c63b04063f6ebba9c43b040672987c43b0406e7ba6c43b0406e5ba5c43b0406e3bac643a04066f876a93b04066d668876943b040666879643a04062fba9ed2b040667876d92b04062bba9d42b04063e987d42b04063c987d32b0406b1ba8c92b0406afba7c92b0406adba6c92b040639876c92b0406a9ba7c82b040630987c62b0405f96a5ba9c42b0406a3ba7c42b04052bb97c42b040628987c42b04067dba6c42b040525b96c42b0405ed679ba9c32b040521b97c32b0405fe987c32b0404fdb96c32b0405ff876a92b040431754a92b0405f6874962b04042d754962b0405f2873962b0405f55f0876942b0405ee873942b040533863942b0405ef5ea876932b04052f864932b0405e6879642a0405e4879632a0405e2879432a040527869432a04062acbd621a040628b8c621a040626a8c621a04062493c621a04062275b621a04062073b621a0405b7876a91b0405fc85a621a0405fa75a621a0405f883a621a0405f673a621a0405f453a621a0404ed863941b0405a95a4876921b0405a2874921b0404e7864921b04057e873921b0404e3863921b0405e6 (cond (Nat.blt j 7) 0x40060e9eb6ebb72681001838baedc8a040060d72eb662c1001834baedc7a040060c72eb65ec101c8725ff5ac101e86ea7b5ac101bf6e5fb5ac101edee1fb5ac101ed5ec261fb5ac101ecf61fa5ac101ec6e1fa5ac1001822a9edc6a04006082e3b71a8101ffaa3b71a8101ff2dfb71a8101fea9fb71a8101fe1e961fb71a8101da6ea771ac101e86e1f71ac101dfddea61f71ac101fbf2eb65ac101def21f65ac101de6e1f65ac101ddea1f65ac101f9eea325ac101f96e9f25ac101dc6e1f25ac101dbea1f25ac101dcf6fa5968101cc6ea7596c101dbf2f65968101db72b65968101daf2365968101da6df65968101d9e9f65968101ec6eb26168101ebeeb25d68101cf9eb6eb21d68101cfdeaeeb25968101cf6e325968101ceedf25968101ce69f25968101bdeea7f52c101bd6ea7b52c101e82e7b7128101dfaa7b7128101c9261f712c101de72eb652c101c961db652c1014dedd7652c101b9eea7592c101bea61f592c1014c71d7592c1014be9d7592c1014b65d7592c101da6ea3252c101d9ee9f252c101d96e9b252c101bc61db252c101d86e9b212c101acdcfeea7192c101cf6ea3192c101ceee9f192c10178ee5f192c101b8261f192c101cd6e97192c1013d6dd7192c1013ce5d7192c1016eea7259281013bdd7259281013b5d6e99281013add6e5928101ad61daa52c1 0x137f6fd081a44e5c6c05b837e6e8062d9ca13b81882c0ed82e18c8b9018b266c7ba3a20ba721804029d484147a3be1e45cea84803f2e160100ba85005006ded9643904036591410764208041d90ca01ed9432907b650824185a943a05d6a50a81294dd90a81085320804214c86010063201056802a58c201d96e43b0405a53c1f4e8c2958e5e9cdbd0bd7fc9a4dadf1b585a964a042e9d4e01060f5afcbec214c4201431620b0405a042a281e0df82817e8991bb12d8ab0187a3a81ae3f01f43666e47b44c3f2dd6014d4cb7d96b04036589414fd4d4541d8c860157b658ca415a1ea58e815c2e1cc6012f3317620a05bc8077d57733d6bb009762704df8f99081bc83fb2c6010fecb58043fb2e2012730ed36700d9627052068370ed962090403b659414f00700097213057a42e1c860123217c87a942a061ea4ca81009421304024c84c1076421805aefb6590a410a96438061ea59281ed64329042e1d0e01cb5d64b050dd882816b6016b59acd95eb43ee9960100fba8404fb4c9df26f6a93ff192b45329014f9581ae83fb29e010feca8804e80cd16d8c91c6a63fc33a4aa0a762080513250fba758040061b72ffb6a8101effaebfa6c101ef76ebfa6c101eec1867cbafe9b0406f1ecafd9b0407b7ebafd9b0407b5061872ebf66c101eceebfb668101ec4183dcbaed9b040060f36bb72681)) (cond (Nat.blt j 9) 0x126b0f62670b7064fc2e9d46010b8543fadd6017c036a14810673b000eb871041a01c03fb6160100ed87704ceda742905d2a4868174a932a06d769ce81b5d741a0439dcea486817a147b5d0ca41db873290421d0c6010873108042ac062a34ff82d0488fc1db970ae5aa4b406542812a6a40700f242007106d0a641be115032e106010fda858042a590601064ac38821d08601d96e32b05ae418273ef2e90ba743806e369d28137d77d0ac0ba731807b69cca41da7fe3b0401d0c8415e3771002a03d97f8f91d88b0a257e0650613fc0fe6780640e63f4654d0ca818f842622c4a82e2060c1ca02c4d0b20b85108042ce16a486810b4cbda85a042d1ba42dad76a128100b8744042e1d060184a921a0505d882810b841080406d768389c3d7d11f81f83b0fc83d19b8ae1d81aa11905d05b84f81dc32dd46016e1665517620a06d76592812d60cb510805ce08fe9643906192a4ec10feb5d864a06d761c681d86e92b061ea48681566017a458d1cc1cc384f9c3a598cab501336ab3610cb531804fc13f8bd018e207b07c63a34ecbfed8a042d43fb6d6011f443623a67a5c2e190e01864a92b0545ffa508241b5d943a0761ba52c15bdb5d863a0419618ea4ac1016f81a02d8ef02f99c8e91c893fa18aa42c106d725127cb8d96b058b800fedb88043fb6de015b94630630b13b70b963327d725 (cond (Nat.blt j 10) 0x17e307b12f6a1060ac400fdba5045841824591f05f9cc818a04685286f83626b407bc5da74a04fddfdc4981f01f41f81fd985fbc067c12617447a17c6f613f0608944724627ac065e9fb16c8ea01976730061f919839839d581498d80fc9f814b1ac890761372a8066801ddaedb74290450ff12b5fb0f70e80fdb858051b028c288294315042010a5c5da84a04288067752112116f4751776f133b7e36ad0fac5d964a0432dd0e017ab3ef019d11e1d992d018bc0fdb658050e5e8c19717e35a90fd16b4711736ed37f065b5c9c187543d0bd0be5374fd3377bf47b2a1679284ac4b03d87c46eddedae47062a402e9d40137a00cb85305d6a48681db6e92b0403f2e1015ea13c003bcb13bdb7e96b07fa590a41004b5fc003b6e9c16694f30f31614671696e332d7b557f3750658d0bdde419677b94715a966f007421104fa070eb1b00cb741804321c86010fa624622222db7e94b05d6e90a810fdb758040065919883b04e9180589af10e1bd8186442c46a2704ec32642877206581ec9e99999fe83c860b00b15f00b30b46201c2dc03f6a5410bf0fda7580593b80b60b40bf0b80e96387f69f90ec1018f91983a04d90f04f9ae09b1091e882904c81af65b90ac10c3db65bf92c10f45ea01e0e513363b42177f0680bf5bb0a207e43913b6b50a11234310766ef060f5095394bfd3ad2ad50f5 0x45ebfa58824113322276001bbc8d419e590c42410ba643804010c414162c445d87913a87b1e815d94f1d98d81bc88d0f17112e26a3b07ac4640c8531804183716e6ed061dc2b81c06dc18695bb650c241fe9430907e50c42412a4a87e94b05d6e90e8185ba43a042b4186e1fa52c1736734129cbfea8a044999ea6f94b045ad8c6a42c10cb731806dfa98e8101af97d05a06d92f06f9ce0fa819b80794e65fe067b401cc8441431a90b04321cc60187a432a061ea50e816b501eb9ae05886c12d86e1cc93817b8f9019b207316c5f8872a90b05584dedddd0bcf060d41e9c00fdcb6051f1f9819b406099da818b84a012012157a7a62e4065a8031d504100ca54105fa9ed94064b50c5c82c10c87438061d2a4ac10c742180419b243066a12687ba42a0403e591410c5321805bff2e3e5ac1066d1aa02e18c60186a943a0406a95331331a14a71a972336d3ff46f7ed5396af6bf1642b5071107c544c321d060143add0424101a991b028019aa13017e4a41a67201610a1069169060b1e7b606691fd96f0ec819a073a062a11c03c03c55a94c0da9fa84a84d98984883cc3fae16010828873ff7bb01a914b84b85f1288691bf8da1ce018a646e46a2b41223fc07e066a04fc1fc4f93d1ae81c81cc1c42b44edfd8299d0ea4ac1eb87329041dc488314c4201077c5da73a041c8012917767f465)))) (cond (Nat.blt j 17) (cond (Nat.blt j 14) (cond (Nat.blt j 12) 0x59c11981a345aa67a7607702a20f51ef0a30e320021d09010a800c87440401d908014b10c84318043b0f0eb062b018a8c5db74a0494b737374ba32a0407697331bd22b5312337ad0f61f6062e43ad4a5ce49ec1f02f168d9a50fc1a2d0ee1e82790ab735062fc2e07fd6f4fdc187f53b3617e7673761874a93b04c07643180431d0c601163162c7d864a0439055590ea4ac10629018a0ed93209052bcdae1ee8ca81016d4777d76f170061cc02e191011600b8431805a9610ea4ac11bf061e807275b11b11ff5252277a13eb72d26f7e747f07f729062cc3a82b07cc187357737b7bb73d06a061e46b05a560a71b17618e81182ec74c810036e1c0177776916a165061b45844ed90e486c16a001c8c6b47edca49ac1981875725062bc3982a07bd5cd48488ddf4ddc6a1ce56b4f9df8d1ed20a3c5d963a07fa58ca41061b42db176dce81345c8af3fa50ca410763108058d10a819f80b92645227f053e065983fad960100edb67046fc18a20b452432a63c87ba64a041b590ea46c1da6e94b051e717590e81c5da63a046bf593a4ac163a921a059c406f417e1ec4f21f476e4fc62a420067b9be88f02bc6a16f09c95f8ee1ed11b0a70400b8732041bc89406f217c1ea4f01f276c4fa6283fe067b1be08e82b46996e89c15f0ed9ec91a886f4061f82d41dc6f92e0183611a85b943a05706d (cond (Nat.blt j 13) 0x5bef69ba4ac1100190c5410a406a871f6992810ed01dec8949cd5e49edfd568dac529c1a757a150b8c4d88bc1848f8192126d29be403650941336758910f818e61fd0cb72180498dbd76dfa4ac1060b17a0fb02ec7f46e819b80fed65804af4e95addeb42ac20720a00a222f4f70e90737e97bb1bc1ad062fc077622026e5742767f062077c3caf90e93c03943982e418364ee57e3a46b600c7531043d43a431cc86011ea873a92b0450b92807721fc26a5702727ec5fc7782cae90d93b03843894e08b4bc018324ea0a857a6a847e069b04b4898ae18548d418f823c3a006099ac9ea08a10ea4868106e2290a51ae12700a64230590aa42c164a921a042e1906012e36331b20a97bf00db850061ee90e811360b127b317420a071761ce810e900e22b063b8d2327681f22605662687fc065a94c97c9f890b14b818ac77e1ec00ed963047ddb9c03fa594128880dd88847912f854e01e6fe6431904588021d0d010e4da7e64b044e43904d407621ec23a5602627bc528187f418a61f20a96408040190804108742080478dafc500fedb4056b97a018741330e012d0bc1f5062c000c88018e3ebfedaa05cf15907988d14e88f1ed8da87d43ec7d0073b5631e523353923b7b53691fe063843f83cc2cc21f40fa1f3002c9cf018e60fd0bf22673a1e423253823a7b41fd063803c94c1790ff818a6 0x14ec00a975005d8588ffb6a52413ae060891fed4209058b6e325d681fda764904037108c147427e0b853180694f10ac127d853942b0614ea4ac1060b15e83b6616011ea064effb65924133cdca8649041867001ad8a18a9ae0ff01a28061a01864bafd98a07b6be62c1fd94209043b69d601a76d94b040067b81af00b5321805b6e775895fcc025d90c1069957d819344b4dc9420904032591413b236e1c0060314e9c86817a477c0eda53807b63e52c1a5d842a0400ba531805153a742a052730018272271064b4299086010c64218054d9086810a74218042a1086016e8ba6d94b0403719141728fed84290429d0c60100dc8410610e486c1b5c843a069b610e810b53108042e98c601316420a040c96d42b050a4be6ebb6628100eba740400096433058ad8848f48e5d8c07ba7aa7a46e46ba62e5f45ac267064a88b89f1688a9018387fe4b04683b2069f818f006a26e06906757a74bb04fc8e46062e81d04bc4b46dc6d8313907a081dc18fa063d81e1498f881e407a3069266064a49b5c22d27b5a12a37fd5f36b94af069f5ea4bac4f88e1ee41a15e45062e44b018375ab3b10731b6c5d864a041958b119818ee12d1b41370780669369fa5ac11252e7062fc29f176992810f90c5b9bf0077f60b9418bd7a52e7065262064941909a58a48a49dd5f49fdfe518dad5eb53e43b83bce)) (cond (Nat.blt j 15) 0x1067a15b95a1137a062c81ae465d00edba006e9f652c1ba8d94b050d418bb0bd7f3379c76d94b04192c065c829d8c6017a50065321056009863704299082010a74208042f71d3a4ac1066b8406188183aa6d832a07b63e4ec10019bf0a777fb5c743a0400e829a9c19230dcd51e41aa50639580a20e40a3fed9429040069bc80a4675066b4bd1a9c187567b065e51f5aadda4025d0841536217f81b730a9420805459082812b066e066f92061b9d650868167b06e249a402a61401859421a040069a02fc1f59b818ee67c069077470062e000699c2f81b370076310041b382aa07b66c0a96318041aa90eda65804a63846c67467606ae5e91ae99983b6a16010619debd2cc1865067a59c41a6f0659c18ab2f02e500eba84054e21ce90ac13effed4329041891f0bbd790afd8ca502c1a63d42b0545cc828185a631a048e800b2063b59c41ab6069bc18af0eba758041ad9882b41b0197e0a8631807fb650241fed94390548d4bd29cad96ec1827a7d932a07b67d0ec1001a340ab0658802dd4cc10fb53180403edd5010eb53180403add5010db531804036dd50100b7531041e90e99a02a54c601663060c58dc1818c418b16616ab72506a981b2d07b7c2dcc8601dc95329041a67061ff718c424100c64300418e96818b900fba740402e9d58100dba74041e018914ec753942b054ea50a81 (cond (Nat.blt j 16) 0x5bf01afa066a99802ec3d114c187a0b1ca6d42b06d7298e81001aeb162741bed1125b75b3723063c5c844801b666bf3e56f313e3e3066a418fd068bc3d803b6514163c282dcb20f241876001ae91606c1beb006321405c8018ee6fe0fd06d8dbb12c818fa063a8037250c100dc94505bd01af206688eba6ed4b0403fb50c12d6b16c18d82c6d7218e811419376eb1363bb0689c3bb21b50ac100dc96304186bb5c963a045001abf0e5441e03d1b9539dbbdffc1f616a58e81631940b058e508681005310204186d2b956d5e3004c5bc1df81ad3884b4192e001ab906484b7ed0ee6bf065e5bc418bf7b30786ad06bb4281b8c1a2100a763405683f7250a410ed061c4032509411260f9060c8490294c42010a73108057ba96e1ce81b5c873a043fae9601763ebfdc8a04006abc391ad41af36e7062d5cbdf6b955ee53fc7144067ecedc943290402990d01477001aac0e16b206bc040eba65805b6b5453ec19f35796e3062c5cac18a1061cc9c94d93b051d0006aa448196b33d3e5ecc19f15715777f306a9419370be6af06bb41881992d5afdca41b222c3f0e85afed932905180b0639887f60ec06190183c0e300dc843069b610a810ba6208051cee9b64ec10a6432804298c8601061e00069fc1aa10f86b745aac1a7d064bc3d003fb654106be5de92b02d5a9819600ab3783f806ba018f6 0x106c8dad5adc6c42bc2a1d0e01281f021c182834c0b10af67c0018eb063cc03f651415f4b87c42b0696e58e81066982bbaff6628101f3ee1a0dc96429054bcfbf7190c641014865b250a8100a743404f9c2905ed9c7721d0a410a50181ac06f941c3706a85207547d0764d1fc1a79069f429d90e0106188700dc86104efed8629041976065c16d96a018ae4c8a5406a9801a806f841c33069f5c941b650edba78043dc68d0a0dba8d96b041a7316d721928106c060f19aad7190e810629f19364ac10372190a41140671843962b042a10c601005f41bb6009862105ecffb658a41064065b5c964a0721b64ac10a8643804187bfed9209047dd8c6482c1069cc006bf81b791337f873673452a724064901a28066f81bf60b7070060c8700a8643040299090100a7643042904f01a3f066a4029d8981069881bb33f45e206280192c130062c84c53992c91f81b22064e02e948601064cc4c41f8398b001af806a060b04b5bf81b3c0b10b5066e1cc018fe52452672e7f200da64504036990c1381a2e00a652604800da94104ea6d942a07257652c14aa4fa4be06cc01930a6d872a041b25065941af90659c18771223eb064ac037191c1122064881d419a2b5c763a042f04c849c18a157b001aee1236f406cc81901a2606006fc070a70ab556d84065893d9bf9c81bc11f02b018f20648018f0))) (cond (Nat.blt j 20) (cond (Nat.blt j 18) 0x115188006bb87c32b06e1f18ec1066886e50fc5f37258ca4100b290e00061a41c2113328b17c30e06ecc243447106bcd0dc9002fc1e8193822e0fc061a07cc288036590c1dc964390725b712c146b60a8d0901963065ad0a77250c64166c662068e0eddb0eb851804b850a41cb9066ac5cf25b50ec1008b1dec186106fe44ac3d42c929f72588241071d41caa06bf990697002ea19811720feba88043aea12010eba858041ba600ecb86041ae12a58e810f1067c03b210e01fec962905094183e00dc87504037211416fc0a9753807725d4a4100ec974043b1d4e010628959850a9642804ff0019080c108542080400a51f40718c1c7806bb06e41a0fb10d06e0192c064d003f59141635eb7fd6b041a200eb753807ae7f52c175b942a04007f0064313049e001d90d01007c01b7976d06eb4580ff97063d50951068dc1b390b90761eb00dc965041824772348060c9ba9bb0391752c06191d071d81922064a8db18b1ac96fd4b05a066ffaff262810e6001e13e53852fc39403ae9501066f029d906015c1a39fd96419041c0000ed9840419ae00dc877047883b661201067a0037259c143f76106d841b3bdc9631904032588c124031d89c10639818ec1b50a87218043b610e0100dc84704407089fe419a94e9fec8629042d803fb2d010003258941062fc6d5fbdcdc1b7712a43d065d41a21 (cond (Nat.blt j 19) 0x418b807e06ae01a6e0708818be06dd060e86828403aea141feba76907aff72a8106edc1a7d7fb0eca858041b58c92f11fd2801cbc06cf9de9289284027e1671244f9079069a418b906dbc1d018b337d0c1be7068a4b060a5fac26314bb47e47f072ec1b3d7794a14a0004a41ce7073f01b70062c88f43b01b51c0bc11c48f01bd1d51d11f91d91e01d28067e87881c4027c12837b0feb848043fae0e010701631204f50750699418b50076202041b6a078069a89d01ce3073e01b6c062b8032e0cc100cb8430403720d41076202a1c82017f206d00ba8520442340e30630644672e74681ff23306600ed645056a91aae9fb5ac146a47346b46d073f419ef1b7066001d92b91c41cf6072b81b300854218051cc18f547219dac00fb0a1072d82e98066a819ba4aa06d902f92b37190ca41b85c64b041caa06cb00215090146f063c51bae31d4e81766001bf30f64780b1065bd1fd77e70ab06ecc995fb420b96d294197d066941f42d41f81a3b001bf22697ee7ec1320ef4e40ae06700ec984041a330628c186155f941c251b84760af065b51f42a41af706ec5ec96d32b04187c06c4a406d4c1b644730a8731807721cca41c87d63b0721f70ec12c1a3400eb984041dbfae58a41a7b964a045cc53e54e906cd43b25d601073a819a8759631a0725bf4ec103f58c424100fd635045fc19a3 0x41b360f0061b03c41f03c82f43cc3d1a894b13bc0329d481075cc4f81fc1c39673065cc3e7aff71e81001c75061bc1a8a07284183f06900fdc820403f2600100dc987041be60f71274f7130067b93f8b903ec18fe181c320619baebe62c100ba87704192412812f7e2b87c94b072e1d0a411ba1a81a913312e002071e41837072dc1c6306f841c510b200b8c183206f803c44846b05a54f84a03841bfa061063e018660818fc062b9f8039077be1bd4e50b81af141901941ae0060f802e206efc6ac5a14f449c3801bf91290679c18018650ec974805d0e486c1106e818330b506c941869baec98a04182ebb25e8106aecb060e4188180007198af41bf21a616300edb95043b6e1601536301bb80e90f94e9122067813c190ed063c01aac603ae14e01069ec1ced1a600ca85205d6a58e8100dca850582270b1060d03e03fc48ae1f712c1db874290419f012300ad0182306fbc5f44e803b6a541063a10c00190c4410f00a84ef4b5305f87e42dc1d3752dc96d62b04f06ab82ade4ef4bb063c03b2e160142e4297ad7ab0a97438053bca9b725d0a41060941a69b5c973a04328eb00372a1c13402abb8ed97a054e65cf486c100ed6250419a300a9c5c04b54883b819ac062f12a5e89d4e486c1063a418bf0685af0a40eb4b717f2322a206bf42ea14e014a500a905b44a93fc1ebf7258a41)) (cond (Nat.blt j 21) 0x45901967062d44c08562068b4035084c1215b01c261a04ae56ec64d21b054cdaac1bed06fac6cdaced7261281d9843290489cca80072d86e4cb4187c065881b76123531620b041be3594e85cc1a315611f51b25a70719c1e83981b29201beb06f9cdfcc0fc12ac96ed2b055a54ad4ec1a264a32720b800d321304196942906ffd4d8f2f6a1cca41dc97329054ced725d28107ed9743290401b132506cf01caa3c3f41b220fb3201ee0722e51740f40f74f850ac0b902b42cd8f02d1d6a50e8153b00ba7540429c2e1c82014f25b1421006b41870070e01afe06f80dd03c54fd4851e49a028c2b818fe065810814b42a5cc601194d94aea1f0cac1ca8732906a1f70ec10074323041a6706fc402fbb8ec97a056a725f58ec100fed63042f402f71e017d5720ed075064b04f03d41c2e2040e74fa06ed93dc1e4206bd03c41872078001c7f2f61bf17c57113b0f4070b430e6064ac3b074f906ed53d81e01c3d52413d067ed4ac1d04a01879061cd81370ad1f006b9c18f1064cd4882c43802f803718d41006803a8bbc6f41929061dd4c42dd90e012b34e51620e44e652e007642404ac41a25068b41e84f0495cbd59c4981afb06b8c3803f83b21ee50a81061b81f4006fb4e072942345070e5fb4192d00bbc183e341ca4061881ce2071b81bec1b817556a1340ed06d121074e41d6e06f881924 (cond (Nat.blt j 22) 0x43b2dd601b7da32a07b6be4ec12e1cbeda8a0699364ec106dba16e992816650be007964d93b041c6b06b9c039a881dbf077d01c68066a81d622740eba53804506eacaf01cf906d9599d9a4b901aff72763d0648419a5065a4182d75a632a041c2a077f1d6990e810719f6590ca41001cf71fc370259f46981bbf071dc9a46d41d3506dbc1b750098627041cb8063b01d2c2bf6620718079419b27e65f2fec9329041b291a3b5c764a047d01b7026f0c1dbf2e71e227cc76d93b05cd41b2f073f403eb068abe590c641069bc79bb23e5ac177606cd00065f418eb17a1af069b41c8e0719485a51b80c9845819bdbac18e50768c1baf23d0e2853921b040366065ec65a3301c6322f1ec063a430638c2a0d89c066a41a610618d90f486c11ad6ac0018b3364065e443a76f7281c6122d1ea06dec1801ce91655650f3baed97a07fb5902416af0018e61ed3611c1c3e16f17f06b0feb98804cec8a41daa076fc1c330638cc806bc4bd4cc1bc29d90a012ea2fe0edc96ed4b06e5bb52c1081fd9d03b1953553e008d44d06a018b923106e8c18370079c1944c4197006e9018be401bf23ca07d2341d4f95e14bc6a84b14d3710c424172d0a5320804294c86010063203041ab40096324044a801e116706fc8ea1ae04943a319370ec1a5b964a041c28778069f803321be19c1fb1b85ad12832d0ec 0x106394eb69db64ac153a821a04ea82e9d920106bc1fd803e6072cc1ce30728498b7218ca4126d33626f27000f901be7073d46d1b06dbdae41c716f306dfd90e4cac12e5065c81bf20096435041d656b96b106dbdb8729f65ac100ca750043b29d6011c1ae606ab3fb6a4a4143e643920b04ddcc901cba071e09a112329b64ec1da7432904ca545d0c28156100ee41b7c073a86a5ac01b6606ff81c66964320907e590ca41075f01bb67fe062c8a071c8bb5ca74a0403729841ecaf96b052d490fec7580401d0c4814262f9c7eda4a056f0f88bf94e14e61690c68106ace90f64ac100eb90b919018ab06ac49f4e94b994d41de73b6b5ca64a07b6be5ac1ca6d92b04bc8183c00ea81bad072ec5e9add2f01cff0748c1cb7066dd8c59cd8b418ed4205ab06e9cd7f1071e418a55b038206dfd9dc3c130779c1c695ac46000ea419b6073f98b01ba67f0071e16bd9e01be0672071a81a6c67e571401c74215c070cb7428052dd4b418a53b9072956cd6d0007080e9c19b47ee071d81a60060d81e24072d018ea065e8e981c38078a01c7a00a754505d6a4ca81753a92b04e66d5aa67307194ebc4071e55fd294fe81de14b3731347203aadf699281670feda629041b7724007390e841ba42a376266a072b818e4069901c32078881c7400ca963041d6d06bfc18a506bb41c2975ba32a043b6dd601))))) (cond (Nat.blt j 35) (cond (Nat.blt j 29) (cond (Nat.blt j 26) (cond (Nat.blt j 24) 0x41cf663d664074a01a32070e01c3a070f01c3e078e4036a4cc106be41a21feda93905fb3fb6e4e4106f9c1bb73e606ddca2b22419a90edba88046071a1aa80325904122237aebfdc9a06e9f71ac1fdc6439040426066d41ced3c1cff073ec1c337e506dc4ab035f8067e41bb11f60b26fb7e363c190925934cac1010901c212650619c1bb30b04207e1060a44001dac4232af301cf863d061e81cf4066c81cea631638070c0a072a81cfc422070981d3437600ed935047c82bbfb4c82417306f66f4072b97ba9f650a8163963b061e590a4c2c127b0c1bfc6a06f0c86d32b041ceb01bd1bb01baa364756941a16929d34cac1517420a04006c84183963406d9402a4c9017b800fe019a70709c1de50a82c3551bb6990ca4168cf403f618406e85bac1ca306ec45476072c41cf30a625bb41ba306fe542f82c19a5070941de3554a81ae364a84cf1d698c68107ddca6329041a00091cc1e65072a828c60c1a81b40c9643290428446e806df85079d81bf406be01af4467060e0e07380183a1c306eb1ae81ad7dddf832dd4e0101bb018c1b7a0656e4062881c7c00fb89e80190c941079c97075801aa40064323041bef073f46f1be41c3f065ec1cb30782c1da9070cc1be906f9418d9b5af4e901ba76b7072e4e981bb5078b81afb1d1b12881af106bbdfcc9d09a01e250b5421804f8a95364ac1 (cond (Nat.blt j 25) 0x41c7c069b1d899fdac5291abc6b7d932a05d97fb64c2411bd06698481ac83001dff47632207f073fc1d6b068941d3d6a44756ab6b0063b41d67075941a0b071e41da73e92667a37695a81419b90f911ab9ab1d8ddac6f01c2173f67c0ff4a164a932a06df650a816af6ad001dfa473077f01a22074e9a85aa01f01d686ad063a81d64201c760769098dd9998036e9d6014713e53350fe071cc1de7075ac1f26528073e4026191c1071b81c6a2ec6f46f27e0074f81c2c2f40c1bba07408bb402fc470063a41a756ab4286a942a071011bc03f64d41984fd3b04f8509509c0077d51b01d41d616a60638c1d3d067ec1d3367a6a10ab0097637041be207bd81cf22f123a964dc3b0659360ec16e4fed6439041bb36f94c1c650718c2a1cca012a8062a81bf62370f3078b01c6c73a7384636b1634074d0ee0186c069baebfa628106ebc03f60d411c1c2ae86fd3b0440fec658059cc03b218412be03b2bf62c140288f001ce6074d21fa4ca81e87fd3b0403fa4d4106e8c400fec8504b071ba1b24ca81019a6ebfb22812b4c86e32b040076fd0d819e5073f4af1ac7f6590e411de074a99bc18ac0749998d9a819b266d66b0e8721805bd45224070e5ca5c9dcad9958841be16a7076ca7d32b069f24ca8106defb27f4ec1001a33070e41c6d6af1c8a0a200076e10bd8074919a418a60748019be 0x41cbb160735072b5f0bd074ed2cc1e29072ddcdd09c1bb7071bccf0cc0192d06ae5bbd1b11b90a02d5e0678c0078e8cfd2cc9072c1e901da007bd41be2069881d7a072e84fdcd02f01da807cf90901cac0f23e4070a01f3c074e84f41c22070901c20078a1ed321b64ec100f983505cd01e64469071b01c7446b16532d166864e93b0619364ec10a7632806e9fa1ac1072f99e8f8e9f60ca81012ac1a3a072e02d01da00b207cd01d320ea07b801cba079e01e2e078b018f207c981d7a301b3413506ff81bfc06fe1985de803254d412a593e4ec1079c1e801ca8070d83a43f29d6011c1c63070ccc91df4bfdafbb63e5ac187a632a041c6dca6f93b043e44b4faffb6a424112a066a61f68ca81003842ac1d7706fd403258d4112b4a06a74ac121012801a2f072b42a41d750a70639c1efb067f41e2306a8c1cab47f14fcc7941ca36fb07606c089c01ca57737770d9b41c2d6b16f30e206e06f06fa41c00067f01e226fe0703ef078001a2d072ac29c1d730a5063941ef900dc96205dc81e1acdad4047c328068ac1ca90a5075c428c18e3075ac1ef7077fc70748c1d2547b069ec1cab079a59b81c7f76b076b41b7f26c00d932005ea1db9dc96b4a5e5070a019be0bb0fe0c1c3607098399dc1ea9ac5acdac81b6606f066a8f850d4f89ada9934cac107f07c0ee0a00f0621064ac0479325)) (cond (Nat.blt j 27) 0x10dc9648041be006cb9bc129539129d2c12bd4ea18681a7d964a054e9d06811019a753a921a0419a806ed8cc419fc437610a04006fb01bea063c03fc1d22013981cf57247b572642d0678c4a4192d001e284e507898900cb9630418737f1074de97259281072801df20689859adf659281078dc1e3b16300a964204186a06e901aee7687aa764073f01da2072f8029d89c10649debc19e1076bdb993ac5917bc19bd075fc2a50c60185b964a044f88901db37ab136072cc04bd069b12f01eaa075c01cec073a81abc07cf81db00e607ca81db20759040e41c1e7c079e9ad41eb4064901f3814ab41ea27b4137072f01c6a071e01c687b2075a9bcd7c43073801be00ef081b66070b81c2a67316554ce508ccd1a1635c19e26c1ca4012f0da04e01881ba70b0067ad089bdc18c0141a6a075b81f3c076b83901f280075324041e7708aa84d01c6516474007b841a7e0d1883881dae069a01d6c07ce81dac077a81c70072f25d70cac106f0708c0079803801dac069981d7e6e5342170077a01c6e071981cba06f901b8be01c22063e804b6301cb1072cc1842fc1d3d076ac1a65075f41cbd072ede9c5881da307be01be510192d0769dea5c81a8c333c2a506e7314b206f062ec1abd76706ffc1c41c81d81bb507e00e93200403604b4281cb17a5076841ef606f8c2064ac1da57a76a10698c1d7b (cond (Nat.blt j 28) 0x1001eb10097623041b6c1e0072d80079a54981a869c1de9681d351b23ceb09d0206da54881d23065b41b6506ccd1b41cb1726060d41d7d001e68525079981a74069541fac062062d01de838eade806a4a2d91b11a6062e01d2a07e801df6067f9fe1bc86241d2207480d99fd94841df2079d01e72064a81b7a06fd82a1d060136c6b2068842d50420107880ea9cbdccc890af80365cd4106ec40361cd41226077d81c72071a82f438405200798c19068418b3077c5fcdc8419fb067e41de324e99dec1f3d076fc2e150601721067f0182e72267f7301a9f259281771160001e3e079813f41de03a377807de057f417e73b341fa46818ac1a1b7c964a042dd08601074a89a5c89bede46227d26c7f073b067e01df8076d8e89caddbbf658824106fedc99cd1c941def1f267f001e3a076f03585076881da070e809a81cb47ee06bb1cbdcc404f8078e5c5418a7060941d6b581cb50789c1a3b17b076ec02590981079b0036591010dde52073cc0250c841065b01d7e07dc01de407d001e374f460407dec187f072df1f6592815e7174062981cae071f8de9fa01822076b81d6a6f3381cec081de4067c1f98ced9cc1b66252ad2b40078d53c9ffc1d65583259060107de01cac378127172071f1f981dac060801d686f13152a1ca8106ffc1ced7e1073a41de707ca6976592810ed96480418a1 0x1381e3206ad01cf606606406390bfee1f192c1b8c642a041e2807fb81a3a069982a5086012f96e6b8c943a04ae419b42bafec942904ca0006ad06060781e7e073f01cf47e4073c8cf4cfc3aea060107bc419eb0e617192c1063a81fa007888d901a60068f8ad418e2684edd95b766001ab1073e4375b07ef442f5dc64309048b84ec1e3606a804e41cac078d019a20aa60006abc30789c1aa90798db641fbb0a97218041f7e3e4078b018227fa135074d81abc001ee506b8d95c1e2f0a21c1b731f7063c41e717bd079852b8d4c1d35301dfb104dc3b6e960122ba5b864a04720024352d077e01e38587d01cea501fb640df0197e7ba37a07f08bd9d9c1c2a4c1d64229133434001beb064948fc9981e2f07294007b801abe507c81ce8481fb438de8197c074c01e6c078f0807d06db818ec7b84a9078a8026190c1062d4be69ee19281fdb96290422e9223078ac1ca101fd1fb880749babf6e2817f9001ab8201d2a387b01e66078d83b6e620107606d9c18e57b14a207384807edcb0788c1ea9068bcde81ba9062cd3fce8990f086c12f200dc86505fbee5b70ac10fea758041c2beafdc8a040069ec1c01b61062fc71e57ab47c078fc1e2f0738c0259090107ec0da84077f01aa87693233251216a972b12407da01dea2bc068a01bb227d32c06df01a260eb975805cb0489cb7f7188241))) (cond (Nat.blt j 32) (cond (Nat.blt j 30) 0x156d5b57b57e152506706354773c351318420a04006d841b2b5bc0b70b50a0dc1f81ffb07f46106acc2ea10e0107a881b2407af86c4194186606ea818b60aa07be9c0085423041a27854962b04ee93e41ab45205b0a84d62b05eec1840079f81b2007588dad58cda01a24001b3b06c956d821cc86010b00ae06ac8c9c1e01aa6079f01afe07ae06adf061805b818fa06e07600dc643041af90700a307bcd5074fc1c792b572d008731205ef9ed82ea0c6010696dcc0037188c1973d62b0725358ac1742960b041a330680feb818042e0c8601b8eda7a04c8aa0f58ac1a74d62b052cd3c2169d0e81fe97429043b614e010cceae3a5d681336067c80077ed4ce15358ac1315420a04006c996841e6806ba81ea406bf85dc18e607007b83fb6a5a41074ac1d3b071941e3f078ec388cd09e8025d0dc1432960b051e9d0e58ac1069a9bd4ae2a1f592c1078a5e9d38c19eb07ca53a41a63723015ec1aea07fd9d3f25f58ac1c97d64b04bcbfb5882412ea071cc1a7526f079d41e6d7a427d279271001ae64d8681e3e06af81b6e07207007fc9907ed81a6a078f0dbd2fcdc43aea0e013bb0759c3ae0860107c881fa2068f01a603680eb831804a00c643504c993260fec6439041e6b0799c1ab100ec96507718c8241072ec1e63066c5d658ca81066331eb9fc6b0725f4cac1c64fd3b041cb5001aba (cond (Nat.blt j 31) 0x10c1aec12d7250e815f1007077d82e82f01ee006fc03d03c8287443a069d828a207bb8eb01974065c81b62076d01eb413b2eb47a001b675f807cf41b6900dc873041fa8076e81f6613b0f20f00a1c85438069c8287c077d02e02e81ebe06fb81a740a2801eec3aa065c97957a003661181072ec2e0283547b06b9c1af306bb71f650e8143d079898941a60842960b041a6362e3af001b785f30b607ae81b3c07bd83881f3207406dc043403b6a10106d8c036a1cc1001b7506cfd7c03ac3a42b02cc1eb707a061ec6a41d81b3907bcc79819350b174286b0b20a0bc1ae30ba8218042f81f2e070075e81daa07d801bf006f981cb407ba01ee4079e01e760a943280428a20a1dce88ba10c6582c1749632a041a690608828dd91da9d0e582c10a1c01b2aa8d642a042e14860153085a642a04006db179c1b360e20e006d9028c2a81eae071061c86801b41b3007ba86f4192c0a8502d81f26068075c81da2072b028620a90a0991b01d681fc1fbfed632904286b066a41981ab706b8dac4ce1106acc02a5cc01339b8c973a043b69ce0160192e341e3a20606ae01abe33f078a0f92a17592c107906aac3b6a0e0173f83a751a0530b8310805e001b6306cb56f82841fc1ea506cec1a018691772c2e42dc1e819080a0e42801ffd46306ad4406aeccc01aaf06c9c1ee11b40648c2b41efd7c1ca3 0x5d6590e81073ae169906811344302355e9336001be163c0a1881bb906e941f3f12b07dec2f41de706fac28b7066d4fc03cc1ea1078b4187206cdd6901ab75eb0639c1833fed642905688380007f8c1fe154d201f2106fa41a35073fc026188c107c984cc28b4078d81e3047a4a13f4063d01ab406a919cc28bedc642090419419b36260020a0980081bfb00407ab8025d50410020a0cc0141ba13a400c4bd33f00b4bc4a600a4bb43f0094ba00764320401d2e018200064b70764308040112d59f000d2d035d90e01001bab1210ff0a2843a41eed06ff439d40788d19c1aa30a2bc1efb3b9065fc19a118307b8c5a0e066a529c1c35069a41a370669c3ae61201062911b53f83b07f4f803f41831001b73624108077ac5a03fc3f4287f491941a7f0a2a41e210e50e707bac1bfb06a8428ad07be4edc197f5f2065f42f41fe1073a439828634a906bd41b2106bef590c424146b079c01a6e065a905f063d06680ef95ce1f650e815fe53c00f077f83901ee806fe03f03e8287c462069f828aa07bd85941a7c0a298388ed0197c5ef0084321041cab0799c1afb06da41dbb07bf57dc2a0c420106bf01aea467b5c983a04197f017f45843e03d828782d0f81a780a2881dfa0be0e007b901bf4069e828a607bc8ec019785eb079901af806d981db807d881b6e5ee07db0800dc98604037260414be)) (cond (Nat.blt j 33) 0x41c32069f83bc187e0f858187c0e04a4071b8007be6152582c10b853280402e14d0106ef03d000790a0954a81bed07367e0660a3d41941bfb0b007d941c2d069e42d4cf4337f443a82927077dc61400a0981c220a0901ef607552907267d07806fb01f6406f981fa006406fe89cc19600650a3d02bc5b01fbc0fe078a01c2c069e05dc28f813f075881fee06db81ba4281883a99b4d901a6e6818b82418fc064a0cf10acc5d90281076c4df725f50ac13839c292406ee01df407bfbb5bd0ec176a358ca810a97518058916fc01d484410af85a632a04007ff01eee52106d07ff81c01841be407cf01fe606ef81f78701bf226b064e05bc1b66699952062c01db006ac01aa80a3c04dc1aac074e81b7c0075403041dff0708c1a6f0097603041bba6c28ea0a3a11ad6ed1b43f92e03fc28207fb06ca216590e814650ff281f2907bd51cc1b6106ebdd6590a81b8c953a042f01f63fec954905ce590a810a3b43b25ce0136e0eb973806e3194a81070d81ba2fdc65090498800644f578c061885817d418640a3c81b7e077981de297c632a04025cc901dc6f43b0725f50ec123d001ebd07fb5991c06ecdf07cac1bad07d9cb06f848e819270043103044f41b3423719042410af06ab401d508c1077b01bf0068f01fb20a3981cbafdc642904918010c84410be679063a82ac1ef63604375a7439 (cond (Nat.blt j 34) 0x55a11002b41e68361063b818e3064c08002b42bc19b3079a50141d29066bc183cdca742904c2fd0c0381cef07c8c1bb53af076b400b10b43402590841073b418f50760798c1d7b07395d06a42c106bf8307ae81932fd964290418e7064a400a56b50ad254ed7bc18bb7f2b74d92b054f8025880c11818bfb7d943a05dd806b107a99088fdc192c065f94dc00a36b00a8101ce507afc19a5066fc18f063fda8742905e881d7c2f2431920b057d418a5001ec28360a0d02941c3206ff01e01f02a1ab6610c42411a607407dcc1b7d0a49c1d7106fd45b81faf078dc5ec1feb12d073070a4a883c8196f4070a4c4182a5e80ff073f41cf9192b468c1ba762b10ffd8e18ec18a34a65f3064dc1caa3590e810fa0ef318620a043cc4cc00a4079a0192895c643a052801a4a8000760a207db81d6c2c20a4b018250fa070d81af406a12607cf800a0b4282f5320a106fd41f6d06fbc1fa906d0708c9f01969078c41c3506a841d6b50680292116806e0a3f418e1091f97b92804c44c828330a2cc4f81b6d543676479077841abd781f294a7581baf07de41be30a4943c84719071ddb27e001bf40a0b81c2a6a507a0a007db01bee07ea05d01fe4126078c01d6a4c5fc2920167070d01924064c085ec0e50a0c828b2520e590a810c206ee41e21781818c01bad06706f841f27001f94bc1bf206fb01e2e 0x106b941e7b064999f81b73b7c963a059bb658c424101bec3c03b4aa87071e02976063a01bc1c7c077f969403b64941065f419330680094201041df407ad019253e94b4061ed78426b36b106ac81e7206485ad81b6e5e0003a83b5be01b15fa9f658e815a27f006db018ff079c01c2466c66b003a439c3c5689bd81a8ebc19e92a5061d8e88800dba830419e657e075d01d72077b9bc5ab5abc3061dc1e9cbc1c26a74d92b055f800e10eb6f3067718b41a29f650e81a7d843a05eb4191ad55ec1f22864d92b0400e00e76ef0ea067889f81c323720a2d01eee06307490192c07c981eec50d0679019fe07b819f8c07bc97e4182825eac189f941dbc579062bd5b418aeeb8f96b041839132e3a5ac100ecb7204007d9038c2ec399bac5781db87c1d20064a1e9df848066e829700ab3210ad07be818f107a995a2df190e810edb53805a999a59edbe98c018f426633e723b5da64a05bf400e26e71019b66d0074d01cfc064901ef67b2062f818f262e7212646fcf9642090436990e0133a002fc2f18341d31073e41921062d8311bf9ebc18ef002f82d1b8c2ed73019b627207098d981ee8073e01920141ee6064f818b5d9642090418f31b650c42416fb17c3230618e9f250e81002bc2e9afc2dc1e6a07689e9c1eb40a5902853215957e418e5066a019fe7766f86f412b6f97a3b73d92b04d)))) (cond (Nat.blt j 41) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x17264216990e81064fd4e82a01abbca6d94b0566250b707c88192f00585d984c17c84e02e8196d068d429b00a7942839075ec19a307dd41e2f073c5bc0025900c107bc1aadbfdab03a945d90281527640a041a38069c8036a1c41063a42e148201065b21f658e8106fc616a4ca8162c06da81c6c7370659c60029371281301330b2075cc1f6d2a1aa4ca8100a862304906d9cec875b35e407bf617298e8111a8698f64ac1065880218c90107ae01c66060cc1e2201ce1b88ad46070ec1e7586da42a048004b8490292f1281267360086526040214c9010a8064ecedc2a46064f0c063e41eef1c1df7072fc193a7f7070de1aa50a8173e3b785ba63a041e6fb7da42a04287b6be52c13b70049029ba07ab81c3c0c86318041df7060a001250fb0fe12272d0a13e60688029a8063e8af01c70065dcee42899067f819aebaedb8a041ff9341cad066bc1ee7256d2e1b64ac10c29b6070a81eaa07a90182406b99a81b8db959fc1c380ba732805967c003edca419316e66fe5f06fc06dfa18f64ac1079941f396ec010b1d0681079840371d141003c9c901e16a819ef07bbc286d079a767a10a812403b211c1b86c42b041e3a003ec3c43b83d43c81d0ee419f107fb4297b071f55841e65067cceb01d35064f41f23065edbf018f23a406c8c1df1079841e33064b2ea3f52c14ba06285cea10a81 (cond (Nat.blt j 37) 0x10fc07cfd1841a7b43400cb973041dbc06791cc04c16a002e5d48100c975204cd01f68073a10a03b02c02a28065e019e04b4065f801d904810a7fc1f8282500c4325041b7007706ed81fa0069e81f30440365884100d642404d6e700da64707690c4241141a7406ab819b5066dc4066d81e68074a81ab66c1f3a07ad1ca87d42b0419256e5081cab005bc19a573a6676e966a6eb0019b507af41e7f065b81f7f01dec5ccca81cbe0ef076c01f260eb074994a02065d8183a065c81aba0bb005bc2a25071e41ef707bcdafc1c729f50ec13bb0c1f7c067d365bd0ec1066a419eb005b1ddc1ef0079e9bb019b100d932404016616d16516a7750a7c01a680e9076a81fa44e36ff2f25fb079e17fc19ae0e30e8066b019a10618019ab063dc1a6a73a942a041eff1e0065e81eed071e5dfc83f9005b859058c5ac5a1dcc39d0b01f70069a81f2007ea829ee06998c881cb63f60a4e01f72076a019b007e884c4197a00dc923041a6154283d0a0ecd24bbc1c751c19a80699c1efd0e2065e13fddf418818c03b69141060b41eaefed41090419672fd00d941304196a32a941a041ee73f3edaf43b04076c0668c1ea906189d2e687da42a041f32004ec4d04fdda82f8197107db508c1a3d0a79419372f9072b5ac1c91ac42071a41ee907b8c1841e5afdaf1af81c77004ec5905842f41970065c41964 0x1009dd398027606de00062905d4027eb8d643a04027cb7d643a04027a071d002796fb009e296d90e81009da16d90e81009d04c80273527009c81c72009c48940265b76ed2b040263b76da2b040261b76d92b04026443a942a0406f9069980264c43d21b0406f6537641a040260064c0023f1ba001866076a4006194b98023506193fb69da41008cd7880232076b8006181fa8022b060fffb655241008a47bc0228feb9549040226077f40060e41e2800183847b0018376bd0018367700018351fb00183426f008a1cbc022afdc4319040228fd94319040060b8eac0060b5adc0224fc431090402224f1008845a40220c943109040060981f21007cc1f6a007e41f7d007e01fa2001da74e3001da62f0001da50eb9858040075b43aa5d60100799d8801e50eca6580401e36f8001d675f9007a81a37007a58f801f00cb64380401ee062a801ed068bc01ec066c001eb679001d3e4f0001d3d2b0019e41a28006f819f4019dc19be006f01d8c820101fa003fb6d4100292732300292600cb9570400a490032e5541001d6600b98520401aa6ff006a5d9c00a3f8032e50c1006a80325d14100296046b00293f1a00029600679400a4fcac006614e4006a52006a00290c941006980250c941006900210c941018e401d905010068c5b401a000943050401a30a3a45e45cc1cf77a817d1721a0634)) (cond (Nat.blt j 39) 0x428eb0adcd74838c2827081cb9073fc3a915e9008fd6902ab00a3a82b7244282613f0ada02b700ade4296e1260aad02b350ada829be07c803e828fa12006b980258c8410ac9c1f73487c81fb73c2aa906b88029d4d4106ff1d6990a810aafc282b0a0a4282500c9421045b0287c06ab01c3aa85d94b0429f50a10edb6580451a875ba63a05d6e18e811aa00db8610439c6ac00a7c01f08d41ef60f0066dd40a3c029ac0a6a85e530e60a2a02d1e07a07791cc6a42c187da43a043b5cc60132a73da42a0402305750aa8428bb0ad8c21300ace42b611280ada9806fa41ef10eb0689819ee1b00a2e45a81bb31610a1a41b81af316206bc81bb1002970062ac03190481002b3e1250ad9c293c22d5720a9f828b8541be6130009420505cc6502c15b4068e419e9466164072323060dd4e819a25c28b47711ab002b3d12a0accc2b3b1220ad904bc8a8286d56256f07bac28e30a3941f7f079841bf107706fb428710a1a428610bb07fac1be706eac1be50a58c1aec751940b041a3c081de21390a9d1ff06a44e028b2002b3b1280acc48a15b41e3f0a0fc1ba906ba81ee90a3841bef0ab07284286706f942b391200ad882afe0accc29a706bb14c028b11a800aadb8402a3062b00062c7b6bf66c10018af42900a9c18aeed7f96b04027ceb7f96b04027a06d9c027a06da002794a1009dc1aad (cond (Nat.blt j 40) 0x44905841cfcc96420905b9c1966009fd40aa997901baa40187b0a8f82a2e12b17112407d804e8c1c2976063eee5b712c10ff0a20a30a4cfae7f12c100ea75404fb03a94c601a5b943a040279382aa05be0a2d02a360fc10292e4fd141bec06f9818b80aad261710ec10e8531804007cdc4c41d3f07df4283d136009d4a0a9f16e828b00f8073c01ba076007cd84c0032590c13f93f82e106cb04d84c9aeff7108241079f25cf10ac13bb36a0adb42ba90fb98c631a04ae00270142a775b506dec5883d41f310a4a44fc1ee50feba78043975c43b057dc3c41c35009b420a9d16c9ce01f2e0a58829b00a4e97b81bba07fa0fc429224f1009b02b620addc29eb07cb449c29610a2bd6c41d08104b02b029af0a4f41af9531640b041bec406cc28a200a6403041fbf07ee41fbd06bb81df90a0dc1a3606ba149c1c00149a428ac5ae07ca8490293e23e07d8830829ac0a4e97a81bea2630a2801fe207ee01d3e374064a88d048c1bbe015c57c41fe10ae005b099c28aa5ac06f070801af4068965d4c42411fd0099428a85aa06ff82b3b0adc02974005321604412416606bac18ad081a221fb0098c8e01f3c12a0aae02ab40a3b81f240fe0aab81c225ec0ab9828a40e70a90a7f81ae107ef02a828f206abcb0e30ff76db64d92b041c41d028a923e06ad801660a5c0025d4d412600a28d6942ab1 0x40641be71700a6954fc28f7201b6a07fa41fe107f8c5e43c0297176256007b94ca4293f0708c0602a780a5a828fe1c18360a98a5d7086c10c5ea59370ac107f8028620a5b94f405428fb101ea50a8dc50ac942a770a99c59029a153b0a9d4296706d982ba1402bbf0a29c287f0a1ec19346e617712c1d96fc4b041c230a5adebd4bc1c7b0a4cd9c80341e3c0a6885a81c221c28f8073a019310c2a280a7d01802be20a5a82a34539975c42b04c84287b17400e40b078e85a050a3d81ce60aee85c82b703ab0097321041fe70a9310804297c0779828ec07ca8297e06ff81ab60adf01f7207bb01e2a2f25352fe07cb90d4bb663194a81079dc2a2f00c1c1e360a6881eb80adb01ab416407c9820a98979cf99e802a22078a81e280ada01ea42ef0789828e60ff37d2ec00b0adb429a107addad82b6b06acc297f0a9dc1e7f07b8c1baf07fec1f650f90ff0a88429ed1696be06cec2b250aeec1c31070bc2a2d0a39c28e506cc82a690f507614a94293d0b412556b071f43b6dce0100ba732041de506ab4283b06bcb6d92b0458c016c16a063bc2873078e41c75068b01a760ab761006801f7a07dd828e45e107d819b81d7c0a4c80105ac01028400c2be40020af9400c2017149d804ca8970aaa579c1bad0a2f41f6313d3c5e0283b72600feba4041eaa42013876e0a507e901d66063f42868))) (cond (Nat.blt j 44) (cond (Nat.blt j 42) 0x1072cc1ab40addc29350a28c1b600aabdff86c04ec48c2f0293b0b306da0498bc0007006d0a999062b0a1801bf407ca18e06b9f07b802a7206e842a3606b0afe81ea21ed182b3c072c9ba04a01b770a4d0b0a2f02aae071b81a75ebaf94b044e43cc1a3d068f03adc86016e362026d071a83e8296e1a2ebfda8a0769be52c1001ac91be0a984b62606fbc1ef907c8d8cc3d9a06df01982bf5529135101bfd0a5dc21ea06ec41a2d06ec0ba81c6f001a82a60298941bee07be0306ff029766320f552813400ba752057ec2839079ec79869d806de81902bf31fd0a2e428b506dfc1cb70f20719c1a370668d7f0ba09a17fc3d40068065182a3e2188c2838079e87958c02b3c0a5d81bec5c196e0a9f029327bcb5ca43a043e4df418601e6fd963190428b2dc6f94b07b2be52c16f45b50ee0018c1802c220a8e435fe06f9c1ef107bed8ac3b81c7f481b74065a42a29782bed160dc941090418340a2d19b81b68078b1eed4801b610a2904b0b841c6606e9c1ba80a5b81c6206fc81bf40a8f8292c060e41838005fc2a370aa8c29ed0a6b41bef0a9cc0325884156616f246c818bf2068c20a5e01981b807db0a6ac28b10aa9c28fb06fb428fd0a9fce06dc1a56610193efdc63290519428a8a85c63b05bd01da57666f807ba4070b06db570af981c320e3063f83a9c8601067a7b942a044e01ca2 (cond (Nat.blt j 43) 0x403658cc11b267c00d9213041c3566f072aee3258e8106facfdc49030a6c8fd48e0024d0a50adb41aff12b06acc2c291ff1fd0a9ec2c2f0b0ac1f6307bf45c079c4f8296f0a4fc1b2d07a845061b841e8078bc28ef7f506fa81de707cc41c637ac3e617c762070cc28e933a7283f1066acfd81eaf83a921a046f0fccd8ea3594a810aa942c31002a780c5f41c3c0082450a10a9dc1ef90a5ac5b07e47ec2b6906bec49dbd82a273fd12e1333f20669c1e7b07aac1ea50a7dc1f2d72c0aef4fbcfc002028060a9d81f3e13906ca01e7c1fa062a1e9c3fae8e0107cac4c029f53fb07aa45e818a3070ee96e5ce810020abac00c6ac00c6a400878800790740b08c6ec1a0197f061dc1baa0aa8c407ef41f3707bc41eef07bb41e711321330a58dfb46ac1b211ea1a912b070fc1e757a26fc07c97fb25ca417e80ec9858041e2107ca4d9d5f8007607306506e9c2a6c1b4598f98c47801cb212106fe81fb00adb871b92f00a6a065341600e1081b7512b12d0b807ff828a8274068d000750720710a9ad563d12006463007ebc61b806fe46ccbbc553313f07c8c2b690a68c197b0700affc6dc2be36ea2f4071c42975102aa90a4fdfa449dff7fb190a413640a6e8187d06da01c6e061a8296e00ec865040070901b690a6e06c41b61001c429a31bb0ada42b650a5fc186f0a9ec1ba2065dc2b3f 0x173e0739429fb0adb4194da01e029b317bb5ca73a0418750a3e81b6c06ec401cc40810b871080400e50690e206fd819eb0a0846f429af1f9064ee98f486c117b062c4f001ac1a819dce09072fc7f02a370aeac1b3d16900dc961041cfe0a7d1e0a0988819d01eec1a817d1a117f1ec0a3d0794036884c107abc1eb1641920b048814dd04281072fc2e94c2010b853080429e9524853a21b041cba1b4064c800635c1fff1f90ae8c1b3506ba46d01c657b92ccd46d81c790a8bc72829e707384307b946845da593486c11e4002e42d82bad066fc1bea0c1c3b5a606fe05ac18b2c64ed2b0451e20029731ec768dca6429045b40742d42c81ae3441ff91f37b3146c01c730a8a42b7d06cbc4ec187e0e30aee41a6b4bd67d07afc1c63062e418bd6a9168963d21b06d93b4ac11bd0029e8072c99b47c819bd0a1800642b42c42b7906cac4dcd07fd47bdebc187a06ec86a81c3b06afc7d08b028fb0a4842c3b078d48071bc2a250a6bc1bf607aec1df9066dc296f67966c0a7944f01bad181f3d072c419bc12f0adf47c41f3f0a3cc28f5070a8306fc16a418a7c86ed4b040070c7b27f52c15ffa7c942a0400a80a6e01c2006fc81cf007d9828ee0a5da58f50ac106290044e0a6482a82b7206c904c0607fb87a1ea018731ed0a3d01dec2250b0d02e068dc9c036588c106efcca1d98695cc428ed)) (cond (Nat.blt j 45) 0x1070ad1a01d2f003d860fa0a7901f720aaf02caa0abf02af00aed01bf90af902836079c07a41fb40a3b01c302f00a8b068c1cf22f8237070ae99364ac107c8c8f18e41c2907cac1b68070801d671f30042670030aeec0082bf8001f02bbd76a6a70713746c1cf1248e09c02c7f070e850a8841cf30829bf0a39c1faf17e07c9c1c3b068bdaa029612f46ab1a1003d01f03c1a0aef01b6e17a4c40a8801cfa0a6c05f81cf2202ca61692370a4f81e360a8e81be84818f206ea819fa0a89818ea34187a0c2926088a0196a07ad19e4ba818e1001e81dc30a7fdda19073bc726e0b1f41c3823606f0a0dc8c478c7d4adc1f25001e41e83c820a7f82bba06db05e060b29059c8d4293c078d1d9d8073b81b7606eecc3400f10780790ef0ed148d07f09c82bb906dac5dc2ca31667665c1ced0a9946d0f067dd0074b53901b486ac0add4187b0728c1ca10abb429bb0c7edbc018e82f80639c03650841079d000760770ed541ac2bb706da45d466aa071fc1ce90a7a42b730728429b9381d2b4e2061e42aeb0c8c87e89c02ca1164764073ac2a631b20a884c9721bb4ac12f5001d43b4b067cc2bb506d9c5cd3305e040adc41a499030a7e42001cc3a41874071f829b6001cc90670aecc1b6517144037259816a5241cf0073a029a6081df6187d000700710e93c2bb106d8c5bc8073bc29a51731c19ef (cond (Nat.blt j 46) 0x4296827912f178271002e82f1f0b91320617b22200acac8b81ce16fd074e429ef074b4898036e54c10b0b85fc03b6e9011ff00dba7305dedfb88d06c48888a879c1c3833023206bc01da00a5901b201742af27507d9002c30a7ac2001d3c140644bd86c2dc90a1ec307ce41a35071807847a4792e1710ec1068b41fec2aa1f20ac90297823813c2710b0981f01ae40170b512d6428f70b2e49bc2c7b075ac2c6d0aa8c9941bb507ee41834072edbd428270ac8c1f2f07ca41feb0739d1b91e48911f81f270b1a51f02ac2cbb0acbcfb02ce10ac4a64a901612c0adb82b660a1a01fe607e908887ec1fb20ac882aee26a0b09802ea1c016f32240b2ec1c2c00cb654041ea0072d02b2c071a830b1a01c3b06ec81f34070e81d6c070c4297a26d3a4072b08fc3b29ce0107407bbc9982869012507dddc5f901fe21bd070b882a726b0a5e000af1274c8ec9d09c82be10a7c4032e15410b08029f4064b81c250a1881fe007df87d41abc0abf0991ee42a3a34b0a8e01cb00709c03b2d881071943b2d4e0100fec950402e94c810c1c331b7070a372d90a412a02640a5c400fe0053214055981ee7066d829330a4bc292dba6e92b04296e072808ec9848ce99324ac1003e48183f08c030a7981f740abc82bb606fec2be60a0e01e721eb1f50a4b81cf406ae8bea1ee98e81070b01ba307c941b7f 0x400c40e600feb840400c2a300030660748c0081d2a0022400bc0bd0621381360bf2247b5230228223073908e861c8a42b2e0abe8e15c808c42ce807ab82c32074f02b3a1a30a7c878440b1d81c6906f812cc1f620da7538059dc1c3e075a48c44b81da512f07bcdcee90a8106ee81f68))))))

theorem ok : empty (outer blk 47 700 48 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 47 700 48 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,true)]]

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
  (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100ecba104013c00dcba504013a00dcba304013800dcba104013700edc9604013500edc940404403b2e44100f00dcb95040340372e44100d00eca950402c0372a54100900dca910406003aea54101600dba9104050488032ea54101212000cba930400fe00cba870400fc00cba850400fa00cba830400b500ca9800400f600cba770400f400cba750400f200cba73040000008f0402ea59410029002e1d8c10028802a1d8c10028002a1d841001f81ec0261d941001f01e40261d8c1003840321d481002fc02e1d501002f402e1d481002ec02e1d401002e402a1d501002dc02a1d481001c403259401001bc02a59481001b402a5940100e00c7650040302b4021d9401002ac021d5181002a4021d51010029c021d50810040076546040000002f0401d9508101f00a98320405c021d8d41001f0021d4d81001e8021d4d01001dc02150cc1001d401d50d41001cc01d50cc1001c401d50c41001bc01950cc1001b401950c4100000007c10098727040000000f04021d88c100000027c10096524040000003f0402a6048101800a621204058025884810140086212040480218840101000762120403801d8840100c0065213040280194844100800642130401801908441004006321304000000af04018c84410040092105040000007f0400c8414100000033c100000bf040000005f04000013c1 (cond (Nat.blt j 2) 0x40271983210904026ff53210904026dd53210904026b26d543210904026f0fedcb804026d0fedca804026b0fedc980402690fedc880402670edcb880402650edca880402630edc9880402610edcb7804023f0edca7804023d0edc97804023b0fedc580402390edcb580402370edca580402350edc9580402330edc8580402310edc75804022c0ed875804022a0ec87580402280fb87580402260eb87580402240db87580402220cb87580402200da87580401fe0ba87580401ff0edc6580401b60ed96580401b40ec96580401b20eb96580401b00da96580401660ba86580401f30fedc480401f10edcb480401ef0edc9480401ed0edc8480401eb0edc5480401a50a985480401e40e875480401e20d875480401e00c875480401be0b875480401bc0a875480401760d965480401740a965480401b60c875380401700a965380401b20b875280401b008754280401ae0875328040168096532804012907653280401a80b875180401620a965180401a408754180401a2087531804013f0a982180401760c962180401740b962180401720a962180401700a8621804016e0d7621804016c0b7621804016a0a76218040170087521804016e087520804016c087510804016d00fedc404016b00edcb604016900edcb404016700edcb204016500edca604016300edca404016000ecba304013e 0x772550e4100e8ca972e550e4100e876e150e4100dff2e150e4100df72a150e4100def26150e4100de72dd50e4100ddf29d50e4100dd725d50e4100aa3faea4a4100a98dd372ea4a4100c9b7261ca4100a88dc32ea58a4100dbb2ea18a4100db32e9d8a4100a9b725d8a4100bff721d8a4100bf72e1d8a4100bef6a1d8a4100be72a1d8a4100bdcbd3e61d8a4100bd4bcba61d8a4100bccbc3661d8a4100bc4bbb261d8a4100ce372e94a41009a0cdb2ea54a4100cd32e9d4a41008c72e5d4a4100988cc32ea50a41008b72e5d0a41008af72e4ca41008f0cab2ea4ca4100ca32e9cca41008972e5cca4100ae3261cca4100c8b2e98ca41007ff2e58ca41008e3e618ca41008db6618ca4100ac4aba61d8ca41008a8be372ea4641008a0bdb72ea424100898bd32ea5824100aa76a1d824100bc32e9d424100880bbb2ea4c2410089b6618c241007f0bab2ea482410088b66188241009f49ea61d88241009e261cc8241007f2618c824100af5950c424100ae7fb48424100adff648424100ad7b648424100acf7248424100ac47a2ea48424100abff548424100ab7b548424100aaf7148424100aa7d508424100a9f5508424100a971508424100a8d9508424100a87f8c84241009fff4c84241009f7b4c84241009ef70c84241009e768c84241009dfe4c84241009d764c84241009cf24c84241)) (cond (Nat.blt j 4) 0x403f0863921b04046e429651a0404a8759621a0404a6849621a0404a4749621a0404a2549621a0404a0839621a04047e739621a04047c539621a04047a439621a040478829621a040476547621a040474537621a040472437621a040470477543621b040473321a90b0403b0862930b04046f421930b0403ac863920b04046b321920b04046c469218750a040469543760b0403e7317650a040465543620b040461421530b040461431520b040374fedba99040372460fecba99040370feba96904036e43cdcba96904043adcba869040438dcba769040372fed9769040370366434cba97690403e9fed87690403e7feb87690403e5edb87690403e3dcb87690403e1eda87690403bfdca87690403bd426cba87690403bb3b8fd987690403b93b6ed987690403b73b4dc987690403b53b22fdcb9876904032e3fccba964904032cfeba93904032a3f8ecba9390403283f6dcba9390403f4dcba6390403243f2cba96390403f0cba763904032adc976390403a3eb876390403a1cb8763904037fda8763904037d37af98763904037b378d987639040379376c9876390402f23e0cba95390403becba75390402ee3bccba94390402b9cb9743904036cd98743904036ac9874390403b4cba64390402ecf9864390402ead98643904036536298764390403a9dcb54390403a73aacba54390403a5 (cond (Nat.blt j 5) 0x10179f15364ec1015f261f58ec10178e55358ec101792ea324ec10178ae9b24ec1015de1db24ec1016fae9324ec1016e6d5324ec1016de95324ec1016d615324ec1013a16daea718ec1016d2e9718ec1016bed5318ec1016b695318ec1016ae55318ec1016a6152e4ec10169dd52e4ec1006ad69552e60e810168d52e9ce810168552e98e81015fd52e18e81014de1daa4ec1015ee152a4ec1015e5d52a4ec1015de15298ec1014d55d552a60e810058e12a5ce8100585d2a5ce81004fd5bd52a5ce81015b552a1ce81015ad52a58e81015a552a18e810159d529d8e81013fd3f21da60ec1013ea1d258ec10158615258ec1014fdd5258ec1013ea12594e81013e1d2594e81012e54e551d94e81010ef2a7b4ac1011aaea7b4ac1011a2ea758ac1013a261f4cac1014cae9b24ac10139e1db24ac1011814baea718ac1010f94b2ea714ac1010a6e5f14ac1010e94a2ea70cac101096e5f0cac1012e261f0cac10148ae9b0cac101482eb194a81013faeb190a81012ce1daa4ac1012ba1ce58ac1012bd2b21da54ac1012b52aa1da4cac1012a21d24cac1010b21924cac1012aa12594a81012a1d2594a8101299ce594a81011fa1e58ca810139550dd8ac10118d0dd94a81012eaa3188681012e1d2d88681011de1daa46c1012d216988681012c9d6988681012c1d2988681011b21ce486c1 0x58b94b42e1c86010fcb758049ae1ea4ca81cb7d96b042e95060100d9625045e50b7b658ca410093213041d8c8601011d4a9d4edabd5c54a49a559cbb4dbd5dc3fb2d6010fecb78043fb2e2013340aadcb752904acc02dd51814fe4b40b743180454bd00fba84047821d2a4ec14c8efb65882411431004f927f6d4fcdf4c84fc48e42e1d0601417620a042d50420101ad32ffb6a81017936ebfa6c101789ac32ebfa6c1016bfb2bf66c1016fbaebf66c1016f1aab2ebf66c1016eaebfb6681016e1a9b2ebb66c101a956daebb7268101a8b2eba62c101a86ebb72281019fb2eb662c1019f6e3b71e81015ef2a7b5ac1016aaea7b5ac1018b721fb5ac1018aee1fb5ac1018a761fa5ac1019c6a7b71a81019bedfb71a81019b588e1fb71a81018861fb6da81017fd7f261f71ac10199b2eb65ac1017ef21f65ac1017e6e1f65ac1017dea1f65ac1018faea325ac1018f2e9f25ac1017c6e1f25ac1017bea1f25ac1017c32f659681017bb23659681017b2df659681017aa9f659681018baea3196c1018b2e9f196c1018aaeb261681018a2eb29d6810189aeb25d68101889892eb21d681016f188aeb259681016eae3259681016e29f259681017f32eb652c1014b17eaea7152c1013dee5f152c1017daeb25d2810149aea7b4ec1017cea7b70e810169261f70ec1017bb2eb64ec10168e1db64ec1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x4c956e5cb57bc1fc2eccfc38d5b59e0ca51a5584a85ca41d01d50a4fb49957acdac785a896841d81cc3f6dd6012e00770b0db7e96b041e07c403a58d41fe9632907fa4c824107632080404ec3e60780b43380bc53a23e2fe5a46ea364566864a93b053c43fb6d60139a0a8243d04883d96815d94d1b90ae32ffb6281cb8d96b041f032d506010b8640806d761d281b5d964a04383fa59024100648299388bd16a1bf16f81b82a8cb82c94f199cbe10e14c09c1be018c190fe0ce86c0ef08d16d365b8cac10cabc1a07841ab65bf8ec106b4a8012fcbc55cd6c41ac29c1d0b94cac2bd4b55ddaf5287a964a041991c83fb6e201341dc3fb6d2015366612f23341aa5a26f65b83b65a451505882c153b69d4a4108741080418dd2a48681063cbda74a0418032d0c201461ea58e81b4da73a055f9cea486814021cc4201012c5d0792fd0a152b6362e73294ff17f2e35776eb5ad5652a55696af5a344bcc2f43f2e12010fcb858057ed964390418c02ea10813774610a9642804019080c108542080480ba754805d6a4ca814934612a58e8175a963a04210c420156f531620b0404a32b55696bd57f3c1acbbc1cd3f58a0ae4fe53c48c5ae4414ee4bec5c4df47d49c551d8ca8124b1a201284acd59daed5f4d0692ed0714fb6262b73f74ef22f6b70ba721804029d48413b53791f15772f716d571 (cond (Nat.blt j 8) 0x10ba531804047456c4640eba7380518498c29d8c2010eba548046a46977258c2412680074a1a73d92b043ae9d601fed920906ebb66281003a8c18d016c55a54ed4dd4d59ad2b52ad0bceb4d9d7eddbd8c438598c3f4e844956bd68dae8b8ca9cdaddac2d82dd1ac1a9a379643c5672d3232bb0610e90bc225235cbda85a04036a148106d0fed85805113c13a0c87418047ec9771063632a90b04310c860112bc5d874a071361ce810c54108061cea4ac1417320a0405290b50f13750f95774a147f2b773f52f204cc321c8601872a90b04dfc86ff0bb0c874080401d080410aa1f353964293b64c82410c542080469c05223345e873c5fe0ae0ea36e0f257c6a73384785702b07380a30a44383fc2740cbc02a4889499988600fdb9504de47bd7cc1842a81882b13a40542b18b855200e836c0f057a6a533637856e1ee3325e673a5fc5b42f45b85f23fa52657c5ac07812a0790670a80b54b40aa0ab0a907b06c5ea07d0c43108041bb1369ce8106c0120a962b00edba7053f0cb9789cd97e0390da03b15d9a84cc91c95a8aa9cc81f41f90c96c17b8dd0fd9488a33c0fdb848043f6e160106e00ba850047a5ae855e15a50711230600a10ae4ad7e12a486810600c84108041832369d281013d4fbc2842f4d8439558c99cc9d6b5bcd79d3ecb8c3215060112e0670a907206906a06b0084f3 0x133f52b2b907e7b000654130418240054214053dd5b459001d8c9810063203042a41e42918846c5db803721d4101da82b419d2fd8e53bffb6a4a4107033262c01da02ac18247a83ad3373bd546321a054c951d8c6813754f15e94e1754921b0489151cc86814ff2ad0610725c029d8d01520a73dc2b069cf68ac107f0a00dba75804f5403b64941a7d963a055941a4036884c100dc21304c547310a042e950201a54c21b0552a486812b15e74a9ba8d96b0585b65fcb8ca75a052dc2e1502010eda85806152886c101cc81d4f4a74bb5fb0735f72fb4a32bf5b15394b1a73d21b0658f486c10b87318043c8072e0714b95b14a900c975205d857d07b0a4a25fc4b676d37877c241948fed96290403b6a54106c0ed9758057ed7bdc98bcd2ad2b528d1ecadca5ab0ba7318056a14c3729d8a41973d21b04a2762c072606977500a743504025d88c147976436f00dc9610485f45e86ff2ec4a41b0feda769051cc3b6a12015a25f65a0ca7d96b06d329ce81b8ca74a0520b843180480ee01f7b832b4a14a54fb77673c3672a56e747316316100dca81049d17c11e3b6be62c13443829cc4201b4c873a04c9400eb631920b04da5d963a0405c3b69d60147c13a5a05e84f273333e27c40b138511c131b4a76d92b071db64ac126cb4c763a06d71d8e810eda548042d0c42010b532080438294f64ac1)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x107b57f32d0f256f66756b56d0e1060f81bc1824060dd3ec183353b22b2277616712d5859f4a95f78788cf50dc71250620b9063a74d93b04bb07cc5ba7d96b041882e9d0601417630a04006133a0635aa0019803ae95010660eb541807fb24ca412e401e8d4e59dc1955958f4e9d5a42a5506014f67e72700a8541804e9c60093203055c8c81fdc182a4ee66a1fc00c985004b8c3d4cdff724ca4152e217753c09e09dc96329058001a8e895b8bf03854f16c96b8df19e0300763240419819c3bc2fc3a999c7dded01a005ac37a67677a53066e3a056c2fa53c63471fc418244e857c194b8d98ad87dbf7248241dc93209043bbaff722815275904e94829504201003bd4d569cdd59c47cd8e54cc7bcdec87ec7ff4e30076424056a85e14d9eb59909b19806102d508201b5c764a04ac82e530e9483a9101ea03ad32691a65315a337166d1ef7250edba58054c998003b261015717eb63352d1e9375009320705c5602ee0b30a24fa7b56287e57f84bc54a632a04a0e5fed93290403724cc1a76d93b04aa82e9d92010a76418046bee9f64ec1416320a05529cca8157d003ae996010feba58049f003fb2d01fec93090400b97b620019505413ba060a8182636420c395c0cf98e865602f23d7917897816f89e89d89b88d952a0ca8162b0ba52180429bb63e4ec1a5d832a0403b51c956b339635 0x17ff6bd6eb733062b57e5c8c9a4e8ce9c1e50ec18e90e90682fb12931b9c8f01e8e94d6f12c4d03dbfb6a5a41feda909042e9e94ecc2ef25b64ec11303642e62bc26b0b874280401d084c1448bc18f0405886985ec2dcc86011a0f96320906df698e81edaf96b0407f96f900ca875057b82f9ac8df03f81bcde8032a1481061f4bbc8c1e7eb6b700cba71045c1b6ba6be726062808f0dd84fc3f8ad96441d803ae1501100258c88123100d9635059e401706204a60b823d004310004ac419d0a4186c477061ec18e30043210042d0c86010b54218044af69cc4241199a74d63b06a1f58ec1066548732a048d29cf58ac17002742702310f537a170d963209045c00164b5ca84a06d721d281328a84d63b041c01906a43fb21601389b0013f5b70a767b3650e760d8c3a44a887790edba8805aa0186a6e02263aa3a6622108ac6ead729d281a74d21b0404a97bd5b36bd33d6271f91fa5f30a33610e35018632b51f600ca97705a80329d46010eca7580418642204018a00a9721804186b203569009620304da88881808849f801354a334186100a9624050908f03a3fb58ca41225d358ec11fe0a974180401306b227206b0e200ed96506a1364ec1009862107fb5882410ba84180506188281001c4ed41f5684cbc36b76ab7e23af5675695370b366766532d0bf0b85418042c007e41273b348e) (cond (Nat.blt j 12) 0x15ea67e0f222d008855bde8cdad0c59e508ddac53e772b2e03f1169064b44ac03724d4112f46043400dc631043b4ca5362158215042010670690ee229015ac7f5cfd88d9d5dfcffc59508c02a5d5811215f80f44b6060a0182a064a0ba43f803ae550100eb75404cb9b76673836464196e0670a43218053439497ccb1c4d44d032b43eb42d00dc63304c8839801f700ba75406ebb65681ba7ed6b04ec038803bb3b724ab8029504810e800ba8560616e9068160053d303aea12010eba85807aff25681a84c93b04fdea325d681fc93209052502e47d007362e63bc1441800f100c963304b93f718ca410feba8807aff72681001c4a8403258d416eb01e6387623e20b87ee17e081bc9fc1c1ba0052d761539060dc49cab1d6fb7716370b7479063ac1933301ced32a0e81283295060127800a541404032a150133b00a851304390021504013f90af3353e5dc97439040325cd41dc973290429839478401b5062c92f4192906806a0ad46f084321804182c0fc2a10043102042d402e950c13e20b3102accd02f0fc8f9ae325d6812bbc97d63b041f801af3bf7315297bd16d2cecc3b2a1601138ca7ed6b076a0c424107a00d9633041ac18cefc284190021cc581638008741005cca582c1274418320a041f2a0f58ac100695f9458403729cc10149c18251a37bd6e55a90edb758043b6e6201 0x46b9af91b01874616c01c4c8418ae5a66bc43e0e52625ac061b1bc819727e832e061c8196356e0b42853625b21a11f82173203a22b459189190cc9cc6a42c126a1300cb7318049bc986dcf64ac1009891c99c0e3250fecb4804c88bed6df2d358ec1cbd975a05ee44b765cc42410f9016ac193a5650ab1a56b54630621623c18af637064a1f8568c4d4186b5a70682f8471239062e41ddf95acd0d418a37bf43f061a55fc03fb254120a88bd803b65841d9631090470f61001d8c48132d2641ee122dca7329040237255f45fdabd0f44bc18655a10622f246b061fd5ddab50bc2d8187d0658dee4bfc18633221345addca7439043fc40ecb75804be0bbcca7f658ca41008cc4ac183f064fccbf2dfb5ac116d0cb741806dd364ec1008bd5f5a9dec50c45dd0d541341274e9060f4193b061ac18697790f24cfd4ffdce41f172ee1c02e9508113f00ba5400583ad00ba84406e9358ec1210dc3e49601a05c44b82771064635297cda9c3ec8d80578064d84d11a850730750fa235008a55dda85ead0addccd3ef7332e83f90a7121060dc5c419354391418b3767769ca7dc6b044dd10f607c0feca88041e84a90adebca1314670ec9758041bc1c43d88c4057343567d7a742776f24fadcbcb90fd4183f0e816d42b284a83f41833064c4576b32362f22166e9f71ac162677718c8241183ae5d601)))) (cond (Nat.blt j 20) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x10eb985804f3e80b70ac0ea17c0ec1f30feba48043fae16016a43ba1bda4b873a04ad9ca40065c46c061018f87f87ea00dc936051f5ab403718d4124f8806291b14e50ec985804ff869802a5067e4196c1ab3a300edba005898037258c11ad1e3b4c983a0538029cc86012cfe43b66160133b2324b2528005dc18ad098c4f942f80064e49f84b402618dc12019231e55f90659068d9f419621818b70fc7e77fd6f54a3175062a419e5066a49e4dec42e533c3301ac7a57a346300f9835044c498001d08441266178176009e98e2ddb64ec12771b4003063f9bc11f85c018a61e006690df17897817b98d828cd88ccd1c92b803660d416fd77f336009d9bb91f05b818a20629019be1be06689fe11e01a018be7225bc6ec5e05b646e0a10f53314aa1ccd4ca5df9df168019c498ee0cc032dc86010cb742806df68ca810f8edaf93b04215086011fb475009c01896d86e1ba11d85a0187e5ba07b32b4a4062e16c1b991a03bc9b1fc818b65ea67e6fc065f0ce11c9ff94a8187c065b55e019e4863a92b042f070bd4ca00975450437f43ba3283aa1a92bc46c7d1a89cde29d06482c1278289a8b009b16c9280187267a1fe0e265336813a36250cbc49f72e10e410feb8480402695af061bc18b15a933606c63f46946d43f0bc0edb8580421fa54d90cf0ca402b43a77e5009984f948019ba0fa (cond (Nat.blt j 15) 0x106594193b060cc182d060c5bddab5bc5bd4a84eb0e80ba65f58ca8107c0e900dc637041a3d7ed98c641a0559bf7190e410e812700ba18d87801a301b244025cc981288bc19e45ef067cc1a3b18817a1c18ed063a549d48d9c52cc19792421d086017664763f80e80e41221b43f01198848c3e88b13bbfb18ca410e800ec96504bbc2ec6d0489ce038c06312e3667300258c841063a01a360a93218052b40258c8c15200ea9758051bc3846b4fa4fc43ec2f59ac1829067ad3ec6dc1a271a900973210489819a50a8721804f00a874404788b9d3e8ea47b42a10420139ace124c86811ffb5c984a043ddba402b81b05720639888019e47304be063634060e0184186a06089a068b001d8c94116b1cacc388ed4dc83009632504780fe93b1cf1dd9ce8ad09e87c49a0a847c86c51f11f86cce8c18221b42e12745e62752b00188cad47f5cb52ec2e86e852b13b36af0668018390606310e03704e74bf2335c1a2979ffc19e14f14e91dd8db9cefd4f468c2faea358ec14a40a8321804e820ca582c12bd017fcac46a55ad306894595a7f37fb0618c18ed718b47e5ca52dc2d86d818bf13e3f712d207b020be2af0bb17f36c46b4e3017f98d0ac07e1ca12d82d46d5b62c6418ec06189fe921a856a0689059018be3f67f213d12c1c7ac2e01936065dc6d9ac019bc29ff9fc12919f1ad02a1d0601 0x519019600a8632805ca5c85fb4cef21bb4ac1b5c864a048cd088006d5ec6e4064e884326b607d301834c96ed3b05386ebb262813eb062d00150bc8a4193f47713e2403b58d41060c000d0b41e00324c881060c04bc067b066225069d47dc1d81c0193b275068a81a3d065bc19653019b36a9067d819f40710a8732804ca08c9791af91c9cb0facefc394806298273c7305aa065e82b4182e4be01aec1931061adadc962090725b4cac13b23b30609c29508201c96fd3b05bffaff2628126b02e1f0cac1b87dc3b041825019c01a2c1fa069a87b01adc51b9019f12666c4061f033e10a6321805ae5abc183d019b89a01a2a1f8069a07a81a5a49b8889516fa067ac18a46419ef06590193e201962064e078c4584d003aea10126318182152357f6ab5e3060ec3ae146016fe029b58ca81bad632a041a3b140668262068907c81a621e406350c6bc1ff2dbd019e5061f819e9064f819380eda658048f520649cf00da63705fe9ff15e01a380eba2180430a73aa754a32b05aa0bc8066323d067fc7b41a3d1bf78f1dadc7e866ef067815dc1a6106494193713223b067c81a25067908e5b8c1923068841a6507b75a642a055e0790bc3fb190e4113c4394372590e410ed759642a04063e067e87a01a381ba64a009753105ac448c02a614010eba818041a2a12a064bc19251b01818fb067a819fd)) (cond (Nat.blt j 18) (cond (Nat.blt j 17) 0x6d725d281974d32b0403a06f200fedb50403b6e0814be6e46f40669003b2e08132f47901ba819fe37c0b542f0e527406b909981ab0066a90cc1a474e200ca933050c16850d29f24ca81063f018fa2634be0668a1b24ca810cc0638d1f7fb660a416f647446c43901b94ddc9bc1abf42c06b06a8c9843802c4c069d01aa706ba43f4827476976737533b14d889c8919a9406e437626e06af90b418c2bd8b9c98197c4290682be06a809802fc2c02a1ce09ec1a91d1dc01a61063e81aa22c1a7306a9992b217f06642b61791700fed35041871241a3e063dc18f54773734b9479c87d32b07fb650e41fed930904197a062f018e8c86e32b04406b8d9fc2a190601a7d942a05cfcce8ccc00b7069ac1a7e7622888d7f9a01aecdb42989941ab5424625065941a2e42006146b0679c1a772370b60a707f72f068f01a79009743105cc81a69069f1d821ea50a81424a87d32b06a1f0cac17fd6f5feda93904bc818a60096303059d418b106f517630a041d9086011fa0b85108069934cac1627b5ca64a0729b4cac10140a94ee14fe4cf818e201ab4cfc1e17ddbbc19652a7069a48dc1aa72290a80790717212644d0f5ce41a2a0638c03258c41167389e8b063981a3b069b81a6a060f8183c00d321304e4eb00ed93507b27f4ec17ff5613f44373fc0fba7580418bcbafec8a06ea3b5ac1336 0x15317a1b8c652a05fa01983dd1ec1b34178238067e01b380f800391280192377300f982e01b612be067c81b2e59e91e89df01aa9065891f450b326516e0a70630819307724ea5e8065a0073332d06a98af8af41b2d47c066f5e8c2e41af12af12e0ff07a7ab0cf8c5981967854932b041e91f4187831bc8073106a80f8caec19ef06a99dfc193fedbf98b049845a8ca819f077400ba756051f01aa22ba009763305dc019e606ca11d51dc19ae066e18e82d12f81a3a06bb0aa84a43e81d5e981b8dc81bc66ee2001d508c1854a92b0552a4ca81b54c32b059a81d52a529cd992a13f9ba0193e0679148003bb75a942a041c01b0193a3a537e01c9cee42b52dc1a3306b8cac41b212a31220f30eb77b06aa019e706ad81ae97ad07526e06cb5c964a0590a4c2c114193947006e06f070361063d42ff729d8e4107427a07507667c67a3a1073a74d32b0545d08281012d53df21b4cac1066e806ff3b10a306cb02952bc1a2b0ea06aecaa41af927b0fa0eb0e37732f906ab81ae106af519164bfeb8743905c88b4934f04418fa063b02b43d0021c848172b0ba821804800dc97306e3b65e8133efed96390419b15eb22cb8d975a04a8d7a02f4cd2a3590a8106be48f83908749632a0406f53a706a901ab7fed6439041e92902fc9f81aee2700bb97d642a041d81af5fed3209048e42ff25f4cac1) (cond (Nat.blt j 19) 0x11693e11402dd50414f20b7421805ac93bd0bc2840370c8417c042277036a06cb0be81b6a2ec16b13c1347e43270f65207fc06bb419a63bd13b15384589eb8193e7ba067e81ae3069f02ec5fc196c06bfc1b327f672a2b50be6b2062d9ed81ac285924c868106b749321a042c53ace9dab819a206d7ba0bd3aa859321a044c803fe0f2137655065e019a0518812c4f064e81a6676473e0689021ae622346dcc53e4fa3b001dacff53623381aa1064ecbd41b65068ac19397674b22729f4cac12e506991cf002e9d48127a761068841b272e51641350b00689c1af806cac1b6d0a964180440a83ac4b41a6b7d932a06df650a810a772600197d4f3fd96439052e53a802ed0688c6064c5cfc1a79064cc4b83a503019772d7dd2a17ec4f81b3d06c840364c881063d018f20b9213c03b2e16014b600ba852053997d8aec6886f49dc2e9d0a0101cf84a4390b1c1972197c928cba01b381390e2065a8a06220ce01afa2ba12a1227b22f54ee7ea06aec197406bb41b20538b8c632a06e324ca810fd1f732a0c18ee063b02fc03f64d414f74e347616206cf5fb45f4073a065994d03813a8b901b342b606a0e4067c9df1cc18b05848f007393eb18b8c1b331340bd065942fc03aea141065b04703ae0860106d90cc41af32b31230fb7ab2ee4e77e306ad04881ae606be5dd5dc55dc192513e066 0x41a394cb981bfb062e41a6f7af069cc1a2d00d96230419ec3b017dfdc96290549616a58e81087321804214c8601063f062afbaed97a0403b58941d975329041963069f54c11c1192d325ce8143501d71906d0a9631805f9819b806ca81a647a4069a0ae4abd4a82e10c20152bb8c754a054af718c4241069dedd718ec1dc7532904debfdc7a040459061062065553501baf06f841aa50629c1a3d0ed9328046cc0258c98100d963104fa46a019746ec975c32b0419b72403258941167168064e93a81970065b93b05844f803f58d414ec06b943b29d20106bea9d70cac1b75c32b053e03add5201278eb7fd6b04a9c0252656bd6c53d419a54f67f5012459a818207f40669001950ba85480402d5ec02d191ed00301af800c7be00b06be003819fa00d06cc80219518100d7ab0a975480402c19f700a067e002419f9008067e801c19fb006068980141a3100406cac00c1b2c00206cb4077f43106cb81b6173906094de4ca41b792fb17a17416a12550b913c05c4258c86010ec7ee7bc5be7e0065b01a367e806bc41a2832918f890b86c520ba8518043b216a59281517320a065934cac10a901de50acc8c1b73068d4590e4eafed7639043b5c860137106cccbcc5c858c4edfaccb83f549c18231697b506595f841a21759321a040325d401065e40371c9c1065c16d01b2372e2b906bc419aa))) (cond (Nat.blt j 23) (cond (Nat.blt j 21) 0x419653f4001bb3061902e81afc060f01a32062992c01c3e071a8a16f2c933725d4e41068941ae7001bb1061e0186200b9842041af9060e41a2f4ad070ef729d4e41063ca7d65b041aef06b8c1b21d653109041c3c7327a40a9743806e325d2817aa33b00732110419fd0a973180725f54ec1002a82cc2d02e82d97981a70063f16981ab606ac81d9000dc962058bd8c58cd5d41a25556b01a2766d063dc90c1f16f7f6588241066b95e56981ae643f5772b5002cc2d01aaf7ef701ae106ed0f3772ae067bc0194c44143d06b90acce89d4ea4ac15b9415320a047560dca632905d298c681002801e82b95a41aa97e906eb95c4cbc1d8c420156e53cfd96319056cc3b299601071dca6319054e9e9612e98e8106699cb00060fc2a01d02941d42ac1e82912ec19c18ed06a8df8d006fd41c2706bac1aa75b706bcccec1b3946e2fa00c9623041ac1c2e314e97359068806c5606691fd1d2a58e814c3b69d2015640eba7480769d4ca4106ad159d59929d4e55914f83b2e1201060ac1a6760426cb8ec97a044a725bb4ac146a065dc0062fbaff72a81533dca7529051bc006e06b064c4ba41a39001ec1b41a01c81a81be806fe81abedc97529056acb80ba818bf069d5ed421d0c601063f01a78254e8b53c2f9c9753290725d0ca4106aa03ae5d20153a2e7fdc620904006007106106706b4a77f1 (cond (Nat.blt j 22) 0x1133123130521072bd0c49066e41b6d062b41aa3063dc19f500a974004183a7fa1bf5e2072c81cba06dd8025d4841752960b0419b0062882e5dc9d2a54e81060fc1b61753962b041fcd80eeee1f18ec10bf001bfb06ff418ae12d1240ff56027b0774fa072a10a8025d0841066c4f0728c1b3f06d9418ef642e108601241cb2759632a061258ca811b506db0a0ed984804c0729cdba6358ca8197d652a0598ffb594e41ed6f53b041b2d069940062e83bc3c818a40f50f653663206db8ed81bb44e907f06d06cf0fe57d4f070f01b340b41419a46acba7d65b041b67dc6520905f99fa802a61001068366061acd8050018b606fbc1bed0f1062814c83d81a4026188c1071d46901b374eb62d06da4ec41baf4e4690b81ec1837060958ed3c83b65d20114195cf01868493b7fb594241424a8d652a065d758ac1071e41b3d014b1f8a5cf58ac1fed652904ffe5f594e815ba014a03063b0fd81c98c80062ac38149d88c1b3f3a706e952e81c1e06cb525e60e9d758ec1063a8fd01c18c0006f883c43a4187371006cac186b0698539520698dfec3b65520100dc957052f41c2906c84287714c4241b84c53b04db8b583b65ce01317620a043073dc97429041b2e401c6a7ba002f13f42f50a8c973a04025d0d41974d62b043aea0e010ba743804fb4c94006bf4183d068cdeb4d881c63281b277eb 0x400718c18f417316a2e10bd06eb018ec06ce15801cee470061d81bba40c062a81cac6290628029c50dac02062b15dc4a43e8d381bb6069d8f005c818f35a50fa0b7062b41839181f00163160063c802a5cc813b65797af067c5be58cc1bb5062a41c02d41837005981c3f172063c16885854f0187206ed88062981ca8625061f01ba8063a01abe00a7544046062a418a70b30a4061d4183597d654a06e325ce810760b8310805aa20e9d06810a50018ea070e44ec5814d8186c06ec0014c4081061fc1ca15fe061d41ba1063841b2d0738d1958ad5b140fe6230efc97d52b0725f596c12c1ba9069a403b59541001c34063945904ed5dcac82b94c41cbf46106df41927458081ceb0a26c7c0906e9c1a01ce32ac7c1841801aa506dac0070cc58818e45760ad40186c073074530072f9180406e98014c8401073841a67061e418297ed071ec29c1983cc183174182b3e20aa84b973a0418ac181980070c04b05815cc4f04dc18e16320aa06de418b906abc1a2152d66f06ead00e7062c43a080640a60670edb848044460467b87d63b065d758ec10720ee06db8294194013313812e060fc1b7567967d3a20eb841806129d4681004944e44ac4c04e04a04d58ac1b72062c81aa8067e80261d001060fc1c5d0e58ac1060f029d042013b643f84a753a0470a53663e12039800709018b513412b)) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x100db82205360183a16b5018f406ca2e3650e816401c926800610036e5cc1005071840141c64004071a40117b8193a003070e40081c3a001ca8064e46dc6d86bc6e17ac6a869c4881d2d5a506fc41bef074cc1a79064c52d41b2744025084c1065c001508441074e41ae106afc1abd06494025d0981074d9dc1d4e582c177100a9424041cec06f9002a4848100653150418280874328041af5161739642a0438c923eed6f54b05bacff83a4bafae7f5ac183a942a041863d6fd54a042e0c8601dc6f54b041aaa78fe818c0071e06a05e819291770f25750748d294bd81f41a2d581c336b906be4fe0fb862c3c1f9c4068bc18af061bc3ae5ce01007431004fdc18e1311001926074b10943a818be061d02a50c601667240071cc192417517a16f1726b42ea073ccfcc1af606da95c01cfe4a007806ef0196607a67522f94c632a041be532e0748c1ab798c651a04183012c3f2fdc65390771bd4ec106ea01ae0001c6e063fc5d45c01c2906bbdabcf9018a106f941af1062aca209981ac3ed5ac1cf947b0730688c1fc1d251c3006532704186c7f23fd005b85ac5cdab4b8c1c2706bb4186d3ec06bd41b63073ec1bbf067fc49cfb7f7194a413ea12794c653a065d718ec163d06ea80060fc1801cf7067e41bbb005dc18f81660ff0bc069b018e8060faa3195281076005a4e62bc985319041cab 0x42848bc4a97f5899ec5ecdbdc1ba71a7069e40081c2200f200325500100d2402a5500100d0727f100c07200b9742040281d41df2765d281008066b85c801c19ad00a97440401419ab00a97420400c7fc025d51c101a1f52212221f76392291ff1f222606f00974230418ecfed9429041da30719ce069a57a41bff5f2775064fddfc7bc1bed1ac06dcd5c81c7f06b8c1a657bd6f17eb065dc825dbde9c196129bd802e9d001743a92b0528856b16b2063d41afdcb6d92b06d8f64ac184cb63a0401f11fe487bc8847a98c419c7b47e87f485e35ec77906db41abd6eb0cb75480418e4075f01c601e856b7e475ba32a0419396ee76b069841bf7064dc6901c77065bddfc3b6dd20174ba63a058c9eb5d2e94e81068e9dc9ae11e85a54c6a42c1167070a400607c7d98a9c1e91ee1f32c7dc025d0941062f41d75070e4397fb654a4100dc953042f41c2d063f418fb063e41ab5066dc196d4a84fd0e42a006d8ea3655281075eae32552813c2e01d25b8eda7a05ca818fca7d954a071f6552814ff078177b8c743a04193f0a40021ed33b007ac7a87b87855065b57fd1506f86f078c7b17075c41d6f06be41af706bcc193b075b41d6b0076412040219050106f941be37a5ed9f54b0418ea074d93b01d6206aa8196247d00d964704037250c126d0ed821805306cd49c6e3250a8106fd83b6a0e01) (cond (Nat.blt j 26) 0x42803067d54c01beb1f816fa75d93b048b030099c38dab49b02f49a49ac9d81cb322a63f4e77677f506fa4027027c26c6ac0e20b9074278071f8025d4d417371c19f5ba7d63b056994981be663c1d99c6f419a452384a731a047982e1042010018c9dc99c2f02d01bc19f5075889ac2f4999a9c9842e90c601701dac07290c7320ca75480419ef06aedfad4841be1077b508c6e15bd8dffb658241576665076e05d019a4066804f4bdd98492221c5805841f6a3654e810ba831804c6188281318520a055d6a1758ac1009b88f82adca819e8070c01cae43a752a041de9531064cc880067c077c01baa10598023b0b0488dc2a018c2c48e81f419e9759ed1076844074ac19e57e106ba5fc41b2d4f706edcfe41cad00dc6510459c19ae1ad56c16c2ed13d066c8192c1af168064c18dc7e01dee06ea2a358ca8116301c678548d09848d8e0dba7480419b706a0d8c9f9defc32dd4e0106ec9cc0023f0ab0a76419e36752c1c731818fb076f5ca81d7b627567071ec19714f61be101ca5077869f594a81166066b06a4192a1f2077a01ba2a7d632a044f40067802a19c81dba53c12ea75d62b041a959861736260019be0a250722c2396700a600a9724041b27069f579018e50638d4c6482c106ea86dc1b6000dc623041aa97bf071f54fc4a41abb56206616fa7d953a05884023b23422b22766b 0x4008b0a9067b801023070f406176a6b8067849a80081dec00207b0082a831b903e81cb648025d4cc133fb654e41002071cc0081a260040739400c1d7b6780030f35af0026bc0f266e009dc227b2ab676060b4182176700207e223003ac3bdae41d89d4a88aa49dc1cf953a0748c1cbf067e59ac2b19d01829060842a81bf5773001f09e0aa03b9ae0884206fd019fe068881cbe76466a060a8027006894a803901fc3b02e5adc3b49ec1e49d81e2d0076314041e205a0077a81e2a7fe1e943417966832c17b077e019b617a1a4329073999cc025484c1a8d952a04026c26d26f06d0e90702a36b30e507727c07295dc88c8294c86015a0a85d63b052e8187d061fcfc436e952015eb067c028edd764ec1)))))

theorem ok : empty (outer blk 27 700 28 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 27 700 28 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,false)],[(2475,false)],[(1385,true)],[(294,true)],[(1400,false),(837,false)],[(1400,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x100584032ea1c1004fc032ea141004f4032ea0c1002bc036a6101004e4032e9dc1004dc032e9d41002e803661d41002e003661cc1002d803261d41002c402ea5941002bc02ea58c101300f98650404403a6194100f00d9865040340366184100b00c98610402402a61841002d402a1d941002cc02a1d841002a402a1d441003580097002941f00261d5410025800a207900987530400a500d96500400a300c96520400a100c965004007f00b965204007d00a965404007b00a965204007900a9650040077009865604007500986510407c025d950101200a984204006100987470407c0261d141001b8021d91c1001b0021d90c100188021d51c100180021d514100f0076546040000003f0402a60c8101000987350405c021d4dc101500875350404c021d4cc10000000bc10076536040000008f0402ea48c100000007c1009872704040021d89c100e008762304010021d49c100000033c10087525040100259498100000027c10096524040000000f04021d84c101a00c621204060025884810160096210040500218848101200862100404001d8848100e007621004030019484c100a006521104020019084c1006006421104010018c84c10000002bc1006321104030024840c100a004210504020010840c100600421010401000c840c10000001fc10032101040000005f04000013c1 (cond (Nat.blt j 2) 0x4022e0eb965804022c0ea965804022a0da965804017e0fd865804017c0ed865804017a0ec86580401780eb86580401760cb86580401740da86580401720ca86580401700ba86580401e40ed76580401e20eb76580401e00cb76580401be0ba765804023e0fedc4804023c0edcb4804023a0edc9480402380edc7480401e80d965480401e60c965480401e40a965480401380d865480401360a8654804022c0edc9380401bc0c965380401ba0a9653804012e0a865380401a207654380401b40a965280401280a8652804017c076542804017a07653280401fa0edc7180401aa0d965180401a80c965180401a60a965180400fa0d865180400f80a865180401be0cb62180401bc0ba62180401ba0d962180401b80c962180401b60b962180401b40a962180401b20d862180401b00b862180401ae0a862180401ac0e762180401aa0c762180401a80b762180401a60a762180401320765218040130076540804012e07653080401ae00fedc40401ac00edcb60401aa00edcb40401a800edcb20401a600edca40401a300ecba10401a100dcba504017f00dcba304017d00dcba104017c00edc9604017a00edc9404017800edc92040340372e54100b00dcb910402c03b2a54100900eca910401c0372a441003b4036ea441003ac5a4032ea541003a459c032ea4c10059803b721810059003b72101 0x100aee618c424100aee614c424100eb7fb48424100eaff708424100ea77288424100e9ffa48424100e97f648424100e8fb648424100e87f248424100dff7248424100df48df2e48424100decbfeea48424100de7b608424100ddf65c8424100dd725c8424100dccbea61c8424100dc7f548424100dbc9ee6148424100db7f908424100daff508424100da7b508424100d9ff108424100d977108424100d8fe508424100d87a508424100cff6508424100cf72508424100cee6108424100ce65d08424100cdfd508424100cd75508424100ccff8c8424100cc7f4c8424100cbfb4c8424100cb7f0c8424100caf70c8424100ca7e4c8424100c9fa4c8424100c9764c8424100c8f24c8424100c86e4c8424100bfe60c8424100bf65cc8424100befd4c8424100be594c8424100bdfd0c8424100bd790c8424100bcf50c8424100bc710c8424100bbe50c8424100bb550c8424100bb83fb72e0100bb03fb72a0100ba83fb7260100ba03b72e20100b983b72a20100b903b72620100b883fb71e0100b803b72de0100af83b729e0100af03b725e0100ae83b721e0100ae03fb71a0100ad83b72da0100ad03fb7160100ac83b72d60100ac03b72960100ab83b71d60100ab03b719601008f03fa59601008e83f659601008e03b659601008d83f259601008d03b259601008c837259601008c03ee59601)) (cond (Nat.blt j 4) 0x1011ad18b661d4e41011a5183261d4e41010fb661d0e41010f3261d0e4100ef766190e41011a50e261d90e4100eef66150e4100ee726150e41010ed0ca61d50e41010b7faea4a41010ad2a772ea4a410129f72e98a4100cf772e58a410109528f2ea58a41012872ea18a41010d5093261d8a41011f72ea14a41010a7721d4a410109cffbe61d4a4101094ff3a61d4a410108cfeb661d4a4101084fe3261d4a41011c72e994a4100fc51bf2ea50a4100c972e5d0a4100c8f2e590a4100ffcfba61d90a4100dc766150a4100dbf26150a4100fc4fa261d50a4100f8d1872ea4ca4100bdf2e5cca4100d976618ca4100d8f2618ca4100fbcefa61d8ca4100d876614ca4100cff2614ca4100f84ee261d4ca4100eda61d0ca4100cde6190ca4100cde6150ca4100eb50af72ea464100ead0a72ea5864100ed4eb3261d464100eeceaa61d9064100ec4ea261d5064100caf6614c64100eb4e9261d4c64100dfcff772ea424100df4fef2ea5824100decfe72ea5024100fdf2ea1024100eacdea61d9024100e84de261d5024100e9cdda61d8c24100df4dd261d4c24100a972e58824100bcfe618824100bc76618824100bbf2618824100decdaa61d8824100bb76614824100dbcd9a61d4824100b9e6190824100b96618c824100cf4eef2ea4424100cfa61d0424100afe6190424100afe61504241 (cond (Nat.blt j 5) 0x1016e90e588681016e0ca588681015aa1e508681015a21e4c8681015ddda150681015b5d610c681016b95add6188681016b1d2188681016a952188681016a1ce188681016994e188681016910e188681014fdd6108681016810dd88681015f950d886c101196a718c281014aea6d88281014a6a6d482810168e086a42c101685086a42c1015fcc86a42c1014b54921d6582c10148a1ca582c10129614a582c1015dd086582c1015d4c86502c1015cd0864c2c1014853e21d6482c1011e618a482c1011e6146482c1013ed3ca1d6442c1015a5085d82c10159cc85502c1015950854c2c10139ffb6ea6410139558ffb2ea64100feffb2a5a41013854ffb2ea5a41012fd4f772ea5a41014ef72ea1a41013bd4e72ea1da41013b52f37261da41012dd4d772ea5641014cf72ea1641014c772e9d641010f12c54bf2ea5d641012effb61d641012e54af2ea1d641012dd2bbf661d641012d52b3b661d641012cd2ab7261d641012c52a0eef2e61d6410128d48772ea5241013ff72ea1241011fd3f72ea59241013ef2ea19241013e72e9d9241012b72e1d9241012ad1eb661d9241012a51e3261d9241011fd1db661d5241011f51d3261d5241011bd3b7b2ea4e41011b53af72ea4e41011ad3a72ea58e410139f2e9d8e41011ef2e1d8e41011e51a3661d8e41011dd19b261d8e41012ff2e9d4e41 0x5acda8a1da50ec101aa5a821d650ec101ab19fa1e594e8101aaa12594e8101aa1d2594e81019e21e590e81019fdd6190e8101bc2a7b70a81019ee1d764ac101baf2eb50ac1019ba61f50ac101b9f2eb4cac1019aa61f4cac101b8eea324ac101b86e9b24ac101afee8f24ac1018fdaf6ea718ac1015cee5f10ac1018fa61f10ac1015bee5b10ac1015b6e5f0cac1018e261f0cac1015a6e5b0cac1016e66170cac1018ed8ca1d658ac1018c21d258ac1016ce15258ac1016be18e58ac1016be14e58ac1018e58a21da50ac1018bd89a1d650ac1016a614e50ac1018cd88a1da4cac1018a58821d64cac1017fa1d24cac1016861524cac1018a17ea1e594a8101899d2594a8101891ce594a81018890e594a81017ca1e590a81015ce1a590a81017ba1e58ca81015c61658ca81017aa1e50ca81015b61650ca81017bdd6190a81017b5d618ca81017add610ca81016e90dd94a81018ab2f588681018a323588681018d6eb21c68101891d6d8868101889d698868101881d2988681017f9ce988681016c21ce586c1014ce14e506c1016f56b21da486c1016cd6aa1d6486c1016a21d2486c1014ae152486c1016921ce486c10149e14e486c1016ba0e594681016b0ca594681017a15f21e5886810179a1258868101791d25886810178952588681017820e588681016f9ce588681016f14e588681))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x407bba87d65b0407b97b0987d65b0407bccbd965a0407bac8d965a0407b8b8d965a0407b6a8d965a0407b4c7d965a0407b2b7d965a0407b0a7d965a0407ae7a987d965a040722c8d865a0407f7ba8c95b0407777f5ba9c65b0407f3ba8c65b0407f1ba7c65b04077db87c65b04077ba87c65b040779770987c65b04077c7e9bac965a04077a6a1a9c965a040778b8c965a040776a8c965a040774b7c965a040772a7c965a04077076b87c965a0406e47bbbac865a0406e2b7c865a04076aa8b965a040768a7b965a04076676187b965a0406baa7b865a04076273d87a965a04072fba9ed4b040730987ed4b0407aab9edc4a0407a876edc4a0407a5cbad94b040731875d94b0407a1ba8c94b04077fba7c94b04077dba6c94b04077bba5c94b040727875c94b040777ba6c84b0406f7775ba9c64b040773ba7c64b0406f3771ba9c54b04076fbac874a0406fb6f2875984b0406f96f0875964b0406fc6ee879654a0406e9ba9ed3b040766b9edc3a04076496edc3a0406e6987dc3b04073fcbad93b0406e2987d93b0406bdba9d53b0406be987d43b040661985d43b040735ba8c93b040733ba6c93b040731ba6c83b0406b172fba9c63b0406af72dba9c53b0406b0987c43b040729bac963a0406b56ac875983b0406aa874983b0406b16a8875963b0406a6874963b040629854963b040 (cond (Nat.blt j 8) 0x42ea086010ba7518072a350ac1161dca75490729f596c153b5950a41018c5dbc3fb28a015700feca78058b4ef5c9c18e116b6e97376313f5443ee886010fba878048c48b4f94ef41d42a14860173a4a24260ec53452edcb86290429d482011641360fba74807729d0e41252b02a150e01d654329041d0c8201074321804018c80c15bd00963240725bb4ec1017f8eb9ca1cf9888f983fb262010754208041d5086010064203055f002590901c96ed4b0400638f2ffb6a81001863dbafe9b0400618418bfcbafe9b040777ecafd9b040060f7aebf66c100183b062e72ebf66c1001839ebafc9b04076dcbfed9a04076dcafed9a040060ceebfb6681001831062bf2ebb66c10018aedaedc9a040062b0182dbaedc9a040060ac18a9cbada9b0400629f2eba62c10018a6baedc8a0400628f2eb662c10018a2baedc7a040061ff2ebb5ac101ffeea7b5ac101e9ee5fb5ac101feeea7b1ac1001878a9edc6a040061db63b71a81001874a8edc6a040061ca9fb71a81001870060961fb71a8101fbeea771ac10018217f0987dc6b040061a72eb65ac1001867ba8c96b04006196e9f25ac1001863ba7c86b0407ef7e6987f65b0407f2edf965a0407f0ecf965a040060f1fa61fb7168101fb363a5968101fa9f961fa59681001835cbad95b040060cf2eb596c101eff21f596c101ef6e1f596c1 0x10075434041d50c6010753108050c5882c1011ac7e52844942ea1d2017767e408b0a1298888f0e913011a47dc3f2dd601cbda87a051f4485cf5f853fc7c43f2e1e0117acb8d96b043f2d46017e200b751206a1b64ac137a5fa01eac196558bf5eec036589411465f820de0707001abd0fdea419631ed76b7b97ef074073063363173075403f2a1e010ca87480439c1d01d57d4dd4ddcb06b481b4be4622fed964290403659141516420a07b65082410002dd51010b75418042dd04201541620b0406a343373f77d7ad6a7681d018c6bf72dd5241c96d42b042900061e1f8146a043077a064d1ea8025d89c11bd73b76543706299a8c18803b2a1414418364f647a4641605f20a75218042dd486010b80a87218050dc69c3ee996010702a227e07400fba74077258824107b4be46643200a874005d29882810fb7408053ed2a41c6df215281d654319041c01d0c4201071d653109058b42a14c601c85ed3b04066e7ae484c93322503fb2de013fd73376777766f583fb662010b64d45b458cd18ca8d32b047ed6510907b594ca41d65ed3b048624dcb7539041d4c86010199dbaf72a18a41664cb7d65b072a3596c10b75108042ea14601518620a04063e77e0fecb58044843fb2c6012f000d962704fac5e5bddd958f4f341dd087b658824100ed965056872f6606810a2009821104bfc02ea1d01)) (cond (Nat.blt j 10) 0x1443e124a9da5e94b04c004bd3dc182d0ff22100ed9630403fa5941061bc2d9ab765b90ac112b060814c16a003b650c17403fa51410a94308042a50c6016be543620b042a5086010ba5438042d470b20692bffe64329042841f7697992c10b73108054ea48681b7da53a040314d90868130214c420101cd1390183e57c26e060b819e82727fa52007f0a61724fa17e07b07a2220a50fb67c742a42a9300875410772e15241060242a58c20160bec018c804107532080440b85308041a94d9082814c29403fc070316420a04de428c04ca0a04ba060d01ed9c93c05d1ec1fd819d2006532104406432180438fb650ca412f9014a196fc86a932a042190ca01060cb72e1924101c892c9fa01d0580bed964390401950c417ec07500654210765bb52c1060a01bd9993905a1fe019b24ea722124060075432804025084c167e07c2242a16a50a815cda42d819b76f10a963180765b90ec1012a08d92f858838df060881a5980f882e9d06010bf0be7f1066adecdef53e42a5906010a96438049dc19ad0fb0e6cb8d65b042e148601301d5042013be0b85438042ea1520143085a932a04024c84c1546321a04a74a963a0616a58e8107a0b85318054c5882c10019a00ee4787f2658c02bd2b84c9e914b01942e15060133d854a92b042ea14e013b518acfb658ca4100d963505058c8281ed93209040 (cond (Nat.blt j 11) 0x403b6e5415b623a061d81c5680cb82ea1ca017670cb72180570fdb758043f6dd201063981aa07f82b80c75218050dd0f418f56333250fdb87804ac819eb0fdb6580418a562d4b10fc0ee0c7510804d864a92b0480c7541804031d51010c75438052c03e149032e152010630c74318044b9d2e18e8100d8bfa590a4175b864a076e3a5ac10077bc56c062d82d908601132db6e94b07fa50824100a9b6dfa4ac119bed1fc07b6566062c01a6a5b85fa6780fedb58043fb6de010a11e81e21ec1be5781fe060e972a62a22780fed878044e1094ffd4060fc32dd46010cb7548053851e5aadbe5bd432d5020100d93250403650941d86e92b06ddb64ec1b76d94b06d7619281864a91b06192a4ec10cb7538054dd90681076432804ddc32d4c6017a0b5d863a041d8c8601863a92b040530062a97a0ae8af8f0ea0eceda86290418ad014b8af15887a03942ea1ce01168060e418690629d5fc3bb65b8cac16e446a4660a6282e42eb65bf8ec10737330a93218042b84d42e8db00250c9c110150c82010643208056dc1dc2982882d800064321041bc025908810ea0148c187d0e46bb13b13a5bb2ad060e56dc18c1e8cf42a01901a2f17206512b22d343a41fcbd41f0032e1d010cb73180432dd0601b7d943a07fa50ca41182e94c6010aeeda53290550ea4ac1b7da54a0404f906094182f5ad0a1 0x41863eda5429043b05e45dc5ec3f831cc4201c7da53a040060dc19ad07e064060cd78c193d0b8060d419a3208fc3b83bc2146a0ed44f98d42e818ef170171167173162172001aee7ea32e631a0403f98d41001833066a41e8180182f5fb5bf064e47d83b01831065fc423b0ea0eb0c3c82f04bc69421a0777063d44a04a5084ffc7a82b83e45b04d802351a60bb1a4001aee7ab0c4140060c019a607774182c5bc064d99d0d98e0e71f30e9305dc8e83a0506bb5ea80190804142e640a0403f9914100182c066881cd92838c18285b8064c99c0d8881732360e43665ee27216f7c18a8edb864904021d904117776e4ee0b5075edb86290418e10764218045e41944bc4c08abf9950a41db8e65b041804ed4d84c4006094197b06c4818215b1064ac317276966933b60cfd79c9ac5a018fb06ad418e75ed12a1200f81761770ef1283ebedb8549041abc1bb12e0f513c1371260eb12501ffc1823065e41a905e5269062941821065bcf5af064a599c1a20060acbac280622d0fcb6580459003f2dd010fc7518053912d9d932db64ac101fe96a8ce1ff819740652d780990c7727fc065a8a062801ecd063d01aae2be0cb52180418252e50648d984ccd0067e916e906234873d00e9625076d7a4ac1db6e92b05a0fdb518052bc19233a18aa42c151b620a04075fc9fd0196200edba505fd4196b)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x10db7538056a9589cd1ef880ee28006294187963106a81a444f418cd942d819b96290668db84ecc0372dc4100cb870043fb21e0100db8700438c1879067bc3802998ecafc18fb6b90f506cbc1877067941a8a8418af3990ea4ac115cb91991c0314c8601126d86e94b0717618e81011061f01870628069dc813468cf02b496fa73a061c819e006527c6203ae061d019ea0bb0a16362ba0f4063d819367320c753080492917b318c5504281536410a0590e55a30c864380721ba4ac100186a5fa065901afe061d98881a712c02e9950112d4ccd41fd2d4299d6e992810c7531804031d4d016f020025085c13a3061a419bf0b007662b2af0e9063ac192b6a9735641a90b07b65042413ab75ba42a056b04b41f07738641a0453400ab0668818602e42ae180060fd7bc193906bcc186b5f7069980299518120ca81d12a8df01862066e02a41bd890aa0388192472e52c163284a4c5508281642a90b040060f419ab4099c183b5eb379060fc19b50a606c6212a51a222606b063dc19210659418671ac0f62220e00f87a30f75251653ca346c0ef49848b0bd494251701f6142e9506010fe1b757a0c74108047a31f6952811700ed0ec00183b066c42881a018375e7065842f018390669cc2630f20f318dd57f4a848885f86a1dfd484584516c2361fe0f42c91ac3b923d1630bb52506767b (cond (Nat.blt j 14) 0x418f13b1121120065adca459713618e810a5067983d1ed369ba4ac1137c4da63a057d17d98caa42c10a91f2415320a0614ea4ac10036fe062f818e2068e04a43bda90ca01964063801a2e0ee66e066e01b72065e819e87ae063a8afc2b0ea84fc3d03e44b94c07c818a462a46c75ba32a040062f1aa0f0a943280418bf068d44983b1a84c941961062f41a2b0eb66b066d41b6f6bd7ab0639c18f50a5432804150c86010c54328042881b726243aa3a41391260ee065914a95a1598187e061f3b6a18e4100d94350519361ba4ec1c5da84a05dae8ca81c5d864a0610ea42c1067944a81d90c201c76d94b040062b99981ab506f066062c019fe0a32ba062c81a280f90bf6742f8064d02f98f819a806d899e9bc9df818ba0639101720783a037a12f0fc0e4064e8f0ba6328054ec0190c8c100a6434061aa50e8100a86470418a51a3843a92b0449c318c86013efc6d843a05dae90e8100a4325050caa42c15ed516320a042ed5a96f9f9b613a4ac1003ac18a063806a9c1858085901a818a2067c02c018a4067e82c5998ba819261210752ac6303be0b27f80b30e914800187f62f3bd0628c19f90ea0b06652e91e673b064ec18ab0075433049ed6f83fb596010bc0630b936900187c62c06699b90ed880ea0628019f60e70ad6622e606489b803f01b36061f819ec0712a8062d836dd4601 0x56ec1bf53bb493510ec2a548601fed952904037254c106ae81ae0069a81a686365a0060c9d91bc15fedb969057dcb8d4a578c19f1583b69d2010edba1806e9f596c106fdad321c6814cbd836d042012a1550c0cc7fb614a416abb4d853a069f614e810b43108042e9cc601317520a0400683ab00ed86505bc9006ecc1be2456abfb594a4100dc653041be2481a6006e941aba06ba9506ac003721cc130321d0601417620a046068dd5b5ffffb6a5a41417520a0403b6a10167c00da87304c809c108c000a962504ac1194eb49b806df815b98fbfb658a410bf3f10196e4fed8619041ba406ecc361c860157a06ed0015084410c7421807fb618a41633068bffb618e41ed8f96b041aa706adc037261814a053e748632a04019505410065413049dbd9504241f96410905fdca83b63d96c187b964a04fe4dec36150e010dba548048918cd9ec4c8010c40810edb878052f7e58c424100db85307e58c8241006531104890e3c0065f018f8063c018ee063b01a66068f1ef1cc19f10a84dc3f43f1ac8cd819722330e12f80ad7d172c3c1ba62eb192e08a473be3b816d13a127128065e0e836dfa5ac11c4060bd6d56dc36dd06010b21fb74ba63a04b24a0019786cb06e88310c8601063a41a370bc2f30639d9dd09418eb069844c83e1ab4cc48b8b992cffa58ca412233b813437ac4d853a04a725)) (cond (Nat.blt j 16) 0x53b50e4321486010c854380436ea1e012f72e16f07386e20e0b85d92b047b4bec19bd4bb33c3347ccad8f55ed506a42c107c0e17c3bc3c000e207c06cd41b3776d06d9c0372604100ec984041b295bb0d6a4037188414800be76906ccc1b630ae06ca440a00a17ed066dc19c29c1c2a070e42a18841c3b42107807907a4a106806906a0ab06ff8187324352d6bb3223254b5b7c954a0418da9029000bc76706cc41b610ac06c9ffb6a4a4107d07e06c801bf3fedb9290429c1ab50630775232cbb002a1d0810edba48041a397eea365ac107e00bf81d54942a1d0601002d0fdc1b9cfc1f41c20070bc1f97dc1c31005421604a83fb590a4100dc643041f9ac01aaa06ab02801b2606cd8285a06e061995500321d0814ff6ad0a334be15058c2c10a30a4fed620907fb58c2410a362e00dc63304037214c10d852180428b1f6152815326b4069a00321c40166906f061ccbf12b51dcfe4284a91beca9428ca990eca9c6c4afc19a1b7c964a042dd0c60153d74c853a0428c2c82c400a472f06ca4d2eb00741020429d042012e70d871080539998a1ea4868100ba87004198546e476078065e1bc8ad81e86a10c8007e54a921a041a81a783e072806c886067f9613067a74a921a0430610634a500dc96104ab4fb0007a06706ee81aef7255c321d0e016a206bf81a403b6610106106f901bf3062 (cond (Nat.blt j 17) 0x1061f55c41aa906ca41ce706bac0372a18106ad03b6a1e010da8748041ba00abfeda90905d85be5a8dedc19770edb7480721b64ac14fb3b227d0b7543804dd9db01abe0bc063a073606ba778067baa1be4ec1edaf93b07b7ea1e810ed754805d768ca81001ce02a64ed3218e81004e54dbb6fe62c10edba5805f881bbc0e0fed9329041bab1262818eb00dba81051aaea364ec106106ac43b69960118029d500154a832a0402e9d0c10679c03ae9d0132e14012e52b06e8dee41bb30fe00dc9630418e245d0ccb019e4066e9eed8f93b040072c018aaa63d92b042d0c8601b4c763a06d3298e810d543e47cc76d92b041b29013813f82cc1a206aeca6d92b04006f8c48d806ba81ca206de0037218c14ff0ba521804019504414bf06aa41af706ecc036195017aa06e9003fb6141062cc192170d981c018ff0f60eba5480418f01f5fe862090402188141063a018e272606bf802a195010ba86480436a1920100a864406e9fa1ac10086301043bd0abb6be62c10ba754807fb60c241067ac3b6952014aca5d832a053bcda01f81acd95d2a14e815a274a863a0418f5066942dd4c601237061c818e80f9003b01b6177706dc42f01d42ec2d42e42e81c3806b9c1ae56eb0719c2d98bc1c692d9071d81c3f070f419250648c18ff063a402a58541fed96190402e5894100c9625041a6f4f1479 0x106cf8c341ae03801e4066afb5fe52c1ed8f94b06dbb5ce8173d842a048981a3b9843109042dd086010063100071d364ac10b76108053c81b34a76c93b05da90868106ad329364ac1006dc1c6e06eb128c1aea06e801d364276f40a206d88193eb74d93b0423b51e93fc063840071d41c741b506ba01bf40a95b006ad01b7e074d1095bc8280021d0cc1c84d93b04193a0098637041bad07106c8c1fd5bc18c2801b3d069a41a3f2403e58d410eda758069d364ec11419ae3a452406ec819a23f3062e82d50ca012819af0a764180418b20a64328057b41b7924e0610a1001c6b1ab06bf01abe06dd01d2a3fb6e807607875a832a041be907e5a506aa41ba50696e1fed942904037250c1065fd5959074e01d363ef0b74208057064f02d504201b5c864a04407a06ba91483ae996010a64218056f801a24fb0ed52080403720cc1a6d832a05d360ca81b5c832a041b6aba6d74b04036d48810eb52080429904201b5ed74a04192bed7f96b06d75d9281001aba2a19364ac106bb401d9080176a832a040070c41aa406ec01955b01a7006db1006ce81cf03e16ae062c15801c54b81ae206bf002a194810eb7548042dd50a013b407c00a7542055071baed87a04016b06fa003b6a54112a475feda869041d9fe81b3e06cb81aba062a04c01ce847e3b9741a62560005a01a7b06e9dc5630699c1b37))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x421cc8601739642a043ae5ce01b8c973a0725f50ac106ae81ab800ed6450403f591415a6eb9fd6b043faea2010018fd268071dc3b6e6201072d01b3806d801bb4077a01c7a0fe22757200dca83041c3b070ad9bee32a1e8122c077904e58f12d43add4e0177b7bb00eb874050cc1ab8b86e94b041a75070ec2001d21074809841de2008652404026188c100a86230419757ab86a642a0402190901076e419714780098647049f81d2b06df19901b6e06ad83d85dc1c7afeda93907fb6a52410f6062b2e9b64ac112c37c86a942a04186c32f00ba652042b81aa90edb65807b6be52c1a86f94b061b690a81b6da42a043d01b7606ff01ba40702c01d880812589c1b295bfcb6d94b04c882d90ca0175b643a06d7690a810edb538054ed90a813e74b04f506bc43618ca0126b001b7b76da42a041c280e2070e8036a1d0100dca7304032a1c0106c8c037210c14730edb75805d7690a81b7d842a04d843b5d4e010cb7208048e8d9419a36bb43323906b942d4c860106c92d7210e81002d5086010762ff3b00002dd0d010b732180402dd0c811710b7432804cfc8e82d8c86010a63218048ceddb20ec1c6d743a0402d90d81b6c743a059d88c01b003699141ebaf98b0690f64ac10feb65806db290e8114707fb6ed84a041b62843d92b05daa10e8101a8419ad068e7e50c424120928b4fc (cond (Nat.blt j 20) 0x55bf7250c2417a5000372594106fcc1dae00197a076a0a072a81e64072e94c81e684bb6ee071d81cf407f074901c6406f881bba5f206fe01b3e06c981a2a06789ac83aea1e0153553356a7e30699f7194ca4106cd01b32630b96dc4b0765bf12c106ff9b91b89bc03fae9e015a2ebfd98a0616e50a810eb8538040065c4af01d7f065941ceb076074a41bad078f41a79069ac197727c4123dca41827064a41e3752d4d4448065a5a95895e0670697a106c241b47071a57a64f190a8107300dc645041b2b7b706cebfdc9a07f7195241dc6f54b041c7206cd80075e4193f2b606994c078c42a5c8601065c08722069c8906488a078d81820319f8d5fe5c180189de8194025cc841068ac9c14941961181c69c65dc4b07fb595241717b60e590a813c02a60c01001d6e064e01d722af065a81e30009764305bec1a6b00976030418fa0a97428041a3b0097613041e267f60b87218059cc3a1c86015f22d459db9968026184c1077fd3e4193553f6250639c0150c941dc54329041b2706c95bb725f552c161183a942a043aea0e010eda838056f6a3590a81ed6f54b0400789863e646e00643130771950e41070e1bb018ee0874318077194c24173e001b6306cf41c2fc65d43b0771950241070d418e7001ae8774064c81d22077e0010c84810b83218040190c941b8c643a05ce003719041 0x1077f41ca707afc18ab12406ee44801a73073bc3fc1ebb079f01bfb06b8d75475ae06ed4f00d9845059c8007af418a9126641bb300ed925055f01c6e001dfa07aec3ed49c1eb70629c1ee806bc418f5063a41873dc94109041bb0395e81c32071b19b81b6c072a9600ce0186f5a773f072856a038c181fd56f818715b400a8532048075e99b019ea06799b901826653d21b041ba106cfc62725bb4ac172472c2355b4630ec9fd4b043b294e01a5c942a040301c9c8050c0070a41b1c9c19e357b06df41b7b624c96fd4b06ebb26281ebfc98a041b80077accb01ab10f206e9c1ead00c964505be9c888ad5ec6f81862062893ec1ba206df9676056c074901c3e06cf88071f01c787621e175a842a054ea10a810ba7538043b694e010eba5380697610a811ba164014f83900077981de23230ae07a981a13e43a41b7e008432504025d91c106df801d0c94107a842b41cb14ec71a06fc41bf90709c1d31004321004294c86015a412200a543405ee801d50d817e3b5c643a044837250ca410094325050e4c86812687c03721041736734b86c94b053981b6d06dac1b6906fd41cef06cb4036591c172ac86d94b044cc0324c941070981c3ab5c863a041c3706c97b23e52c1863d92b0403fb2d014390feba5806ddb24ec11a2073b81c6676a842a06ea3a52c1070f14942ac0101db42003255141)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x15af832a90b056a56e4075b863a052e18cd9dcee81b385a900eb01ca506aec1a3d6e1073f61aa48681068981da037273a06af81e77078b1ed0cb41a62069e01b66064f9394c0ecb658043b2d4e010ecb548056fd4ee18681076811fd5b85c4f5a52721ffcb6d93b045e06cd2dd3c52ad52e18e814b30b86438056c00079881cf4068e8b16506ae1eb01dba62b0eca878045b002ea1c81074c81cb46aa5e20ecb878057fd98d9eff6508241fd9643907f6590a41561533fd943290418393be5ab0b86318054f0006eb41bab6a36755f900de458c1d9e56906e88036484c1001e37078d8ddda901a2a13906ab01d2813807bd01ef813c063900261894107ad002194981077b81ab06a80682818ac5e55e420037251c106f941875b86c42b05dd84071b1aa01a2cfed9829041a35069d59ed2e5b541c350a8532805fc8007bc418bd76f767c86d42b0598c1bbc001e2d1344b25b652c16a2764071980078b01e2b36c67f0779c0372a04122100edba70403b6e801077880372e041069fc1ee9062d44b81be312d079a01ea606eac4a54d41ee553806f841bbf066addfcc0755a967dbaed98a041c6e07183fb64c24106de5d95b5b61650b753280418c18a27018227f607ba81bfc06fc86d81c2c1af0a7432806e9f652c1072f02e9c8601a76d94b069f60ca814a7235864d93b041ca4001dfe 0x1073981a687f6077881e26069801aa406bf01ba8079b01ce8074f802a189416744e4074067fc1ac607bd17e5af52d19c93c550690735f8628cb8d92b05de94ee086810cb5438046fed5364ac100f9c1ce0069f81de0074e06c4fe81d3206bd81d3e060d01948fcd20453200a8633054c109909ddae10e81428429001ea43e4072f41a7b076f46b88f01b069cfdd35bf07ba01b6b0cb7438041a3e7ec077f01a3606bc81d3a5c61e206fd94917f52ac9f93a3fb698a417edf69928143900f801db9072e41a77074c41a01d2b1aa060b5e238187068ec1d7106bbc1b7b07bd54954a93b9d6ea128152a4e41c1955d56817b803be074a41db7072dc1a39075bc1a7506bb41b79065c53e1206466428706a94182b4ec6f37002190dc1074b82ea10e011a60644e1234572cb8d94b057a82e10860157b842a90b040069841e781d6cc1db1072c41a6f06b9c1b73078dc1cb3065a41f3312407bcc1ee00c1d296604b00606a94a05be4bd0ca8538054065c978c0079d8ed81caf068c41d7b07cd455af076bc1e3706bc5bac1a6f06506c9dafda9c1e40068f8ed41cae068c01d3c065981f3012107bc036ea0647626be67d0ecb748059f92fc0079cc1cac068b81d3a066f81dac00b865405eec1d6306b841b6d065953b01d235e44aa0659d4b92f4562c5b45b5001a2c074e01ae006db13f002a18d41) (cond (Nat.blt j 24) 0x132c068d0036a194162e53ac7da85a04d076d2e0f64ac174cb83a040430fed9209041c62841920b0419e5628001b38074981aa8076d01a3812f6fe4ca581eae060d8ebc1df207eb1cf01eac074a01d607362e40ae6ac07a2e86f02c1e2806aa8e0ac25bbd8a402150841068ac1bb70639772a10a416256f5d963209042ea1060174ba83a05060c8281dca8329040079d01cfe06a80182e2c218c8601074dc1ea53a672d0a56a37332bb2bf07100ba74204c6e6077f81aa0102881daa07a881cfe00cb977041cff6ac7f76eadc9632905bad88400769c1a2b076c41df50799dbeffb258a41fd9620907f658ca417f0062c97f418b66a36775f9620da85329057f803fb101cf406ba15b41e34069b81e7c069d8182437d3f6dcb863906e1b64ec107a2e472200fe01cf106b955a81a73060841d7f06c9c1e77073cc1df10758ca0065433041b2221cb01d6867f53b0760b864180445610665f51a25f0cb8d93b057fcb83f64c82416fd6ef67300fcc1cec069b9ff01dec079c81cee11ca01d6467b07206eb93ac506bf94b81d7a067f81da4077a01e2c0699819d606f67907a0edb548058bad4f64ac17a07aa5392af5f44fc66b001eaf3f0081ce9069ac1de50c1d7707f06b95df5be54e9ae1d06dadae93ec007ab81eaf781ce8069a81de40098627057a4272306ba41ab56746403ed074e01de6 0x1079c518dfac18d2bc2941eb506bbc1efd06294ff91dc1b3306eac1b81ae1114813d0308643180589d418047a06c06afc32dd4201072b01d7206bd018a206ca9eb97a01fa607ac81aec07be8fed1d01e6e460060b0289ac1606ea10ea4868110193575ba43a07fb650e41062a40475072a01a300676fb6a4066b99831920b04bb1a640473201d6c070b81b247a8077901aee079a10e9f881e6000a8627041aa507b6a907ba41eab06b941ef3061ecfd11b418250cb8518041ba000842160440620728c1ab90688e12a4868157375ca84a04046d081d81d6606ba01e624346a406bf9e8944a007a981ae007bb818763ef46806df19301a682169d2c42bc007cb51b01d6507a941abf07bb41ae7061d4fb919c1e614337ff0756a3255d41e3107fad9941aef4c2a550e010098547059dc1d50c2016776ef06688b86e1b652c1538642a041fe87387034832e10e015c1a6b480465074f81e7e06ae01ee606b80186e3e7460078e90b1fe032e14e017b306dcee3659281b84d92b054071d590e482c1067f02e990e0166f64a920a04c6190281431920b0432e0c601b8d943a04043a0605c18c1d3306c9d6b01e7306ab41ebb06ad418633bc435078bc1bf506d955d4e06bad084c95dbdea5fb5fcd9c41dab66c5632f807ce01be5008543306152a4ec1722b84d93b050e832e106014611ee1b64ac1))))) (cond (Nat.blt j 37) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x1005321604283877a22013000b874205d841df506d942a41e01eb707d841dbd77bdca852905dac18b6dca854905ae7f594ca410e167800fd96505eec84ae3b25681dc9542905eb4283d0749ce3c007ca970e4076d01f3c06cd818e443d6df904f1df8283007ad81b387721f86a473a077b81b3e0a20710e1079b01eb007ce81db60ba076e146b20086430042190c2017c19a00fe1f073f6e8d9431090501377710ae35ed43fae1e012002590841dc964290765908241077ad6fec9429042ea0c601a8c943a0401c1aaa3190a81073e9ac7b1bf52c1b8ec65a04013000fd9450421908601073d4007bc1e902ac4b4187c0636ab001ef7076842c41f2906c8c18b142a21ec44a5dac1ea306c95c9c1dbb06f4bb079f429c1da5d9643290418f46b56b306ab1bec2a83b1e8aa3259281125001d7e0ae07c981b20062b909c57ae12676807a801b227b433c360724076e01b2806c6c1e7a07c901da06e60eb00d9545059e818f167bcb8d95b0428266b167e7740ea06aa36a150a410e76a907806a94485ab9df429404a10684b40aa075e81eba06bd01f2206bf018aa42347c079982820079d81fe806ce01bb0070f10b11a018247f0060d1ae19e9e58f06c181b41801a7c06a916ed8814953e446819687276b0008532105a06f530065318420a0405bc66353a942a04193a723011f11075d41af7 (cond (Nat.blt j 27) 0x432e08601b8da32a0428ac6f7374076f032e0ca0176306e9c1ff6076d41b65076c4197dfed940904f9530bc0e93f15e9077a99aa99364ec10ba64280569428a27f2001df9072ed906cdc1bed6e786ba32a041db0065e004fe077dc1b7907b8c287d07bcd077d0609d39418ad5f10649c32a1ca01075817ec1e6c072e1606cd028a407cd81b70070c01fe92e906ed01bea73407bd868db90b9c6941dae076a8dd4010c84c10043211041974a86d93b045800350c9013b4160ed4f93b04eea1368ca81b5da32a06db68ca81b7da32a0403b6100112207af8bcb2dba12c154ba32a042d90c6017e16345fe013bc1de806da818f816e078f81caa201b2607dc11c41bbc06d905c0507888183e72616407af01ee817607e6b672912506c881d7c3aa00b821204ec03b2c8601cbda32a040077901b6607ac0286a07db018f446d06d805b01ee016a07cc83b418be6e47e6078e81f661028726bd06ee365bd0ec16f3076a41d7b068fdb9dac7fb250e416e507b887d01a2a6b116c6bf064d8286c7ba001f69077841b63063c51a81ead0a19c1ebd7f70f10af068077edfc4dfc5a5d9ce8deadac41ee306d94190e06badbbc416707cbdf8c3a818bb6e16e3a85d42b0616a592816c007cd01dbe0ee07d981b60063b919c195fb8599ea01ee006d88b06ba1bb03901de21ff079db7194c64107aa42863 0x6a318ca81a8c932a05fa81e2c077b9ac003f64d41ec6fd3b04e061901e7e0b14a0dc963090772590e41075f00190c0c1066c4025909817330fb060d0b9c1aa40b773f765dca853904007ec028200a09028215612c1e3a06ef0196a07a0a3a1ccc025d8dc1077e42a1cca0107c9028be07cd05c81fbe078e84f81fe607f806b81f3807aa1ce0287d7e707f07ac018741ee070981bee068c81d34066f819ba061a01de4077981e22077c1ef9cb8183a0719802a150810eca548043079d08c325bf4ec127d23003b27f4ec10609e9724ca81064a02e948201014dc1e30073c81c01b6e0a2f81f7006ea81bb207cb01c6a0a08cc8c196006fb81c2407a981a5ed818604fe062981f240e606da8b76e681f301bda86d42b072e350ac16fc2ff1bd3f006807788eb5b0ed4218043b6c86013f43f5179edfa84a04036d084186da32a05c1771780cb4208041efacbd864a04c819c9f014b41e26073a01e7c06ea01f227deb018364f4061f01efa0bc06d801ef20a2b01f6606e801fae064d92bd4a018e072606606fe81e7863620e06ca199c6b8d932a041a6ded9f43b047981dea06a802dae3650a810e306db5fec2856b992a4ca81001fe7528078841ba307bf5a7a7060c53bc18b707d841b7b07ea419314aa523062ed8c41e77079cc906c9c32d5060106c899841ce206006cf8187607bd02d81b3a)) (cond (Nat.blt j 29) 0x403f58d41063a81e3636306ab8d883ae5d201001c3e06ff81fb6363071e003258cc107df41f6d066c418829277f97a1061a82066a41aaf341e330169c1c76066c01f2e0a4e4b9089c18b406290b87724c4241443c01e691c3e81af9b85ed4b04ca40250c4c108543180405a20a49c03fb4cc107ef85681eb806bc81c70066a8407bc8af888418ae061f819f2303addf9da01e64ed4fd3b05df01f7906b86e1bb52c17676ddd419ec0a4881870001c2706ae428f72ea2eb0a380606aec1de57ed07ad4292306bbc18cc07eec3b64ca01588dc4071981aa6068a81e280798ae5b70ec176b07ae4197f0729419ef2bd85b932a04af4c001c2306ad428f32e62e70a2f0021cc90106ad81de07e807ac028fe06ba9e1c1fb623307f801c68066887e01ff007db83b24ca01079b403724d41c96d43b041e21078e41a7d181eb3065e4adc9abae7f4ec107af8686b932a041ab507dbc1c3173c41da819e10a3dc1865001fba0a3e01ae407188197c1f207fa81f68070e819ea067c81dfe078d81a7c069eaa170cac1b85c32b05d801974071e1db43ae152012632642b1001fbe56f16e07fc01fee079a01e6c079a81bea2a907d901f3407bd819780a3b93c42a028f60a3d0014c8441760601fe539e941831dcb861905cd94d1dd828e207da00218c4010a1b81875077f41be90bb7eb2a90608f2a350ec1 (cond (Nat.blt j 30) 0x40072881cae071b828263b306cd029723650a0d81f3007cb163829a00a5f81e7eb97d32b04906d9dfa8186936f370072cc1c7333d0729419610964218041ee8c64d32b0419bfb87c64b071974cac106306ce41941ac19f25f4cac106480eacceff7194e41dc6f53b041fae07ab00071e41b2b0a5a4cf0cf41b2d072fc1fe507ed419f9b96d32b0725b4cac10a5b4183f0b007cac1ee3063ec183d06b841cb706bcc1a7b32b067c41e79079dc1eb3067bccbc1a61d96fc3b05ef018af07332f073d81f8006c9c1fef06f844096321805cd41cba067d02ea1c601246001c7206c9029623350a49070a83218040258c841281af83402a18d01001cbc072d8ae06001c6d5e4070e41ff106bfc293d3300a3fc0260c84106c8018cf73506ee01a3414287c07ef81fac07df002a1c48100863210429607a40eba71804182f061981cb9001bb4141cae00963230419e71bb0fa871806a1bf4ec1001c6406bd8293432732836b069e81bb072d069c002a58d01061800254c8c100a953404197b2f60648c18fd0edba88043aa1c6010718c0070f81c6a07fc9906e781eec070a81fe236f06bc0292e3210a4f0293a50d7a70b96318041b23071bc1c2f06094caccb01a2107a94be41c61065f418fd0629771950a410688821d08601749632a043b25d2010ed9748065f18ca8197d632a0419c03718d41 0x107be402e58d41069a1ef41ef60a7a01c220a78803258d41068e418b206eeee1b24ec10a0e81c32075d81a6a072881e2007bbaa1b4cac12e87a44fbb5e864a054851994901db4523002076d40073981cf263d06de029b63a90a5e133829e40a788b68182f06eb01cf8072e01cb63a2062b8ed0ed41aaa0a1b01f2e36f064b81cea0689819ba06698fdc29c18f43f500dc651042a828a9065a4197706aad7f01cef00fed65057dbfb594e4100ed655042a019286f306df8286207fdbfb54c241c97e32b05a07bc81ab427eed6f53b05ca8d632a043b6a1201003944241b6e0a6b01b70074881ff8068f029b20629018a3068a830648803fb250106cdc1f6107af41aa7001d200a0982872063f81901eb8001cb9630181b6b0a6a4df0df4283306db5e881c253e0073f41cfb06bbc283f07c84d881a0199de94d8c8681073f81d24074801d220053210042823068dcdbc02e1c481061f41903b6dc6012e6067957cc00a3b81b680728028384c30097633044774062002ec1cf8fec9639041fed067fc29a7061e00072c029ac0a6b81b620a680dccffec97290429610c96318041b74829631a05fdbfb25924100ec965041873379071f41c7936733fb190a41072b81ef23418b8067a81c003b19541fec6539041bc282807ef2e325d281fec5309041eb826406aa3b1bd4ec184a932a042c83b2a1201))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1567071b829e606180ce41b3a07d901f2e341e740a0a81cbe062981fb017b4f6061ec1eb007cb0e067f81db206a98644c4d5e86f93b041fa37e357f0fe8748055864e93b041fbf072aedf219281072c12945a94ed4d138c6800704a99e029ff541f2d581a7d7f207cac29fd070dc29f75c1a6f063a01bf1602871071a41dad06a841f25078feddb18ec1072902878072b8307fa1853853253a53907fa9db68ca810029346449d9d429fc481f2a4c1a7a7ef07ca029fa070d029f4501a6c063941bee54286e07c893942922069c01f7432e53e474069914fc1c660a6f8183833106cc81f3c0a0881cb607c98187e07ea05cd3b95d4187307aa13901f2c068c82926076a8296506798036ea0c1561066a4bf94a948c1f7b17a56207fb41aad5290a74318055a12f92f56913a429795a35b1062e400a4c561246720a7e4f07c9d0069ddfb01f250a7dc1c310a7c51069a418e206fad20a1ac1a6107bfd38828ff069b41f7132b53b53c0718c29bb060d4cb81b2f07ce41f23c86d93b0429b507ad01e6807ff81cb2061e81fa416f4ea4e007ca01f2000e96350429d8ca010d76318042dd8c601ba7d96b053db2df65ac1cb7e96b06ddb252c132807dc003b2c9817afb5c632a0403ad4901071dc1c7d081fb707ecd4ccbc13f12f52dd5d0c9c1dbb53b46d07ead388ca00243dc86650a7b0ca58c681 (cond (Nat.blt j 33) 0x4bdd5b55c81fb70a08c1ce700dca3305a1b91a000da32206d728ca810a2baddb612c100ed860054c9fc819c00a5a41b84f1aa82a3106707cfc1a01aaf060901f3d0a8bc1c690a8a41a41aa1063e81c2306a0a28c1a7907cdd3e8293706a941fa93635735740a5d91d93e41f6107ce5b0a4e41f3b062cc1a670a4ec1ffb07fdd5dc19bf066ed5814841fb13bc4fb3bd3340c28ad0a08c1e7d594fc1cb957fb6d832a0400a59c4e81b1aa02a2f06507cec19c1a7707cd53e0293507cf41981aad060881aa307e9cd855c55c82a2d071e429f1061ac1a7f36406d941f6f07ce41c670a89c18f80708580a7b01eeb073a418b107eec6993dc1f3f74da0d9d6d9fbcda41dfd57d4af07fb5490da800a5981ada9c4e42a2e06407cf01941aac060841f3a0a8b01c660a8981981a7e063dc1c200670a2801f344f70a4d01aa207e98d815c12981a76571071e029f0061a8d8c1b6407db81f385c1e7e0a0d01ce8062c01fba1a55205a7062941eba4f607cf81a64076f01ab000c6324069718ca810a7d03fb296010fec2180428b81c1f2800d83220403f60d41ed8fd3b041fe30fd8748072fb61e81064b58072bc1cb516f5605391a507fbd3a0a4aa0a1fc658d81f94006112f67d0a891a07cc9b06a89fdc1f300a8881c3c0a7f1c069d018ed06fd9d0a1d81f2a4ed0a4a81a7807df0cd95991f01a6c 0x428e75f3063ec196807094237006ce418e3063e00070e018ac3e1dc942090400a6a57c019b00a68028be62207c80193d0a0e82962235066ec1b360638019b9063d72e150a410728d0b006e707fe81aa45bb57c06b881ab60eba508041fe500a7502056901d2a2b7005060b81dbb07ee41b7f7243eb062ecee800a68802618cc10a4ec1e3dcb86329041e3e37b0a0a81fb64232e13f406ac000a40a5fc5c9b802a670a9941cb1071fc1f7107dd41f7307db41f41df50a8fc18e907e07f53052f06ba4297106b941abb06abc1ab70a5b41f77060e81fbf5e0064c0de41eb7070e56a41c16a82827381a3b269720ca8107fa003b29401195e4794282f0a0b56ac19f3ecaf98b054d01fe40eca7580558329f65ac1562073b028be00eba5604198016b07d0a5e1ae42a6007652807dc01c780a8e01f6c07806ac0192907da81ab407ee02a3e070c81a4282007d987ec8f93b05d720ca8107f8829fb07be949c2964072a01dec06b801ff85e45745790a0901ceec7da32a055dc3b1c8601ecfa87a0400771656b30a8e81c01f6807106ae0182d07d981c81aae07ec8db01f64071c82a3206aa819230a8e01ca40a7f0187636f06dc01f7a070b89f41c2c0730a2b01f605230a5815f12c81eaa0a180fb41de806af01ff4073d01e72358a3b5be4ec126a1b24ec11b85723390dca878055ac18e5573)) (cond (Nat.blt j 35) 0x5aac1b296630c0077901c07841ee832c07690293c4e9281de20a3e02aae0a79829240a280292a066a5b959883b29d2010d084cc01b2906c941b27065f909c1e71baec87a041a620c28aa5f4001de10a1f429a50768429394e61d19828bf26906bd41ee50a3d42aab0a78c29210a49d8c0a06ca41afb06bcffb218a41fdc962904ca8d065e41be10ec8748043ae1d20107997aff722810029e60670a3bc2aa50a6f428650a3ec28b10a2e4292162d0a5a41ffb068cd1881e6b078fc1e23077bc1af307bdc19750a4a419ac067dd1901ea9079e41a6d0668819ed064a594f086c1074c0197f6370fea748043ae9d201eafdc9a041b2507cb6e5b70ac10029e06270679c29b70a3d58e41f37072ec28710a5e428b30a3ec286946460ebae17712c1062d41f7001f0a6d428f3065c828b106484286f0a5dd0e019a443c06b9d8dc1f350a39c2a7d0a2a43fae920143e06b90196c00a7534041c330a731080418eb072d018b1a4b873a04998290c420106d981d240a754380401a960282a0ba32180428670a5bc28f10a0b4282b06b941aed06e943b802e94d01d963109041e3753a321a04014c40813ac065f50941ca543407c9c283bb86c92b0400a6c08cc29a70a3958a41f27064ec28a35f7066dc5072ac3b214e01c85d64b07f590ca414a3063901f382390628c00a6b0d0a68c28e1065801972 (cond (Nat.blt j 36) 0x41c2675a863a041aa55745e00a1dd1ffb23e5ac162e0a788273607c37342907e4a2067e92c41d220a2e01fa407f01db828a10a83600ba7508041db2001e211fe76c0a86318041de00a5e149419828bc0a79029340aba82a220a58028fe07c90aa5a1d19019ba00a7532041cc1ead072841ebf06edc1a7f0a1c450a2841b3906af4ae1194296d43f42406a84192057173106c841eb90ec753806d71d9281fec76290403fa2b207ef418fc001dfa0a60a8941dba66c068b00150c48135ddc29710a2d429bd4fe7d1f828f72a106cb5cfc1efd077dc29fb0a4e4293f0a7f41b2b1829f93666d9f5ba8195a43707dec3ae9ce014a4073f8b437741d41d372150a4100fd9360528c1e2806f801a3200fd435042ae3432064d800a7fc7c429280aaf828ae0a2c029f85f006cd81b38066bc02dd4d010fb753804283807a801e7c063bc19b00a1bafd98a043b2996010eca7380402a1cc81073901cf263607da800a7e01ded1ea0a4842ab727607bc429654f24c28a90a6c429ef0a4b428eb0a4cd8fc193b531640b04010c40c107ca58f019aacb86209041ef807ce029380086401041b2b065e81aa707bd41ea942d3f77e375a864a05fec1f2c001de71e407bac1da70a4fd3b0d0a7a429270a28428bd0a3941e3d074f5953e4ec154a863a041aa707408193307c8c19a40a4cc1b2706a8c1975429 0x100fed93041efc06bb828bc0a3801ef86a25b8070f07c99a9a9c1d6c07581d69086810ad881fed07f9c1fe9ca6e92b05883fb644241072af20fa4ac175a821a0450763108042d8c420107cc57a57f01a7c5ba5e7b7eda4a0400ad9029210a5e42b2f068801ef306b9428b70a4b4293b0a58e98f646c1863d91b05aa2d7298e810a3c82d0c82017620b53108041fe8076d81961a64d82b059a832990e0107707cc8023a0e907cb56b01f610a2e41b7f06ddc2dc1a33074ec1fb91429216b6a76c94b043b41f6c07ac8186f0a2c02e9502017b9c64d92b04907cb92ac00a9908d839428b506dec1f3d0b3068bc1d3707ed428b907ee41f295a806dcd8d6e9f64ec106bd81bbc0a90a69829d08601b76c92b0428f62028ac06ae00329d4015fd4b36a406eefaff71e81a54c93b06972192815fbfdc642905ebdd7190e8107c9000bb0a4956fd9d6d71d0e81b5c763a041ef700763170419765e1075b82a7b002a36078ac2dc1deb0a68d4c01c52c01e290a39c29ef0a8b4296b0a4a4297167d37330b067c860a8acde01b4dd819ea06c469070ac19fc0669429d4c6014b3cb85329041cad0aa06cecb812d41be1065ac19a0070b48943b21520106ddc853290400789888c2c9dc461cdb81de60a5f94ac1b028e20a7a8293a0abc02a280a598296c0a2981b6c06d801b680a1c019e16a507ad01ef6)))) (cond (Nat.blt j 43) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x106fd829a00a6a9cbd3d02c819b106db93d93a41f6a143bc70f107f066a83b41e2600ab06f9fe829bd0ade41bf1069a81f3d0a5ac1b2f0a484297707cec1b2b0a7d41f3906fd4032e1d810a3e12c9b897e01be86e3074c02ae10a49829320a5f829a80a7a8186f52b52c4b30607e06e4671201bb600dc933059c455276bf07106e7ae4f10af066b81e2306dadab53c81f670669c29d90e017e4a5d864a0402190d4101fd01bef0a3cc2abc0a484292d00dc86105ac9f8029800ca753804329d460107ea41da306607ffd3fc1871002aaf0a8f8a85fbc2aa60a79029b80adb81be6068fc1f320a5801bbe07cc01b205215224a97b65970a7a91e43fadd60106c8c28f507cb42a6706fa428ed4a76b76b806190032e58c10aae42ab50a3e8292267e6bb0a5e029a00aa981be606ea028e806ab1dec50b5101f9c81c842c01a670668c197f077e01da6075e1ab41ffc07ff9707d8a99364ac1b5ca64a057c801ad0aaa82aab7ea0aa8429bf7b106e943b69ce010a4e81c6c0a83108042a4c4201399e1ad429b000865360402614cc10085317040254c5c1201a6e067f03c9458c42810095103041e2a00b5315041d7b2cec802dd4d8107fbaea364ac1065c01d6973a821a0473800a9f1ef03f49b82a750a9cc29b17a306dddda9c902aba0a4b429a50acec1a2c073cd8d2ea3652c106de003fb6541 (cond (Nat.blt j 39) 0x1002b213f7002afe17e002afe079002b2000976230401ff065e001fe066b400abf16bc01fc00932030400aa9c5dc18362e80a7e42bb5070b41aa6075b41f7f07dd41c310a4d54070fc29770a5ac2af106ea54bc1aee76407fbc1e31077a41fab07d842b12f828710a1ad8f41869078f4e11bb5d8c2869069af21364ac10a4f18ead72a1281061e001742e50aa901833441c3c0abb81ba606bac1e2e0a5a01de60a1a0b4b20a7d82bb2070a81aa3075a81f7c4bb078e9d841f3e05431080418650e6079f4282f0a1b54ac1feb0a8070b42afa6ed241a6c863a91b0428640a1892e8318c42015b306ce41b2b0a0e403190d010fec6580418a406af6a1bb4ac1c6ea84a07213b4ac1061bd8c000a9ec5ac182a0ab9c8070cdb94293f4271c2ae506df548c1ae20be072fc1e25076f41e6f06990283f4b33fc0a0eea1b24ac10a0c81b324a800ca87404032a1481963ed2b041b210fec85804293406ad14002a751652b60a79c2ba306fec1a74074ec1f6706ffcc0a4f4032a58c10a5d01b38102ba6005421307725086414ff4f6067dc00a9bcac829e30adfc1bf7069c01f630a5c41b350a49c29fb0863108041bfa0a3f930a4e82934182a803ee4dc1101fe707edc014c400107306aa14b01db06bc0a0c828300a0b849c3881cf600fba340402ad0a5a829be0ade81bf2069ac1f3a13f0a7d81bea 0x10abb02ca8441b79079801d9e881d240a8a03d02a767bf1200772b91320abe81cdde8286c0a9e81c3e0a8c02a780a1a02ed788a728073e1fcc2bf10a8dad4f24ac100b75320451a41a00aa80183526cb5ca73a05798287b0a0c49aa9cf64ac1067b5cb02d43e02af193a4ac17a00610a2b402646210098d8f803b32627290019207e900ec41b340018feedaf96b040063f018eb0018fbed6fd5b0403ab073c00063e1b940063ddcd403a82ae00e9eddb212c100e949ec03a4b7ca54a0403a2060d003a106d9c03a0cb7d93b04037eb7c863a04037cb7ca53a04037ab7c953a040378b7c853a040376b7c643a0402a6c93d92b040372b74c92b0401ff06af40062f4187d0018bcfeda64904036cdcb7649040062e1ff80062dc187e0018b6061840062d418700018b472c009dc18b377e009dbfb24ca410018b076d0018af4a10018ae060840062b7fb508241009bf724c82410018a9fed61090400629c28b0001f3b660001f3a0eb984804007cb02a5d0e01001f2a0ea971804007ca02a5cc601001f265e9006f4ad401bc6a5006ed8a801ba6a7006e59f001b806bf401b776e006d8210c8601006d01b3d006cc1a36006c818a40018700b700c841dc00aaf4032e59c1002abb0a0002abc00ca9670400aae819c00aca1dbc00619c03fb50c1001eee00a974404007bb002a5d081002b245b4)) (cond (Nat.blt j 41) 0x10c1be70fb7518049a85e819a506eb828f42201fe0aab01aaa06bb4507cf09ac1be35e35ba06bc41c360698019b10d6e04060852d41822076a018f17fb07d9800acac2a6d06dd978c2d0296b0a9bc296f0a5d43c81d630a9edfc5fd43bc2c260718d6c49074cc2a350abf42cb906206ea81e710a28c287d0b0a81d350aafc2ae907cd41ee1078c5edd7d02aab06f897896e41f61070d419b006fa43fb2d201c86ed2b044b83da8631905999ff86b418ed73d07d8828ac7f701e0aaec695518c4281b6c843a042dd502010a2a0283e73a0e3120065dc00abd42cb1681ba20a1cc28750ea0b0881d210a9a42b230fd0aa8c2a7f0718dfa04a440a9957b01b6e7af6650eba5180598c029d448107f07b8c1db50a5842e09b800fa0a9f1f944983c82aa0073f82af20b2b9706dfc286e074a83842a2e5e841fe41f5ff05a05b030a5882841ee207de029d44201002a660abc02cac541b7d079901e9e981d280a8b03e02a7a7e312407b2bd1360abf81dc2f828700a9f81c620a8d0286c0bf5e639cb01cfc7f70afd42a3a14218710b1aa0a4f01be507b8000f70a9e5f8848c3bc2aef0b2ad406df0286f0a9f41c610a8cc2aa90ac9c1d270be073ec2a650aac42abb0b51a20a2c57cc1ae20b18589478c287b071fd89989c2b2f0718c18270609479418e273307cde95364ac106ae800a98c037248c1 (cond (Nat.blt j 42) 0x1075942a69122075cc2aef0abe42b3b64d0b407494b1c2cf40a694297d0a59c406bf01f6b060a430aadd8801b17c82ae70a9c42a6d738421a044d54139678060c06fc18ff76f07dd028be060a40120075c570ace4b0b20748c9081afa07da41c050a5ec2aa10b6171075842a630acac2ce706ee028a70b0e1ff81ba21a00aadc5e81ef32ac061948b80281bc3fc1d70582b380b107488810297a0a9f0297c0aca82ce606edc28a60b0dc8a8293016b06fc81f6207bb81e3e7e4081ba10c2ab817a77b00906e0fe075bd50acdc2c01d211c30a5e41d610a9948a4292f16a06fc41f61060941ec2d01e428eb06407db44c82a690a9b42cf00a58c29a10aacd7f04d91003f42c35501d3e0a980806d075b82b360af0748060829782280a4b85a41bf007bb0186222b075802a6407d80182407a0aab02cc1e028ea0630a9f85b81d340aca02ce406ed428a40f75fe066060bc3e82c310b0b42a720a9e9fec1b7f17c001ef707bf41bef00b7514041af50073102045986914edc4281008a036a1ce011777f5002c26341d250ac842cbd06606eb828a10f60759c307bc41be90eb7518049b0182f0a3d97dc8801aac06bbc1ef6003d01d650a9f5fcdfdc2b2d0a9bc1b7807194b074d42a370b0901d230b3c02aff0b2ec1901bac079cc28a50a1fc1d370ee0a9c42ae10abac29770a5c4296d5e50b6 0x10ac9c2b310a6d43d01f350096203054b8025080c1070ac1ba374a831a041be1062cc1be30a3b81e3c0a2a89b558c4bc292807643180400b1941d641350b1b42942ab27fa061bc1841f3007c9029b2079d000acfc2cfb0a406fb028bd0abb41cad4c28bf1340b1b01d6b0aacce062c01e31184073bc20aabd8d8aa5fe5abcb6ae0a3ec3ac4901e210028cd062bc1e30482b3e0a6b83b41f2e164631920b041b490679028f9003ae9d601070c18c81f2b0a6ac00ace82cf607f06f9c28ba0aba01cac2418ab0a3f01d44802ae4060b5fa04bc2c67061942a7e0adc8e0759828b6075c84a42a76630078061841eae06ad418361bd6a60a8421804297b16277b0c2aef062918d828eb0a2841de1068f9df4499ee06adfc82990c6010a3f80075bc2a730758c2b370b3cc1f01be40a2cc4998b41d4183e0ab944e818610f9c83d92b041eaa06ac46e41e3e0aab02c82b6406ebc1ac4ac2c630ab8018290618428b6072a02a760a9e84b1dc84a02c3f0b0ec2aa0075902af8073998c429d8c6011f10a3c42cc2d42a5506010a85418044c42c740707ba0060abf8292806dc99a02962073882b720050acc42ced07606ef828b1126075dc1d3d0abf42c7f0b1f402a1cd0106af0e0628402a14c01072f41b6f6670ad9c293f07ecd8982b6f0be072fe9d764ac1664002b2d0b3a41c81bba07a8428b3))) (cond (Nat.blt j 46) (cond (Nat.blt j 44) 0x1da863290432e25ac748631a0419e006fec00ab981d680a7981baf07da800add42d310ba07088306fdc1bf816a0abcc2b370ae8c1868061a43f0490186b481bf60029360b3902b360b90a2f01bf70f4169076e86074881be3341e680add02d300708401d5098106fd42af10ae841bec10186b061a44841bf7062b829b3066f03b615201066e819ad85da63a042c400adf81be9081cfe06f9c1d6207eb01ba9002d02b6f0b4ac1bfc0a3ac1da713e0aaad9942b5eac1d7b061d828ef164076d42c7c0adf42ba70abf42af90738418620aca42ab3061e91419983d81d67064e818f42c186b1c18e00a4c48f440a2dc0150c8c10075431041bf006fbdfd029a50628019b606fc400600abd8183f382b7a0adb02d280b106fe428ec0abe8d6630f30759019371670b2941d780a3a01da413b0aaa19882a8187307b803d87bc4062f5d6a10e817ea2390a6b4767f174160076c418f07bc1bb13814292f070cc192375a431a047ddef000abcc183c2c2b770ada42d250ae06fd828e90abdca6600f0075841934076842aa5074dc28e7072dc4fdd0a6b418b80818e126326f002b42b2a0a2c01fb006fa81920004d01bb19843209049c419ed0a4b0292218cdc2bc00abbc18381c2b730ad942d210aa06fc828e50abcc663c0ec074f41930075c428e1075f44d02aa163b0a3061b03c0186f542caf641eb9 (cond (Nat.blt j 45) 0x106d1b000da960058136a190a4106eb0192a07aacc8c6981eb3d943209041abd0acb81c3732c120068fcea4297401c1a40fc062d01e61095b829690ab0aedc2d73071901f6b07aed584192806a8c00fb6c18b3079806ac1dfc068075901c251a30a5e82a82bb60b5c81c6307ca81dee0abc82b261602aa1b652c100da863041da606fe01c7d0a7e0192507ae169643209052065ac3d43f86071ec2d02839518320a06dfb61281160a83d92b04182653c008431204007f981f7e062a829fe002b230618d217a1a2077cdf074ec1bfc0a1077942ae90acac2cb20abdc3c82bad06295a803b04cc4ec2af138296f07a9c5cc3a002d50d011b6068b5fb9f9c0361d0412403729841c8da64a048e81a3e631a90b041eac06ba9bc81aad6f40f006cc0de440ef0ee0ace1db690e81431a90b041a2c07ef01a2d071b80285c81e43a82ba57fef943209041fba068ac1c6c004178077a4187b0e82018a0078b45c150e3125f9643290402a190c107a9401750abf81de6061e04b82fc3945061f41e2a0a4c81d02b6c063c5dd81b7327a069b2590c4241069b3e59082410da6438042f4017107788e074a81beb070076d02ab80e10ada15079c029601641018ed00653130429bf2e506efc1d69075b6d3214e810b90acd000acec2f828e106ff03e45b81dbf2c1d2706fa12079b41bfb06d0a4ec6141871 0x42a5082010a0d82c3807ac07fc1d34009742304025508c108742080402a5510107ab81e224ad076a01da00e87108046f9c65082810020b6f40061102de70964208041d9082010a3d0293e0a3f82bea1e80acb81bef37663907bb81c2b071a01bfa01e681f6d1ff07bd47881f710b6c418e6201b20382c2d0aff42be9079842a590a0196c642a042db50729c2a1d0a01302aa607cd994f10ac107ccc1e390aca41c7f1a80a9fc1e61074a1c982c7b00ec986041d226b23655a61cf070e9dc2a1710ac1074cc1c2b57c5a60165571f807bb86ec1f6a07d982c2e0b0c82c340b4cc7c428f600a76430428ef079845dc28eb0ac942b210b0942bf5078e41c7b0a3c42daf1a4c86ed4b0729bb52c13606ad00ca8570420a9f82a786ff24d001bba07ffc1e3746b46d0028a677001034032590c100cb64705bf80372514100dcb450449402c6fc1cf907cf001d484810a2c41c750b1f41c731eb07b846b81f3d07c941f23a53c42b041e2607891bd81ce56f3b85c42b05d9800adc9cfaa1b10ac1074842bf956a4a200506dddbd42a7833606b9c2af40a3900106c400c6cc0082cb1006cc2bbe0aea848c2d7a071ac1f320b20700631ab062ec1e68245070f1c0a9c88181bb1064bc1eb85641002a19141072976a10ca4107fc80182bc4802ba70aeec2d77071a01f2f060062e01e65070e42a6f)) (cond (Nat.blt j 48) (cond (Nat.blt j 47) 0x43b69c6014eb075b01d2613b077941dbd0a39c28770a1c47d81e31078dc1a3b7640edb418047d29f654e81a7d954a06d3654e81068f42e9d0e01068f428ae068ec00697c293f07bc41d750a5cc1f3922e0a8cc9b02dff0a3fc2c210a6e41faf0a1949a02a610a2f5f893c81a6007d8c1ef32829310a874380402a1d1010a87108041cf20a87318044d028a90a843180401d4400107f84286907cfc860e1ea1fa068d81db9076ece981a342b7a4b973a04283a3a1b4c983a05f9028fd00180293607ba01d6c593a41eea4ea0b0c02ca20a5a81f302257b907ce81a370a3d82b6c0a6c02d2428286007cf81fe00a79821d042017ff0a78542879801504041431520b041db3dc651090421cc4201060b9fd0286183a651a0418270b8310805ef01827dc974290400a5841f271fc35ec01f311f90a69c1f7d2361f00a1ec1bfe0c1d7f20182a0b5b01f331fe281fbb33f7194a41068a5ee47cd3a029ea007b8293f07c947e8b7ae07cbc7dc1a2c0a7fc8e02deb1f40a3ac2bed101dab1bc1760b1d41fed07edc2ab51fbc97d52b06d325ce810029a22311eb0a1d8293c07c887dc87ab07cb07d028e80acf81f7800eba84043aea12010b594282e07cb03ae106011f60843108051b01fb2dc9732907719482411e9067fc00a3842c750a5ec28270b3f41db1076ad2c12c428e500b296c0025908c1 0x1073fc1eba6380a2b81a751c40b6e5efbf6550a4126c077bdef98f02d397e5636771073e41ceda85c64b0400a2ac1e7dbaed65a05ea41c7e073d81c3e66e0a2a01cea07286e3b596816380a7ecc07284d225002c82cc3cc1ef607ae82be263907ce82c740a3e0fd81eb4069bc2ce2068982b24075841ce4073e428a8076f82dbb6a3632073f42c2e0afe81a732370669019a83e400c962304037188c10b2888dc03b58941079dc991e9325b486c1073c01c380a96108054ea586816660a1d08fc1ce2071e47f888254f586c1b8ed95a06ebb6568162e071cfaff72a81dca54290400a607d0a8a82a7e0a9c029f60a6c0297c0a4f0aa428a207fb01f2e0b3c02c3e0aec82e3c076c88f01ff00b4b8895e07a901eaa060e03ae1c6010a08c2e3d074bd60a5b41eab0750aecc1dfb22c079ac1d7b060fd2b42dea0a2a48437521a0428ae0b87438061ea50e8107fa82e1cc60100b873404c5d08281067001f6e263537101f7087a954a0499950e58ac1002db00a1e49e82e1d060100b87440428790b84108042e10c601270069c610e58ac184a953a041a3e22323b532960b06d329ce81417320a069cf58ac1001c029e007ed82a3a2730b89829260adf01e74060881fee0b8a01cfa079c81e6e068d42cba2260b3e07bc296607be01d7c07ee8297a07d808d41fbe0b0a0286c26f0a9a13893a81e70) (cond (Nat.blt j 49) 0x428e03e6072e4988012c0ec07cbc80618c2d3b0b2b41ef30afed9c81cfc441fbb2e80b3ec2c3306ab09c01e2f068fc2b3d0a4c522c2074d460b28c7b829a33f8004ac3ac1f2e1c186207ba82d7e0b2b01ef20afe99c41cfb401fba2af073dc2cfa075e4ff02c320b2d81d28dc6310904ec01da0b85c63b041eea5b4421067d418640748c3add0e013fc2343b10049c39c1f2a0c183e0b5e81eea0b2a01eee0afd99b41cf7301fb60b3d81a3a0ace0fe02ce60ba801d7b42906adc1fb807484fe8ffc1ee8075c109909c28bab4c873a0509c2a3d4243fa004943942ca607bb02bf466b073d4a07ed0aa41f280b1802cf40b0b01aa5269066d819ba07db02d6406fec1a380acd81d733f60b2c02ded00edba204036ea1c1281d2b2552a58e81181ea907a95ed81cf8074b81cfd07eccaa81d76073fc2a54c601073f77254ca41069d48ac8a76550ca41556663071e17dca53290400bd0fd07b902bec66307d904074942c7e073b4207eb0a842cec0b0901a7d26107c802ca8076fca941fae074a41ebc7b17ea0a9e1f8c9c41d737e2002f03f19881f636f64b523926c073c01d20002ec3ed9841f6207eb828ac6f54b4073bc9ac1cff002e82e43e81ee10afa59801f61077941efd0b0d42ce90b0841a7a23e066ac19af073ac1a2d0acac1d683eb0b1ec2ca50b78828ff074937190c6413fc6a9 0x400c45401d080c10036029a600312f5b90032c18e00031060b1004301f30003502f00081f2800448384010b4150a582c100407e900184941e310060bae80184907dc64209040182c2d00607ea0018c8801c1e40183cc01429b20040a7c400c2ae40020abc401360b2e81f3c344062df1950ca41061b0a2e00b09c2d610a8ccab43aa1d20142c079d800f61360b2dca10b803061a99f37190ca410749800f4142cb5200319514107cd82c22078e82abe0a8a829f6061a801d4c4012b6074ec1d3a0ad0aabf190c42410769c1ff007cb02a78004b43bc407ccc2c690b2ec2cff667426061900372d9410aff81e360b4e029f206198a901dfa4240a9f01e6e077c03faa1e0107ca509d0a02b33003b44b43b02cfc069801f3007bd02bfc3fe075ec2b3e67307dd01cfe077e09061902da007bb02430074d41d33077b81eee074dc28e24603e5061a0186b3ef421))))))

theorem ok : empty (outer blk 50 700 51 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 50 700 51 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v294 : CC8.value h 294 = h 1 2 6 := CC8.value_turn h 1 2 6
    have v837 : CC8.value h 837 = h 3 4 5 := CC8.value_turn h 3 4 5
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v294]
      cases h 5 6 9 <;> cases h 1 2 6 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v837]
      cases h 5 7 8 <;> cases h 3 4 5 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_case3Proof
