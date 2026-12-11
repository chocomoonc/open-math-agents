import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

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
  h 11 12 13 = true →
  h 6 9 11 = true →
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
  h 11 12 13 = true →
  ¬ (h 6 9 11 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8
  by_cases c0 : g 6 9 11 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 d8 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,false)],[(564,false),(3021,false)],[(564,false)],[(3021,true)],[(1691,true)]]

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
  (cond (Nat.blt j 26) (cond (Nat.blt j 13) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1003ac03261c01003980372d981003900372d88101100fba640403c03ae990100d00dba600400e600fb9640400e400eb9640400e200db9640400e000db9620400be00db9600400bc12700ba9660406c0366180101900c98600405c2d802e6180101500a98600400c03add9010130b000b97600404402a5d801001cc0361d801001c40321d901001bc0321d881001b40321d801001ac02a1d881001a402a1d8010019c1e40261d901001941dc0261d881001c80372d4810039402ea5581001e002e59581001d802e59501001d002e59481002cc03e1d141002c403a1d141002bc0361d141002b40321d141002ac0321d0c1002a40321d0410029c02a1d1410029402a1d0c10028c02a1d04100600d76410400c900318008f001f0000003c10087644040079008764104007700875410400a000b654304007e00a654104007c009654104007a007654104000000bf040372cc8100000007c100987240401802e5898100400b962404000000cf0402e588810019c0210c8c101e008741504070021d04c101500c43150404c0290c54101100843150403c01d0c44100f00c4215040340210844100b007421504050014c8541012005321304040014c844100e34010c854100c2c010c84c100000023c100874050401401884101003005210204000000af0400001fc1000002f040000005f04000013c1 (cond (Nat.blt j 2) 0x43721da01007b43ae1da01007ac36e1da01007a43aa1da010079c36a1da010079432a1da010078c2ea1da01007847cc3e61da01006fc7c43661da01006f47bc3261da01006ec7b42e61da01006e47ac2a61da01007983f72d601007903b72d601008dc36ea560100780372d9601007a03ee59601007983ae596010079036e59601008b42ea596010069c6e4261d9601006f83ee58e01006f036e58e01008942ea58e01005fc6c4261d8e01008842ea54e01006b4261d4e01003dc2e994e01006c02e594e01004bc26194e01007dc2ea50e01003bc2e990e01006a02e590e01006983ee58a01006903ae58a010068836e58a01007ac2ea58a01005945dc261d8a01005c8372d4a01007942ea54a01005c4261d4a01002ec2e994a01005d02e594a01003cc26194a01006ec2ea4ca010059c261cca01002c42e98ca01005a82e58ca01003a42618ca01004b44fc261d8601006bc2ea54601004ec261d4601005803ae58201004f82e594201004d4261cc201004e82e58c201001f42e988201004d82e588201005ec2e484201005e426084201005dc25c84201005d42d884201005cc25884201005c42d484201005bc25484201005b419484201003e803f72d01003e003b72d01003d803b72c81003d00372e9810059c03eea5010059403aea5010058c036ea50100584036ea401004fc032ea501 0x4037ec95321904037ca95321904037ac853219040378a853219040376c753219040374a7532190403728753219040370168765321904036e36dfe4321904036c36bfd4321904036a369ed43219040368367fc43219040366365ec43219040364363dc43219040362361cb4321904036033ffa4321904033e33dea4321904033c33bda4321904033a339ca43219040338337a943219040336335f843219040334333e843219040332331d84321904033032fc84321904032e32da84321904032c32b32487432190400cac000cac400c4d80084dc03263252a3764321904006dcba84090400e8da984090402fffd432090402fded43209040065cba81090400be064cb98109040061cba41090402eef8741090402ece8741090402ead8741090402e8c8741090402e6a8741090402bffe431090402bdf8431090402750fedcb80402730fdcb680402710edcb680401be0fdba680401bc0edba680402750feb9680402730fdb9680402710edb968040085f0026e2640dcb9680402b70fba9680402b50eba9680402b30dba9680401b123c0dcb8680401b50feb7680401b32380dcb7680401e30ed97680401e10ec97680401bf0dc97680401bd0fb97680401bb0eb97680401b90db97680401b727f0ba97680401f90fe87680401f70fd87680401f50ed87680401f30fc87680401f10ec87680401ef)) (cond (Nat.blt j 4) 0x1012d772195241012cfaa195241012c76a195241012bf2a195241009b3b7260a41009a3fb660641009a3b7260641008a3b2a5c641007af2ea10641009907ab2e610641009932a6106410079b2e5d0641007fbaa5d0641007f36a5d0641007eb2a5d0641011b3fa1d0641011abb61d0641011a3f21d06410119bb21d064101193721d0641011886f32e1d064101183ea1d0641010fbaa1d0641010f36a1d0641010eb2a1d0641004eb6a590641004e32a590641004d3b2550641004cb6a55064100ed321d5064100ecaa1d50641010df2d950641005ef2ea0c641005eb2e5cc641006cb2a5cc641005fb2e1cc641005d32e54c641005eb2e14c641006aaa5d4c641007f31d94c641005af2ea08641006936a5c86410068b2a5c8641007d29d94864100fbfb710864100fb7b290864100faf6a50864100fa72a50864100f9fb610864100f9771d0864100f8c5caa5d0864100f84f9361d0864100efcf8b21d0864100ef4f82a1d0864100eecfa46f9d950864100f93fa0c864100f8bb20c864100f836a0c864100efbf5cc864100ef3b1cc864100eeb71cc864100ee3a9cc864100edb69cc864100ed329cc864100ec84daa5cc864100ec3a1cc864100ebb61cc864100eb321cc864100eaaa1cc864100ea3a98c864100e9b258c864100e92a58c864100e8b618c864100e806829d8c8641 (cond (Nat.blt j 5) 0x4ccbb2e6124100eb3f2a6124100eab72a6124100cb3b2e5d24100d93faa5d24100d8bf6a5d24100d83b6a5d24100cfbf2a5d24100cf3b2a5d24100ceb72a5d241016b3fb61d241016abfb21d241016a3f721d2410169bb721d24101693faa1d2410168bb6a1d24101683f2a1d241015fbb2a1d241015f372a1d241015e8baf2ea1d241009e7fb699241009dfb7299241009dbb6a59241013d7b7219241013cfb6a19241009b7fb695241009affb295241009a7f72952410099fb72952410099bb725524100993b6e552410098bfaa5524100983b6a55241008fbf2a55241008f3b2a55241008eb72a55241012ebfb615241012e3fb215241012dbf7215241012d3b7215241012cbf6a15241012c3b6a15241012bbb2a15241012b09ef2ea15241012a8bd09eb2e615241012abfb1d5241012a3b71d52410129bb69d524101293b29d52410128b729d524101283b65d5241011fbb25d5241011f09ab2e5d5241011e8a8b6a5d5241011e0a832a5d5241011dbfa1d5241011d3b61d5241011cbf21d5241011c3b21d5241011bb721d5241011b098b2e1d5241011abea1d5241011a3aa1d52410119b6a1d5241011932a1d5241013a7b71952410139fb6d9524101397b69952410138fb29952410138772995241012ffb2595241012f76a595241012ef2a595241012e7b6195241012dfb2195241 0x1b93c81b0406fc6fb432c81b040463ba8c41b0404bc462b98c41b040460b97c41b040478a97c41b0406ea874c41b04043ab93c41b0406e3842c41b0406ecb32c41b0406ea832c41b0406e8732c41b0406e6532c41b040468974a81b0403bc964a81b0403b8954a81b0406e1654a81b040460973a81b0406ba732a81b0406b8532a81b0406b66b5432a81b0406ac874a71b0406aa874a41b040434973a41b0406ae832a41b0406ac732a41b0406aa532a41b0406ab654981b0406a6632981b0406a4532981b0406a26a1432981b0406a0532971b04062e539871a04062c629871a04062a529871a040628678329871a040167629851a040674329751a040672329841a040670329741a04066e732841b04066c532841b04066a46a632751b040460653741b04043e652741b040664464632741b040662532741b04047a627531a04063e532631b040634874c10b040639432c10b040637432a80b0403ba971a80b04062c874a10b040631432a10b040628742810b04062d432810b04042c632740b040422652710b040428632710b040460627530a0403fc657320a0403fa657410a04043a627410a0403f6657310a040436627310a0405f83f2657210a0403bafedc98904037afeda979040378edca97904033becba8490403b0fed98490403b0edc98490403b0feb98490403aeedb98490403ac))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x55f2e5f212c1016d2a5f212c1014a2a5b212c10148d5d6e97212c1014895d2e57212c101482a57212c101e895f2dd7212c101e825d7212c1001825b65c84b0400608e997212c1001821965c84b0407ffb65c74b0407fda65c74b0407fb965c74b0407f965ca94a04056ab7ca84a0407ea87ca84a0404ea96ca84a0404e695ca84a0407ef65ca84a0407ec7ed65ba94a0407eb65ba84a04076256a975a84b0407e7965a84b0407e55ba765a84b0407e3965a74b0405a2b98d43b040560a97d43b0404afb5d743a0404ad65d743a040520b97ca3b0404feb95ca3b040536a97c83b0404f9ba8c43b0405724f8b98c43b0404f5ba7c43b0404f4b97c43b04052ca97c43b0404f8b87c43b0404edba5c43b0404ecb95c43b0404f2b85c43b040576765c43b0404e6b9c873a0404e4b9ca53a0404e2b9c853a0404e0b9ca43a0404beb9c843a040467b6c743a040465b5c743a04046395c743a04046165b743a0404ee975a43b040560765a43b0404ea97a853a0404e897a843a04043796a743a04043595a743a04043365a743a0406ec659873a04042f659743a0404fc4a2b98c42b0404a0b97c42b04052c765c42b0406e2539872a0404f2c98da1b040428964da1b0404f0476b98ca1b040474b94ca1b040720874ca1b040420964ca1b040724723432ca1b04046bba8c81b04046ab94c81b040468 (cond (Nat.blt j 8) 0x1a87fc4b040064e321fe92c101bf263fb528100193f65fed4a0406f898fec4a040064ed97fb128100193965fdc4a0406f8b98ed4b040064ab21fb52c1018a2e57b52c10018aac75ed4b040064bed97b52c101bab663b12c1001920d87ec4b040063fb21fb12c1017faa5bb12c1017eb657b12c1017e3257b12c1017dae57b12c10018f4d87ea4b040063cb21fa92c10018f0a87ea4b0405f0c96ea4b0405ecc95ea4b040668cb7e84b040674a97e84b0400639aa1fa12c10179b25ba12c10178b257a12c101ab2e63712c1019aaa5f712c10018bcc87dc4b040062eaa1f712c1016eaa5b712c1016dae57712c1016d2a57712c1001836975dc4b040062eed97712c10018b9a65dc4b040062de597712c1019dae63692c10018a8c87da4b0400629aa1f692c1001828c75da4b0400609a5d7692c10018abb65da4b040062a6597692c1018a2a5f612c1015ef29b612c1015eb25b612c1015e2a5b612c1015d2a57612c101fdb1d7612c100187ba65d84b040061e6597612c1018e2e635d2c100187565dca4a040061cd976e928100187165dc84a04056495da84a040061b5976a1281018b16cae63292c1016c2e5f292c100183ca87ca4b04053a5acb95ca4b0407bc5b6b75ca4b0407ba875ca4b040060fed97292c100183d965ca4b040060ee197292c100183962e765ca4b04057dba8c84b040 0x1009752004183a0065326069b21d68106393a1d486410128c1820061888cd23803721141298d8c3c18e101eb1ff8186076700edc95043fb65a010fdc968045e08b9ba18c8c2cbd818bd062ccf29ece5b61ca8196d875a0403f72101dc8721907b7210641064d83f71da014fa752841b065b1d4a81013cd8a659710ac1062cdafa59710ec1152194a56bc182496c875a04ef91c8a2c8bafdc8a04c7ba3883c186834b013b9ae83f72a601383f72a20173400edc8506ebfb62810fdc85805ed16dd4c6a1f10ec17fb06184ed8194c8201098532804c9d04281a85c43b07b71042410ba85280614b106c10018ab73b7bf53801ec3727fa2c101eb3b67f22c101eabb67ea2c101eabb27ea2c101eaae7fb628101ea2e7fb228101e9ae7f7228101e92e7faa28101e8ae7f6a28101dfb727b22c101dfb6e7b22c101dfb6a7b22c101de3727aa2c101de36e7aa2c101dd9bf32e7aa2c101dd2e7b7228101dcae7b6a28101db367b2a28101dbae7b2a28101db2e772a28101cab2a7b1ec101bbb2e7a1ec101c9b6a7a1ec101c932a7a1ec10018fcedf876a040063eb73a1da810018f8dbe876a040063db2fa1da810018f4c9e876a040063caa761da810018f0a9c876a040063baa321da8101ae2e72a168101b8adf2a168101ad2e729d68101acae721d68100193ed87fe4b040064f321ff52c100193a)) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x769fa12c195a843a05e8405a4061d419eb4d00760618c3f721a010f10a85ff27b062b018300fb779009863205cb16c81ac3f690e015f92f1965a43b0403b691410b3edca749041edd914fbb729064100dca45061b29d681064f003710cc186ca53a04ffdd4a906c109753280418e6875c43b04052b4f70ab066d82815e430a60750625ad0e7062f0036a1cc15ec2e0060f42a1a015cc1826529066d01f95dc2a53d4026194017bc0fec968041d803b725c15fa5f64b20ea3fe064957c018ab066d43f6a1a010fda768053d3b6a0864100da971055e0938db6c875a065aa1d6810b652080402d94901062bd1064854c12f03dbb6a50641629741a0418b3529410a05e840069881925006532406596a0ac1659842a04cdca67f1ed013981829652981b0418b05ad0fda6280450097522069b1d4a81062a53524edca8490442a70190660e8eda8419043f6a5a012a401fa9dfc60fdca5804d2c1a8c102913b12e019770f4061061f41863060ed4e836d7813e0e3d03e000ca95104cac18a2061a92453063d94012d89981941855799a818018c18f500182206091dec03b729410660730feda880418304c03b661410c037261415c18547e67fa745f407e17a7060b4183700fcb91043f729e0100ca971043f729a014e04ac065ad552e28f5b44ecedc974907727a1ec1edc972904ec43f254a012fc 0x597fa73c0a8965a42b048067913bc2b019a0065ca5b294e813d2a02b031d4ca01631625062b84b05b41a6267d00186a064401aa106088f0801c30fb65380419ff16e6e86624ec064c4006bec1aa00a05bd2f11c284298029d04c14a2065ad3a2db294e8163f0fb6328045a819fb017e41a7c07c5a51340b76c19ba2edb6ca85a06db29d6817ededca409041e81fe14e902c1065921d690ec163809753080458d88c18a00019b506198923a5347be0f71220018e6554b568c183b063a01a34062e80329d8010b6703ec02a610c133b33900a9813051a17c81935063ec3faa5a0100ca960051d11d83c56b8032e54412454b90640cd659843a05e7e600bdedb2a56817e806400325d4e01b6c753a042f402d8c90107f065f407e7679edc741904325d0e013b737f2f50ba0b63208042d94ca017fb325410a0407e156f062d01966064c018f40638818bc4f377d12b12d53f1018a624742b0ca743804eb8eab72ba1ec12819387634a72dfdcd3806a4ea872190528ed721ca81065d40063b9ddc18bc569062b81f7b72a0241edca819050bd08c97b165a843a065aa10e810fea65804192f73a47eb5ca63a05d06a02c10b5320804c9904281001a24dcae84b0458197290e810fdc6580401819fa0638018ae062a1da54f43dc3ec2e54ca010fda958054a54fd4b4ddc59419ec061c02eda06d) (cond (Nat.blt j 12) 0x1873a40b054841861421b65c43b059660ca81c97e43b044d14a5cc28100187c7040096533042c0d849bcb0618c183b1a9c95e43b044a00062fc4f4196006bf03e81879060dd906ba01a20067a8197a065d83c078d0e5d95ca73a0403b21141060fd09c3fb1da011c79003aa1d412ab7eb0619419ec95ca43a07aa1cc641a87e43b0772bf92c15a1062cc0062d835f2107a83fb6d601001b3872e176064ac05a1535579068a81a2800b5324048b5dc73a05ef419e2109ffb21cc641c87e43b050579062ac0064965721ca81321ca906c1140dc7fe4b0771fa92c10608ffa90424129390b0018a71290800b600fdca40403b7284174d7fc2c920183e12206b064941aad066bc193b0b51aa95c843a057c56f4597723a92c1069ee5721ce8106c9403fa91411637be5227fa067df71f90ec195c732a0405e7104e81a95c43f72560100ca95205fccdd4dfc1fc1aa44ad0ac0a70af060bc04d7d06b16d84063ec3e01f92b0298182e061064dc0325940107f0a8066b87953f5bb400649515f056c5e2061e8196706594c063e418f50f607b07c00fea8504184dec1892841976064f01912f52e44d0196a5f12529d2ed5065801c01b17d41c819e8dcea96a06506a02c1629841a043f718a01fe84109058b250681dc9e84b0400690c9532805e00193c064f865e55b706aa16a42a05fc4a8bee5b29d681 0x13e6a87521905cdc02a1d541066c58e5d4a8126f261062a5b941c42cadb214e8113313100edc1b720f492ca41a0402a104c15bb0e2068801aa6731b6dc92a049a03fb6da01001b6d16d326062f1ab019756f816e07c0ef062b16d81cc79c1aabec9521904025d4981069fc29465b6067ee1d6906c172b008752705c898a5d4681263066901a7e0656b9b6c852a04016d13c0f02a9068c85b006e26a06740f73b842e432062e1fe83b45981d06a059438039c18a4066ae5b2a16810be06a896b614a906c1169068f41a2f0bf0ed5661fb16a0ec6f05ea065b41a7122c96c852a0721790ec10018bd062e4fbcc8c5b40064917e19b81f8187c341b3d066944a3b72a0e41dcafe8b054d04605a82a03be596a0ec106ca84c81a04d772be12c1062c80066b0192f062ec1b380668048d4c43a818771c18b306cb84b0bec9ac032e90c112c65ba43a0437194a01066c49b03fb2d601b5ca43a041a41a6f17457c353f86ac3c800669818b50e30e8066d83fc1a2e57d4fd76d0f126b1aa300072063e01b35062c85d819795ce345068b4800e843204187100fe845041807c092e896ca43a04187f0019ab060f15e1dd88987f07fea74190727a9da810019aec96e43b06a5b90ec10dc96580488373faa681629003fb256014770ba00a8735057a8da89e17903fb2da010ac1254c186b064b037254a01)))) (cond (Nat.blt j 19) (cond (Nat.blt j 16) (cond (Nat.blt j 14) 0x5cb9ae8bcbb2a50641ca9e84b041aad064f1c0f5065f2a7210e81329410a041ab50019b60ff066944882881a7407c1ed6d7381a2606ef818a53066e10609cdfcdd44fd8a58ac192f0bd23a2771b66a506bf83063fc2c03bc9fc19e80be97ca43a0585daa83649e0006095afc1bbc0ec06ad09dfaa104241541aa70bba95e43b042d402b62b20b80678c2e50118994e5d0a81ec974190406711f317706bd90a45ba54a906c11b800581ddc18f1064a4ac45d42cd09c006995dd8ab019bd280325d5410c0068941a6766c1f617c07747a47c163068f56e88b41af11830698c5ac025d4c817652281c05fc1c5c04a01be10ae36ccb5e84b054add0681069dc006880192f13e5777e70b97438045a8ad888c2a837254e011235b50019a1067f419244f413a00cb953057d498468048468c29c1a74529841a054a5d06810fc6732610b97328040067e01b320fec868046c819c1a390e46e0065a98f9b903c019ad0660dc96380437258a017f436672e200372a1411e516b0666a117b1325a90c1a322e7c9e875a045ddee97b00067c84bdccc58c31a717675a843a04b880731573062e42e5d4e012a607a12013b13713d06acc3c43bc0335063ac19616bb06691c9dfb5e0bb067890ec1b7c402a0f9c5c836e54e010fb9538041bf53c02e5490106aa480c1a295e4062c9f8327a9d68126506b001bf2 (cond (Nat.blt j 15) 0x106dec1b290c68aa5710ec117007a6a5401b2e00197a162233070ac006aa8197900ec985044009532404006a9c1a2f07a0650b0134066756065d88bc2001a68100372a50100ca97304a001a3d241c419d51c1ab506ac44b4ce81b7d3f636c73c066b81bf5069f656a1ce8122d0dca768041930ba8fe4b06569cca81065c329f90ec1016888b725fa92c1065f4000eca9104506da8306ab95fd5f52a47066a419731e0531060ed965cca8166a00d94ecc1869065c59cea5b10ec106c8c0095ec2841aaa0619cd8c0060fb25fb12c16fb66d065b4806bd299710ec1001a720652104419e906ad89071fc7068b01e41c54e5d4a81064d18c15f81c801d484c10dca95804182aec8721904193b0feca68049e8006094662776306ab0006b9c3edd885001a6a067848246edd543e529c4b83d94ca01370065883594ca0143523506ce0ac41aae0736eb00dca96041a21b6dc95a041942ac7fc8e4e3018c8ac32fd6bb2ae07006bbb2a1042412b00019ec069901bc032615c10fec858041ac3f6e5601068853d8a12906ba4ab03067bcfdbfecaa05b9c07e600a9655043fb2a60167b2904241001a35edba84905fdc19e8275220001a3d0fd065a05e94d018d4a5cc681ec84109049c0a881a2506afc3fc0066f469d2ac88c1b2627f069f01a7e00ecba504b89f90372a1a016ed068b9a852bc372a5a01 0x43a5681f00eca85056fc1bc1841aa706adbfec8a04006c98df41b3a00eca950490ab36d06abcbe438b6bfb228106a8c90078c56fa06eac006bf81aa67ef06ae01d803b2e44146843c060e803b25d41067d41c01b62061fc4ac4b01b02002074a01beb2e8001afe060a41b3a7f106cf8e00ca98505fd14c028c2b41aa72f10ba069f0b3632b22a1365b9da85a0403f6a141101ae5b9dc85a041a45a2e761d68106798fb807a506532dfdc840904c8019e432e753840b071d790ec12e5629530a041bae006cdba81b796ec06cc4183a06af5fc8ca29b214e816e1001b3306cd419ee182ec2c55a0032a10411b011ba41b2e96a753a041836060881ab906b00dca84041c3e061f407f806cbd5a15901b31067a837290e013323312a127096a532a05699689200edb92041a6939e8ddec38ddfc0372a1813bc0dca858042c4187328036ea101dbfca8a076ffaa281edba7490421b812d066c42946a4cac1b680329ff92c1066bc1844c02e9cca010dc852804c9c4b0284006ab436e14a0157312a06d881fcc940534070ac1fd996a752a069d710ec100db6e772968176eca5e43b07b294864106ab419a40fba528053001ab106bdd09819bc3f0066a89065c86995b85a42c89f819a206e87723f92c10f7069f81b2c0db952807b21d4e410cd941f01c89d1d9c006ab508819b83ec06698577e0699c4)) (cond (Nat.blt j 17) 0x13640b8327001baf063c81cb722306eb44239143841a8c996a08add881bf3373070dc3062a83c4032a59c106ef01e162b73af40006bb403b7290106ea88d803fb71410bd0663225a422773e36f070cc1bef568587c971311271803fb6c01dbfec9a041c7506ed41b210db653804187f5f540025d4c01068817f029cea02c44f04a0484c90ea889c1be7001ba2062f437298a0106e8d6e01ba506b801aba3f4063c018687f6eca8419041cb096a853a041b353210bb72e12206298dd818722ac1a006ca41c4292db7296810ab753841b041c23068a98a94c6810a5001aae22812a0b168bd95e14f031fb5c2b17b81bb306d84ca84805883e3b1d486417b906ae4cc8406c905ec7f9eac1bbe1603a11200018640098532057cc49ceec30f80a906cfadb6a56810f417806ad8ee003c1bcfa41ab5401b240780649c006ae41b7910506ac81b71060a030fec758047b01ca0062eceaca16906dc91c419f9068a4c1c19250f406c88d38f9c1ab3001ab706dbc18262ee06dd55d94d15c01b7700ecb950403fb2d0106ab803b1d1410689403b2904134e98590506db420ef20f881aae241afd064807728001b2e060e4a48de8900feca40418bc10dcc3faa1a0106c89c94192100187606be4506aa8ef84061f83ac1b21377bafec8a040060d0b90e801b3d066f8cc41bf506dad4a8dbcdb979040f3 (cond (Nat.blt j 18) 0x4025d0c010709c1ac706ffc1fcfe07ebe1d48641d875219041bfb06ed41bb106e8c1978fed8419058d55f419418df752a81b04369d4e010018e606eec1aa606ff41b2e06cc81aa47b437c3f7076c82d94c2010eb65380402d94d010edc9680419720739490096530041fddb41a75539842a04bcc1af6065a1b814ca042c106d98c8040eda9580419f8065d94e5082811a77bd01629597da84a0419fd2ca01ea01da6065a81a76069e01a7a06fc41beb54f2cbec506f9d8a8dc7fb69d241066865b69d6813fe0ed963804006eadd818e610a8138ba0193d6b5067dcf0ed953807fb684241537420a055da10a842c1001a7006f9d4c9d02c1532710b04bc41db4008710105cd41ae3001ab006bb81ae606dcfb6be1ec1feda80904369d0e012fa001b7d73218aec19f0feda819041b6e001a6606ef50a0197233d06ecc3b6a5a01064f4197ba9d875a0419e806b898e5d0a812e62e40018be065901bb57700018a106ee003b72801135063e01be706900feda004da018b306ed04916d56bc1bb8063ec1ce022c06b9c9843fb69a010a13b933c328070fc306ebc1f01b3d1c18ba1e106fb41a60688f6a771d681001b2f061f04841bb15ac07f33a070f48c48a01a6606ecc4c418f406f8c18b00feca7804dc41bb4063dc1cbc2280e106fa00261488133e176ec85219055371a6dc85a069b725681 0x1071a81a3337621707c073e81ce41b1d3686c10be3418760b952080654aa06c10e8070d41a364b420a3e0061ead721ce8106bcc0079b81bb473c3710770e1004310304029d054106ed81c6372a7283bc0620b631080654ea06c10e2070bc1a304ae0ed96580430b5963da1b05da01ce33b900029c40c106188186c96da43a041ce0001b6600dc745043b710e0100c743204006206e981c63144001ba92e072106ca6dfb7128101cc41e277a7067ac2d4dc81c2206cf41dbc01e070fdcb81ba2063a81d7300da760041ca01a000edca6041cfd06eb8182006088fc002d948813f000532020549d042810edb528041ced280371d1c106bfdad58a60c6812c03b5d9012033ad3683d7e56bc1bf865da83a04799045348006cc41b29060c57d7b6be12c1eda81090597690e817a6001cf006e841b736a36a15e70ed6528042d4c42013604bb06dbc1d7e01bf05bc1ced06df81b70ed7f84b0403b5d14106c83fb5042413a133c00dc41307fb6a12415eb5a100ca413041be9feda409061ce906c127f527310a060c6902c1001b65062dc3694ca010aa00dca5304183500dca93041b66006532204cec1c7662d5ed33200dc74304037290c1feda41904dfcc8003729cc100eda7505cfed741905b8db854a9d068153a741a041c38b6ca52a058a54c681072a0006bc81b3606ab801d4c841070901a6b))) (cond (Nat.blt j 22) (cond (Nat.blt j 20) 0x41d211360a50a6075cc1dbd06ba99981bb83f106fa16d9cca102c106dfc2d4025cc80172ca95d43b041d2e629731a041d23a93d41b05cc6102c1529310a0400e50cf06fe81bfe079f81a7408fd1ea01841a6a12e01afd19d70e80e9071a8006fe01ca9078841d390748c1cb5072c50a4187a06b914c81e7c069c83b69da01069ed5b41c7a0edca98041a3c1108018ba06206cc01b280719d5aad729ce810e50f0ca7d84b05df000909cfe43b81d28567069ecff81be9001ba8062b01e2363c0718c3b7fb604241779a74d81b040070b01ea90ba00edc72041941b7272800ecb710403b7208106fb01c7d132064f82a82a01a1200ca950041cf0529831a04b073d41ca7372061b03b7196010698c3d97141ba306dec1e22074071a02ac3edfedfbcbc31b690e813f20c6310804fca58ea06c1073ec0079a41d2606f941c7610fbc18a9b5c843a05006bf8037210c1070d02cc006f883bc1e66071fc2071941c61068a03d0fa1fa01cf73ed001e7b06f843b8f06f941a617f57f74bf0a44d50e777b28fb1cdc1cf6454001841d3d06fb81be076c781860061881ce943006206306406506e077fc23af3e56605f607622e078070fc1e4bdc1e81ec006dc41a7b5be12c106d001b6b06d958f7b5be92c13ab06b066001de20a6077583060f41ce60803f36be06da01b7463a3a9006e1d841bb9 (cond (Nat.blt j 21) 0x1073c90d10e0db214e906c1367063e81de3001cae075c86075f01d780a40e806fd42941c71071d41df0681aa10b877507c46b5636fd5c507bb818c8d01a2b62bc7eda5a0729750ec11ec138071e694b506c15a8122069b01cf17a606ad0b340068941d6e06fec01d94841075dc2cd4f81a7a0eda92805dbc1d7253e00875370401d4c80107b881dba076d094ab063c41a3100eb97404bf56881a66073ade801aae070b01eec531840b042076c0192f064cc5061fc0962a41b065aa0ca81dca410904ca104281001d68426078f01ce406b06a9c1c25a75d43b046c4329d4a0106531080729f50ec106292a731a040070fdc9c1dba070941c235f55f7ec7fd4b04c0feb628046d80074fc1ac1c3c0788c1d37071b45b03b6a1a01068841a354b30975208051e01cb9074ec2e5a881bec141c2000ed845057beea3b52c1072946468d875319041da40fd0019fc4ae074dd9f81d39070c81c36875d43b071d750ec1481ca1b6c752a043fc1da01a00f9001c6b0679818418818c1c2e070c81dad2680f95210605d5062c0c4285202c19640688979003721c411aa06eac1961070df21f50ec1566074f6a1750ec14ff3ec0bfc87d41b043c85d43b043001a384774c196c001875074b01d2613b061cc9075e10e0bf2e7b61681852d41b040311c93a000708c8881fdec5ebc1a91cd1d03ad94a01 0x106ac4df81b695b54b21c42419294647376ed07516f3a9851a40b042dd44201001a266f696da53a045d818f1010fce99cc8e901c00076c81cb1167074c01cab076e01aab5af073c01981dbc37d324eda410905de9bc9bb869c3b658a011148b25f692c1001dae074e81881db61f306adc1db8072b41ee64777af7b1074b0325d4a01528076ad1e561be076c50e468c5f018b4c97d84b052993f86e00076ac1d37070886805fc1e652528c1dbf7d3ec1dfb078fc1eb1076d41db15e406aa01d2d0d1d1eb1eb94982e5d4a01076a06f41dae4366f506cdc5e52901cfa2fc071fdcfd3f0007ba41a3e06bb81c6c07500854130419234a20098530047d44e81d6f076946eaa57506c1069bc2e544201378751840b040076a41926064801f260c1ae8101d255bcda87519040076855076ade89e90da01d65001da00648c1f23501daa076984d4dac1cfe162069e5b855f41cbe1a16bd367001cbb075fd30b2095c04843e93b80075f81d3c073a0d481da6076a01da4071f41dfa1802dd944107a8d1d83f82dd4ca014ac0f90609418fb12017b1290da7528041eb900a9757042f42ed2b50f84bc1cf8001d79068c01c782019ea1351be136065a84dd5acd0768c1d7f071f1c91cf91a5e13a070c02d81c04ec500eda85044b459dded2ad4ea1068152a841a041d7413e13f077980720070880372a0c1)) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x49e81d2763706bec1da006acc206d8c7b418a1075b83070dc0065e01976061f825cc8201001ef9073e83b44bc1f41cfe12d171071f8183406406eb9f81e980372904171a009862205f91fd81dff06bb01e75074981e774f3ec7410904da81973141d7a0ba8538041af206bd003b2a1810bf62f363862a41b041cfe3ed079949c4fa41a7e00196f078a01dfa06aa49881d2822706af4025d490106a07984507dac1e6347f2402a610410feb92807faea12410138edb21ca810bf3b66a700dc853046801a74872d41b041d3c001966065076cc1aa02391fe201e3106ad01cff07df8193c53d4773be62a841a048072bc19c1885f4014c40c1b95d41b07217506c1329510a041835077d02e4c42010e8001aad07e914d91c0edee5fb52c1072a01805d98a5442817400779c1e29076fc1dbb7d7e81df50063202041abd4ba07588cc81a75064ec8b80076fc1cc1de9077941cbe073888901a301761a117c063f11f04077cd2dd2ccb078bc24901745bc074f41ab8001ce1223072f41a2f17b063ed1ec34b64b83304b2078b8497da53a041cfb469066d0071d001cbe220072e81a2c178063e11e01de14b34af4b5078accb4192c0bd3819361700da8538041d3810eac5c8c9d44281077a40076e01d76070bc1b01de2076f81e34073941cb7706b06b54a01e72078a16077b12c0e1fd2c5b41d36 0x40062645dc1d62075984fcf001da8077e81efc53b160063bc19e306eb4058181707cdd81b707390187a175075801d6430de84f54e82241ba8068f01fe4075ec19e2079ad6c469c4f81eb1078fc68479c0073ec1ebc0758c1d3f1747d613c0edb65805407cd5600edc76043b5d0e0107dec3b1d0e01073d41cf1073b71f6a128107dac1dab106f54cd6a819bc1611e526cb6da43a04196b00e60f07cbd016d5270798c5845d019ba014c4dc41d37067c459f1d3606c1066e01e6113517813407c8c0078d81df42d5301f2c343a8e07981e8c1ceb082e94bd6942ed4906e0499ba41cff001aec50d078eca6272c1f2b47906af8c074e1f81febb23f52c1072bc4915d429d4ca0106bf8183413d06bd0500ca8530449c03b2a1010bdfeca41904000a8757053b81f28303b29da0100b00ec875041f210edc768046801cad0618d1b81ab3074a41d2d1f40730ec752804182606ef1ed1fb9d93fb21064106a07eac19a3068066ac288fc01e3a077c14803ad8ca014fb2e252107b85b881e770edca68046e58fc19774b20e306aaea17506c1503803b2a5a014e4feca849040136074841d2507a804d05e01ca5060ec3d02901adfb4306694283fb1d0641074a89f400f21340a20748c4c85d81ca3060e41a41bb37e57ab1c1884f41cb70075325041e2506bc81cfe079f454f74f2b6c873a041ab7) (cond (Nat.blt j 25) 0x5e00edc87041c247220feda98041e6807bb9c8c28310a0f7b72086414f900a97430419afeda741904736a36f3b33e500ca843048d7b29d06415bc0698b6fb2a6815b1069ad3ced769ce81a73c82b040066a1e287ac1e3f4f10a09803b728c14a05a73c03fb21410788c1bf607eed1a01c2206afb73a1d681074eda85ad41de20ec9658053b1696c843a040372d401fec8109041eb21ba0087103056981a3c001fff06f8c1e38064a55a81bed065fc1d353f257f07ed01dfc015d01fa15ab24ed14067f01ea55ea5eb0db6528041927064947807f07f41eea07cd81e78101c63060c52f58c98efb7210241073e99b819f2062e0dd85e45ec1e7d07a9c5f45faa4f106c1001ea11bd079d41922064901e7f3ed07447300feca5041a7d52047a0c1df6061c5972a0e81074b958dfd1bf94dd6c01cf222d061f88b87ec8bc05f15765780688c1d275a15a0001dfb30ae41a6206aa01db5077a7fb72124100c9843043067c81e7b063f86dd4fc1828074a8f9e5f2a128118007797fb720641edcfa8b041a3c076be5d3206c106fac18f9077b81dec078a01931fedca8905b808ec3729d6013a4a74c81b0418f0001d23077e01d670672cd781f3e7c6f9d1958474c8067ac1feb16e00c7413046bc1bae1e722b1ac1e4c4da71a049ace6a74eb078886e81cfb0edc958041ca806891eb15bad7258e81 0x6db72168106c8d8ddab4ce92b6d752a04ac81f39001faa341ff20a168f981975065cc8b81fb22c1d8443e43d061fc1d7f00ec843054a97ac03b611c10759c1d636b6110d12cc007e9c1eab3e307e201cc1fef22b06a069981970065c89281893841afa070078ec1aec56f4e9101d7c528dc8ed4b04b5b25e8075941d617630618d986d9750ec15fe0798d2c09ec1ae0078acef41920434001fec065bc18bf075c596e50e8106298187665c843a041f70078a01d734addb9e84b04007e801ea4079981fe8224065acef001d94c4100ba652041ee2101baf432078c8306c061c56a84cc1d75062f40079e41ebb0798c1d04fc1fe15b41605eb105bc1ee107b941ee306eb81968221078c43431081ac18705a9132075d018bc001d715385be0758d8dd5f81e3a001ba4061c18d13f01ebd074e8ed8007ef97a16c4198207d901aed070c5de52d01a39074e41ee267f065947f97fd0b8fb00075c96c01fbd5e7065070241e2d7548c1c2c707f5cb1ca81ef7079c4a211956b854b3541c2adb9e87b056cd9994856c93a01fb80c1e36062b41daf075bd71f207ba96fc1a715e0069a41977edca1090405705ef5b65b75bc0679419b94ba4bf5bd07ba16f800a0d828621cdcae7729e813ec257941939201a8aedc810904a069a93f16e81a742cc001dfa5a9069078996547d81eba071ec1fb65e0))))) (cond (Nat.blt j 39) (cond (Nat.blt j 32) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x41db1076fce066d4a0c1b3506ecddafb6e5d2414e966706dc86b81f3b4a566a001ea007ab1bb83bc2ad9c01fb6579076dd6881ded079f81e61062dc19735f86710c1b7107ae3f6ea12414a54f142f7b2001e7c0ed00eca81041eaf7ac42d06a812921c6902c12ea07d88197d7250db932805c98ca5c428106884006f9802a6140100ba85306a1790ec107ab9cfd7c01e747ab062b509999d2c0006f89bf59b06c01bf2064b01e736a873e7a6fea853904006f801e7307e077803881bc189d070a9bed3d9e062d026af6636644a45ea06ec81b3e6761b506ee83ec192a4e566a001bbf079c81ff006e4f50619c18370e1061701c29741e3507a00b8652041c3807fe43fb5da0107b5690769d5c9bdc1c390a0c1be1d94dd4032a18c16f90a086db6a168142c541ea6064ed406ce7b23f92c10fcfec8409059bc1d7b6e5d85e43b050feca749046d86dddd6a5b616c10eca928041c4963f0ec06f941bbb4b2668146dc307d981ae506ba7f6904241068d001b83be1baa53c41b05bc000a2cc6f01aa126707db01f6a6ef3bca52c41b0769790ec1b6da52a0403e836632db69d6811b7b9d752a0769f90ec11f707cf46dc0079f81ef0078911a01bbd633156ed5f8807d88a00cccca0006cb4032a1cc132606c90006e941bb962f0a75070c65328041bee00dcb6005af81c313f50759539b5d790ec1 (cond (Nat.blt j 28) 0x45063ca87319041f2176d17b61cc64156b1400a4d81efb07bf41eff2ea23f676065e9db81f6b0a4801cf6073d01a7207389088197e066805e9af81eb307abc1ceec875319076ebb22c10dda55a01cf0b6d875a040edafc8b07fb7106413aa062881fb1009531104407e92a7710e81a93dc1b041b211004ed32a53706c106bf7fb704241001efc078ac196d077fc28f300edc8305cc11064d03b41fff073894f3b6ea0641638069c53f02e4609e067841a3706c9c2f80329810a053982f01a33001ef30fb07891ba019be5e807bac1ba677c07ab568e5f210e814fc4bb103f94dddf41eb20db9438059063f81ae0329740a041e6106bed3882d01a2503ea1cc64107397ea10424107dd5ce000a2983f42a81f529060e10ef009754505a901b7807ae438403fb7041077e56bb723e92c14f4077a01f6509af81ee106df1895ab9f801ff143b52e774013f19cd9c1ef5efd8f41c2d01fb8e941de006f6e54ba002901dd1fc18b30a1a03dc25a10c1dbf3a43a03750018f43fa4b306580007a9828240a2581c6f06dc41eb23fb60283846406e07af82c41d5cb428660f5077cd5fc4d43ac1dbd510b8307ce10b01e724254ab0ba7528052adbf90d5ee8007f801b3706ed52a53b19a99b41f3e001bf007f441c3c07fbcdcdcad5f01dba066801df007272a0a18c3c82d92d01b6e0e45c4cbb23e92c1 0x59d828f6db5e84b05b9036d4ca016e253b941a05bb449de07cb4197a0028f607ce0297b0fd07ce80254c4c107b881d1c7b6065e15dc00c1fb02019e500ca8450400a5dd2f8c981da306cfc28ea07de8296307594499fb41f6207cd18ac1d250a3d028f2074dc1eb71e0079dc03f2a141d9ec76a05b8dbc43f2a560107fc6d7658e8107595b95b9800a3f4297207ae81fa9066f81cea1321b9081b41bf477c0ed72942b6fc079072882cc1f23134001c7107ea01ce712d07ae419bd7374fa7ab6b37acca85319040214c4c107cb841569418e74270ef0b500edc4304606fd3b6a0c64173511a0bb06df41ffe001dc1bea001c6b07e893fc1ce3066dde95e990e5f854801efc071edbd5565c881d39581fe47a74f817fb104241853c41b04da367b21681343001875061b43654ca01539841a040075b11c9fa08ec03b2914117d078b41b908c04eb060d81e2836a07efea5b50ec10fd07de13d41a2f00a9635041ea807bfdbf8282177a1265626e352407ca41bbe1347b607f07bc41d6a10192e064a9ae54e5d06810699c3d01b3d932a10b0419f8077001e336e1953a41b055e80070ed39418fd07be82e01ca56f907ff19f5dd844fa1a172a53d00dca87041ad3f81f2312e095c1ec01e41eeb10192433b6be002dc1fc192d2306bd001f2d07acc1eb76f607fe59e90c41c6c06ec9b8801d4c4c1)) (cond (Nat.blt j 30) 0x177f0621751c185ef4193596da85a065b729681070f41afb6a1024177e12407e85db65aa1ce812b70a684286600ba845051b4bf01be406fa01eec73e06cd01ce45b10018ab0be568473079f4007be8253c0c197049e855d8017f06de4007cac1f2f07be1bc9fa8907db4547e56f07391ce81e81f84076d828fd3027e747c07f5e6064a11a028018c3fc1d6e07c0670a0a5fb0006d841f2e07ed01ef707de819f7075f41eaa1f106c10a09dfa94edfb01a8192a063d9ec81f22068560065001cad07df81f6a07bd772bb22c156b07381cd81e81d93d54d5f981fe107ec41ff37e7076d01fbd72506700ca95504307dd802ea1581075e01d460a08c3e5f99fa019260649018a47ae42d46b062e0184007bc42901f2407ca1f811d41e01eff4a54a6061062c41d670750600a089f9400a4cdba819ee53107c9c29a807bc02cc1c2607d9c48c1f730dec82721061c1185cc82bc1cbc0b9567001eef63c0a69c18c1a47fc3a14fc007aa94bc1eee0b1070904841f7116d7e06e807c9428bf0a69819b0066b019aa166066d09d1bfc2e94ca012780a1f81bd6ec2841af92d9f028fc6fadbae87b053d42c02e9d0e01ca7410904190007a941f200a6841ee9065c4196f065a4032a11c1065b09b9be5c0a3ec1f6b06a07cf44bc59c293306798488197400ca94505ee54a0287853e5b56ea6eb06bcc5673 (cond (Nat.blt j 31) 0x1001fbb00cba810400a09c182900282800fc9850400a0995f800a094182600282600eb9850400a09803aa6141002824528001d2e00c9850040074b1eec00a0c8031d94c1001fa1674001fa900cb84304007fdc7fc007fe9cdc007ea4032dd1c1001fb500a974704007ca402a591410029a700c85410400a69c48c007fb802e60cc1001cf90098534040073dd2d400a09468c007be4025d0c81001cf347a001e3c00b54240400a0e401d8c841001fbf00c981304007f85bfc00a1b001d9044100297400754130400a7a4df4007e8c1e2c076b01fa90a6e8183c07fc41f7707ce81de6075e92d48d16c01e6a5ef066d02076d01fb1482d41f65001dab07ea01fae0c1b631ff0029e6073901fa107c90de8bbc1aec076a81fa707cb047ff0b1726241b62076c05060eb6fb2a28107dd01f37075dd2c87f7fb28424106ef81be00e4069f03ec043272407fd01db9001f2807cd97d818680a800407ea029bf07c9cdb81ba70a4c8286807f881fbe0769c1b3d16e060d41867060a4182b0609c1f7c673763075f46a01ae717406eec206f8c1bbd0a0f18cc073006faad761ce810798400a6f0b1148cdac1ba40a4bc1fbb0a6a01daa16b06098182807e9c1f79075e81901d6a0a4dc18780fed958041ebb00da95205cd80072e487f406a077841ac29b907c841ff03e17f3562068941d31074bc2836 0x1266069e97a57ec9e41b68016f81f370a98c2a6f07994286207a941e390a6d828702792b70a4e0293472e06cdc1eb70d0f41836659742a053c81e2e001e370a6d0ad4286e06cd41eb52a80a6cad7218e8107f802a6007988283f0788829b70a0cc0372a0410a3f02878064c4f98707dc429ec06884282c7e33eb071d41c7f0c1eff06d85ed06b6ca73a041eec06fa0f913b000a3f828ee63a810a058e9d0a814e9dca741904f80f881ee801fa4fc9eedcecabcfcc28ea2736eb4a507bef27b61a81001e2d0a0a829aa0a8dc1dfb0a0d029ec078cc1fad078dc1f6d0a5089a09b4aac2a6b0a9a4dd9e88286c3ef063b400a0cc1fac0a40a7ac1f6c078d01be807ac81fe0063c82a36077e81fb26a06fe6ff7ee0639029630a6d41a3e07fd6db210e813ee069d51842a691f807ca428a04a5069ed9a427aa4ba7ac0a1f01e63001bf24e64b406db01a661fd66f4b84b7001f270a1f82a33077dc1faf1620a0902901ead06dbc1e27442881fbd00fedb4059f01fb81e410282f00dca80041aa3063b418eb06f8c18356291fa27f068ec1a39068dc3f258e014a04a20a1dd2cde952d12c000a08029be07d8c1ea90a8bc1fab078c42e0282e077c41aaf06cbc287007ef9888ac4187a077f41ee707885386db61ce817a3001f650dc743804007d8d2dc007d89e8c007d842ec007d818cc0074ec1876))) (cond (Nat.blt j 35) (cond (Nat.blt j 33) 0x41c2027307fa09dc1cb607cc01ce000907fec507ebc28ea07dcc70a1c02a262620a5c1da828b80b407eac1ea10a1f828b60a8a847670a7fad7250e817ab72d06dc9fc49a003729dc107300297f1ac26406ff01d400a3981f6f0c286c0a8888f8296c7660a2d0196d5f60a2c8507fdc2a7b0a1b818b9079f4287a078f50d0182b0a7e828a66327636f6fdca819041e6a06fe89881cc00a9e41e7b0a1e01e3b0c2a28079bc1fed07eb439c20a39028b20a2c028ac07db43bdfec1923063dd294292a761079ac2f83c41f31002a2707eb01fec079b81e7a081ff40a9e01e3c7e31790ec06606a0a68c0204079e428760c2868079bdab4192bbaedc8a04ff428ab0a09c1e220060922ab0aa9c296a0619c00a5b41e6e0a1a428710edca8805d070942864079ac1d019274e60a2a01ff9069f7aff72281fdca419040079a8286710286d079b0a87b6fea2c10a1881ff906eac192bfedca190400a9b41e6f2a00a1b02868078bc30a0f829fc079841bbf07e845cc5d025e826f7fd067c5390007f801ee60a9b0286b078b828b716d06bb18fd3f01e3a067d19a828b1002a6b079b4286a078b49f81e6173420283e0a2d89effb72024106ba98f41aa60a2bc4741c80b041fb777b73e1ec1002b81c27062d41c290a2daa53206c10b463d3a50a3c4486a4f206c1001e660a6ec1e3a0a0dd6fc272d277274 (cond (Nat.blt j 34) 0x109ff84a429700a3a828e64bf064f4196f064c4193577b06327c07a942a3212a73607394070282e0648098c48c1e300070a2b81eaf0b56c282d2b37b809de81fc48818ff0060a2b41c6268282c07ab8193e0b600ca9620418e86a27c1ab10a0943f4ac4fb82ae30b37f70a9983881fbb0a9901fe50ec84380437210e01077064f76faa5a816e9071b06fc18fa0150a09c2aab07ab428aa079b530a1f818e906b94c06cac283e2ad183d040a0d428336e8edba809076ebfa2c1071a41e7912213a3e80a10f7060b800aaa01eaa0a29c1e6a241b280a3a430f10719920a090aa828f1070b900a1ec18e60a1e44070d01c680a3b41ae432267b00edca7041826075ed9fca881e773018216f107e0a6d0182c7e17fe7fc002aa607aa028a5079a0706c9900a08818260d9e40141f8f0a0842aa507a9c28a40799c606c94a9cd0a1e018e30a1d9fed9881ae71e40a6c8a81bbc1e7526d00e0a0802aa4302877063881ae00a3a440e40a3cc1ef407a9828a307998506c90a9828370aa882aac0087311046cc1feb6ed00831030429af3e106b903ed3c9a813e81cb6002aa107a8c28a00798c206c84b07ff41c21079bc182167400a07ff080a1cc18ea079c82aa0062f8287107a88287f0a7dc2a270a4f428eb0a2e428b707dd17ec1972065c098c9c0297176b181fb00a8ac5768098949ad8dc1e41ba4 0x41e265f65bf0a5bc28a336e064fc1e3c07981cbcdfc29bf0c1966b97dc4b041a7f0638818e00a78002e1cb106c1761b6d872a0429bd018486073c429360a380c0f607ed4293407ee41e3d06bd473819ab079ac28ee0a3a81e211f55ba57f078d41a77fedc409054cb102c1875c40b046329750a0429760133cd073b029310a2ec70f107ec0292f07ed01e38060fc6079997b028e90a3941dfc5b506fa0287d0a1e4d90db07b41e3207e885fedc549047bd5e41a711f00719e1d7106c1a9dc53a041cb70a5c80730064c42e41e3200e28183a0739c292c0a2d80321d54107eb8480260c820106ba47c82cc40a1b4197ffedca4904187a72c071e2db6a0e810090a2f41ce20a49c28b106b981e340a2dc196a1320a29428680789178ccb81db0071e9cb81baa072c02e4c82010030a5bc0082970005072f001049400c4980082ae70018828343828b507ad82f027a110ae9efc70a600206fbcd0a2d02a6c07fb41eb507ccc18428330aadc1e7b06bc4a2c1ba70a15f30659ca8028ee0a1f1bd08901ce7060881ae96b51ed0649403028b30a9b43a41fe20a9ac1fec07ad0282c0600a0c82ab6079e86081af024a06e9828019660a3b47adbcc88c1821071d879c192401f0a0c42a6877e060a030a300dc764041e320be01d0a0bddf028a406fbc2ab3063c490a2c028291210a9a01fe9071941e77)) (cond (Nat.blt j 37) (cond (Nat.blt j 36) 0x132b31de83fb6ce010a8f02afe7740729c18a40628002e4c9810a7ec29f5104a41e605f90a6a4183713e064a1c841e76a9c853a06a57106c177c0a6dd098f90006e0740700a3f81e350748c1d2d06fdc77750a8e1dc0187c0a7e018a00a2d65b214e810a5c41e74067c8037258010658429280ba843804ebcaddcac1e7e067819901dfe1428e773d7fd97c853a041cf53f277576d079affb2902417373ed3eb00296c079bc40c2924079ec1e7d00fea860419b47f90a3a49c5dc81e68073d00066078d5bbd7b828b6004c81ba0073d1cf49bcba8006a0748c2968079d428f80accc28f206c9cd781e6f12807fac1fe7605d4a1419ab0a8f0297a0a39828a9064e41e656243ac0a7b04073c49b831ec534441cbb06fac1df1066e41e7d0a4825aa1ca812230a2cc00620a3c01e6d079cc28f60c19a90a8e819370a8901b251f10698419b7141e7b1828fe0a3e81e2b2225ea0a2c80061079c828f5066a028a66210a3bc1e6cedbfc8b042a38064d42a2206c8c021d44c15479c7b81a3e066d03f654e01079dc03f6a5010a3e428f5fda8519047f179028ac00185b7428e93c5b01cfa0a4fc1afe0668028a229d882a250c1e7473b066d01dec062c01837072c9d98182b87ca53a04183172c0a69018683bc0a790ef81ce501b65f073e0293d0a39d307f802b28c875219040194c8410a3cc28f1 0x42a64875e43b0419b632b2b97e0227002e01f211f506580372a4a014f5066d0addb881c2c0adad2d42a3b00ae0ab400669d00679110a1c01c28061b4287832c0a1b01e280a584df8a85c0a2981c6e1823211dab880619dfac90090a9882a640a9986c0296e065adbd82534071ec1c79060a41d6707fcd8002cc296f0a8b429a90a69c29a3076e81a621f02640a9cc2a6fa72c41b05c981d6533f73b6f56f6060dc28652fab5da72a0400b017d063bc18b80a6980589ec42c286a070881e220a4ecde019b62fb6a800fca8405f9003fb29c12e5078882860067e0300bfccb000ab0a8f42a39142a250a5fdfdc1db2067e25b21ce81060e0182fd87e43b06d761ca81001c6c7fc7f7073e800acdc8ec4b04286006fe0bf0283c36e271306c025d042010768cc38260c42010a7f41b3c076dbb720c641211f81d4c4201066894841c66965d43b0403725901074c819740dc65080427b4064d4301cb49e81bec0a8bdb9c0067c59d4d88e9c9f81cef0a8b9fc400adb06c49f59d000a007e07c0a1ac5b8282b074e4297e07aac292e5d7a9fdc292a0a0d41e61065d4d8c196c060c8cf01d2f1c609841080401504081062b02a10420106cc018a97790a985df81dae4828f90a4cc1e782e3097510804695e84e84006690300af81934729001e41d41cc1d2816e0a5d578c2923078e81bfc074c82977) (cond (Nat.blt j 38) 0x436ea160100ba852048cc9f01af306baca2a07e02dca000f976e06e8828ba76d06ae01926079c81dae0a8dc6c06a82af70a8ac29637a37a22294ef1fe201a21067f41a230a9bc01cc4041ca87109041d7a075e02a390a8bdca0193b27d102067989ec1a22068809e4addabc00f6076ac2a3406cf65b721681067f81a200003b7104106bb01b3a0678800f20769c2a300a2a428a706ce41b3506785fcc1ae306bac1a33dbaec4b05edc9de56e90e816fe0018f1569072b81aac0abb428a077806a067cc19be0a2901ae0001bcd0a5e0b0a2e42a7a0a9e02a76065dc1870642146ac1a617780a6f15a000ed0e70a68c20a98429bd0a6ec1dee077982aa70c28a4067d9ccc2d1cecb015981cab0a4d9dd81d79ba8dc4b05cbc28a2070f800818ec072a41aa7067b8287b0a1fc1941abb066e400e90e30a8f429b90a6dc29b3077a81de2068a819fe068832a1c86410619c2b71b5d843a05a0a99d3981aba0a1e09a49caa0b106c136db5da82a041e36002f81e2d060ec28793284c2a6e6f7064fc19bf0a8e029b40a6c81de572a068ddccdcc9d9256a1ca81078e000be0630a2b4aa01e2f0678ce95837e0a1dc80a79829e4066a81a41f270a9b8bd02ae80a1bcbc476b53281f20a5e12e022ee2b92bd064dc293e07af400e10abbdbf46c5ea019360a7e4cadb9c40a7cc292b76b0659ea721d681 0x1004cc2bf0067fc2ae30a8e419b9484ac1a62004d81d429e00b71e7073069077ac2a744c29ec0a7a829e86ef266342b2e068943fb61a010c1c6c07de01f765af066dded4ef14ac4a76a3b12c12390a3a4ad8f068fc0133077a02a6f0b40a6f41c028fe0a994297d0a5e5ef4bb5ba81f32060d003b6e5810669c30a3a403b711410729019a71828e20c2a6b068e88d97a149c19b43a3001981b73065a03004bc1de40a9b429b9068e8de82d94c601066c81ced0aaca1cf106c1563006f48942a6473d065c18a41b290aac06b6d852a0428b833f004a829e0076fc2a680a6d07881b7100dc9620428e02a7068913fc8b94102a3b0a5be5b614a81068a9afccf003fb11410a2d000a6f01eef066a25aa14a81065ec2aab0778001245c1db90a98829418c29ae0610a3bc1e7d58193177906eb428e5301f6707d95e8ceac1e750819f30abd88e01a771c077806eb028e4064c01e7c0adc434f9228081f36182a3d334060901a641440024f822777706eac1a75069c4297e0a58caac1efd1028b7065dc3065e02a3c01dd81baa775068986c88c4aa4077506ea5dd01a251b10aee57a81c7b065d1ee08e4fadcb8cd41c79069bca981a282a4068a81a2b001a6077406ea028e006890192c1b0102069b8aa028b42a1071e9aa800fe076cc2a3e1af07db41a260dba86804c01dc41ba50a2f5dc01a21)))) (cond (Nat.blt j 45) (cond (Nat.blt j 42) (cond (Nat.blt j 40) 0x10a8a5b991bad76a12810b1ac296d07306688017b17f17d2a40a6d81c3e0a98c18b91598819ab078c819ad066b0017a23e071843b721a01070f829b4070f03b729201070bc2a601c18b6b6ca43a0402d8c8810668802d4c9810abf42b214662300a8843b258a010aef81938dc841090400a8e82935076ec1be10a7f918c2c6c0b1842afe0b65108041a09bd96610681065d8021040c10a58372a04241b5ca84a04017016c23a0a4cc1c3547b5fa0a8d02ae40aab82a3c079c41e69078944d01abb00a4103058d82af7063c46a418a900dc94104292d076cc03b6514100da745041bb700a8107057c0197f082b790a7f56a1ab401640aed81bb70a4dc1ab796d843a05a895a21cb686c10a7b001671610aaec1e600a8d41a70079a90a818ad0a7c4206ae84f46c418a6074f82922101b225ec069d801600a8c81b7f06accac81eb90a49c25eb069dcc06bfdeb028f9004fe5b710e815ed0a3dc8004fc29240a99c2a65068ac1fb207e982aef201a6c101ebc00ba843041e019e40a5f41f6dfedb8490429ef0029f606407acc1b7918753d0a6841b7d06dcc19a406098895dc43a0657690e810a3c7b6bf12c1004e01a240aba02a3e7bb07dfc2a6007eac29e61ed0afd58981a647f4181eb507abc1a600600699bb7f2a681edbfcab042a7e069943b654a010a5e81d6c72095dc73a04197c (cond (Nat.blt j 41) 0x4292600fda750400a8bd3e2a571cec107dfc1a2a141bb10a88c01e11e50a699206ab42b714b20a9b41fee0ab8c1e7e2760a7f01cbe06f07cc37214c6410ec85280440a88030a8ad3d3aff72a8107c9c1f7b36f0aaf801bd0a688e06aa42b6d0a7e028245ed5ff066d56c818ed001ba706eacd9c1a24006ec6fc29a00a7d8b904d8e072e0c06a9d6d42b6b4ac0a99cb0a5d8306ca81fe80acbc2abd0075311041e77101ae30ac881ae5006e46f460a9a41aa50ada52a82a652e20acbc2a370a7e81d2e097310804307f97721cc6410aae42aff079d01ae206b800108801ffd96a410a057dc88001b807f8c1d2d0aad82afc079c41abf06af401b76c2bb50a7fc032a18811f80a9b0db01fe90abe82ab406af41e6f06aec00ad9429f606a845e81b200a8bc00a7ad8b81922063ac29fc0a5aeebb71281006c86bc6b82d90420107aa84a03ed94201342b760adfadbb712810a5993a81cfc081a770c01ae07a9cb0adf01af90ace81a3147b6650a8d82ae807edc0063f026a366b1210a5c82a3f0f8676001d6b62606be5bcc28e70708c18f60a5d42a620f7ba8fd4b0428240a4e81e38073a9fbc01aa1a80a7842b3a00c7412041c6e070f00329d00100ca412041c664b263166f6099c1c6a2ca07a802dd042010b54108043ad9420100b6502042ba30edb5080440a5841de706fb6dfb69281 0x5cc402270a9b8507f06a2e80a9943fad960106dc828700b0cd4c9ac429be6ef562075d1bb81bee08ea418f14f40b3c82bb30fa27d07b008888982b383afb6ec43a054d81a2d0aea419e506aac2bc1cf0008801ec198b9029e50a8ec1cfd07106bb02bb04f10aab003b721810aa9cc0a5c80321cd4187da43a04706bb4286a0a0a819d8a429b8063ac2b710acec29b20a6c01d6e075d8191c801bb8ecafd4b0403f691410aaad7d7720c42416680acd8362a06c882a6652f0aad0182febafc8b041a610a8e81be8001b6d382a390a1a53002bad06d982a387ab37d00edc46041a6708283d638069a829b1181d6f2600aa98006d902a362b10afdc2a617605f623b0c2aaf601c3214006f682baa1cac01b630a8d5ea0de8e85ab030afd82a6073f5f523a00dca97042aad581c300c01f21f01f11f60aea01b610a8cde98de0dfc1e82b3a0a6dc18c1abe0ae882a2d0a0e4cb58d01f6d0699979c8067a829adfdc4109041e64064848ee1b29ce81201fe9075be1a9d4e812a407ab001ee1f20acd82b680690a6cdf06ae82b7e4bf0a9e82a29073ad42b206af8283b07cf41ffb00dc8750429a86b9062ec2aef0a4c9ae0dcc1eaa37a2a2075b0d5e70fadc87109041e710aca0a0a0cd7f1062e06d843b2a1a01008532704c0eb8528056f82a2a0a0e83b20ca01c85d73b041e3aebfda8a072369ce81)) (cond (Nat.blt j 43) 0x1edbfc4b04023f2ff364107842e104201073c41f69071c429ff2340aac02a7f0639c1c7f0fe865a43b041ab20abad8cc1b623f206d90292c0ae84023c1b33610abc028b7068f98c81b6106d8c2ba0201b6d0aab81c7d181ab10a7bc1e3307bf4fc4a990821cf706c197dca4a042abe00fca4507b7f2a281008dc1b680aaa46b82802ae52a00a9e07f25f710e81063f800a18908c2ba5078008b88d0607cdc2aaa3f20aaf93dd3f13ecbe803210481078c83c020a8812f908cff93a02ae7338065e42860078068d42b3142107bb01b38008b02abc4f94f50b1f81d6b0aba02ae6078ad3f01e77061b818270c1deb075a41bbb069adadc29f70f8ca7f84b04022f2300ac8018ba4280748ca982b680aef018f7008bc8a42af30a60a7c060ae8c2b6d0acc42aff0abec1f3007ca01ee4077881de80af9c2bb7102c3906ee01a6353a66d6b97246206f7066ddbd82ae5069f18bd9b01a680b3b029f80bd0b1cd9bc2ab3b5ca72a059c69cb606c1008b028c30acb82afc0abe02af60ae801f25081b7706fd41c636f36f4008941b760af8c2ab306d882c7107188eb429f60a78923b4176061c58ac1b7c6690ab841fa2008a8898709a901af2068ddcc82bb607b8c2bf84f70aca01b750aac828330060a006b2e90aeec2a7109ee4eacec9af54e910a1c82c355346b30a781506807db81f60077a84 (cond (Nat.blt j 44) 0x42ce40a9a420ae802b6e0adb04e07a42c380acd06d0027d06f06a0b38c7f8cb82a687f707f981fea43b0f5fedc7490503bc181ba1101db308ff87009ece801f7606e899c42bf70aefcfe020acc429640a3d19ad9b400a2b50c02bea0bd009d49e41b610b0941b7e3e50a8e82ae30648c60a1e01960529751a041fb913f0aae41cab23d064f8937d06dfd9b819600bb0a59406f1078e01a793c2ae107ee01caa13e0aae002721cf882a373b61f70a9841b3e0b0885082ae0064803064f01fab072a44f42ab7009c41b3d0b0842a363350a39028b81331363fa07fb82ae706bdc1cb67f906ba800aeb01cb30aaf818fe7bb0a0a44ec2ab5072c41ab8062942a2700fc845044dc1ba213613b009b0ce42ea1060106aa819370aaec2ba942b06ae02ab206ad41cae009a89b09c02a3b0a3aff21042410639c1a7106aa036a10e0106cd90ac2bfa7b50728c1cad064d42ba6009b49a5f682cb31ee2fe0a8e10adf9c394cd42a2632a00ca84204e3ee101b340638450afe2107282c11ffb728241073cc06e3069ac18f3073f08fc02640b2b87a4be5f881fb12ff06cc018bd0afd04074841cf106ab0ac81e3f12a081cfb064b800ec95280419e00a8841c2112e06dd4023b3ee06ee0183e0aa98db83fca410904c065c029f70619c1dbf00c12a073b82a66065bc18660ed8528041dbd85db43a0429f4 0x41dbb07bec03290c01078e90dc1a74d9ec43a043075f41f3f06ce92e02c38533b6d932a0419b400ab8ac8506de82c3e502b2e066901f6b06afc2d30073d419b3db5ec4b0549d0814ae50681067a82be600abc2cfb0ad8c1de40913b42266a5075e0efc19a107da002ab2ae2900ab8403190481727079b8506ed81fa61280cdcc1d7806abc19370a9e82a7406bb41db4dc6e84b041ae322907bc41aed00d1cdac2abe0c5ec2a3c865d43b045d81bb33af0a9841df7079a4e802a7506a907d41aac0a4941d3d1e91750acd01b3b06be41a2706c802b3e7760a8dc2be41fe0ef7771fc077ec1b2d0ac991941fbb066ac014b0aaf020a9d01aab0a4901d3c17406be402a4101e697220a8cca0aaec2cee36e075cc2b3006aa819321f70a9d42a6f06be0037291c10b0bc2cf3072c8da81a290acec1abe07bb2d7690e81066f41a250adb8ac84b0400a949fca8470aae02ce30afe42be30ae9c2b750adcc2b6d07df81f3a269078f81bae0b0b41a27102ceb073075c82b2f13352907a905068901bec532064dc2cf1076f87c02b3b0a9b01e7e0b39f29fa12c107ba41c250638036d8ca0106bcc4a402a227e0af809981f370b0a81a24102ab50afd81f7b06eac2b700ae902a6d06db87b42b2c0c1bf506bc819b20fc07fac4d01be3522068841e79b5dc43a0400aacc196d063e05ac007108043c06b))) (cond (Nat.blt j 48) (cond (Nat.blt j 46) 0x10b2c003b2a001067b01c320ad9c18f90768019b200b98ba81b1d0abf4526b064f81ca90a9ed4c828ff06fbc1af737b06ec82c760cfbc9841bf16e00b0b8fe82b7ea87d43b04fd429200b2f41bb847122e4af47a4730020c1901a82afb06fc41d2f06ce01bb406edc6cc1a419e7070dc196900b8cb841a42afa089a02ab2681baf0b1cc18c1f01b202773f70acb41be96bd3ec06fc01d2e06cdc1bb306ed86d400680abe4d2c260506fbc1b3600b9419c2af80b4ac2b6d60c149b0a5765a40b3076d95c3faa106410ade01c290ace81dbb4af081dad0ad8019b6066b01c2b07df42a35067941af106ca01a77064ec02e30657c1de01bb06ec819af0b4a42b6b0abd9628326a575079a82c4dcc8e81f6e06da51941aa54e70b19d00b49558910679002bc2e2542be20640abd491c1b7c0a3ec2d280ada803210c812685731393a90a9e8e9402e10d813b10098430042be5079982b41df406be032a10e014040afc0036a580106bcc1be643f069fc1bac069f0a0b3fcc076981f6806d8d3842c6153c2c19be00ad82d220ad9818af56706bd402a10c810ac062c002ba584c82aa7077cc1df10c18f60ab00ca7470402b52b8682aeb0aa94a06f842d6b0a9fc2cfa0ace029ef2cc3437194e010aedc2aa0074e818254c1d3c06e981dee0afa42d230adac1dec07ef81af7065981aed06bbb72ba0ec1 (cond (Nat.blt j 47) 0x11ef066d0078f7f30aba942683e10adfc2bb32aa3ba1f45ba0a0c01be3067db72bb12c106bf92eb72bb52c1066d82bbb2210aae028705e60b5d42ab406dd772b90ec12890b2c8506ccd5b8293b081a274320b3a94dc1afb068c81b7a0b1801afe06dec1fe10a4842caa0adf87f01c3b53a01a070a82d7306dcc1c6652f0ae865d728ec107ca41e69068b41e6b064c81fa5066a549c01cc40c15286f952747507cb80497142cae3e23f8064d01ee1079875ca3b041e681f5069ac7b42c710b0ec1f6e273007521104bd4b9c2071842b7c064b81e650669400ad801a205712e706e882ca35bd00be8e06f989c802fd2f7482c710b0ec2beb0af9c1a6307ff81fb2070f81c3296ca73a04b8c2ca4069ec1f6b26f0b1809b8040608798500f349ec1db306cf81dad148e42ba43b207c9c18740a18cec4206e942ca6067801a660b4069d06f02ab50c030bcc1a3f068e02ab4072d3b73e92c10709c6d5df402f72f1301bb1076a8032104c12350ae80eb89dc2ae106694283f081af80b1a82c340af902be0068f01ff707eac1c37068d4af42c7e069d42ab3269073d41c2b00bc41da8076b81bbd06c882ca1076d019bb0b2e41923067d81c360030afe80102c7300407dac0101e3e00407acc0101ef20030b69c0082dae00ba0bb01b82aff7c1bb40b1e0726d06be419610c1da5438075d41dab231 0x729f60ec100cfccec1d0cf81c81bc1a8c8c1ff40b39c1ae1282c230aca81c272aa09ef81fec0b3bc2ba00adc81f6c3b506fa9ee419a3076a02ba507ac06cc2bb9001c8cf8ce81b81ccc881ff30b3981ae007c959a41c260adc5d9428a53f2081aad07bf41f6f13d00cf41c0cdc1c82dad0b0842cb10b0b42c290b09df8828360668c2cf5072a1dec1da80abf01a770609c37650abb82aec07499cf41c740afcc4fb72a1ce41072b4006e33506906685de42b6e0affc2c7f47207ea828b296da73a05de41cabb5ca82a04186cca7ed4b041ca57ffa82d41b04033233606906b3300610ac842da02750af81c06080e0bb32c0c1bfe07faca842ce026a642c260b090197c072a428a9070e87f02c7a7bb07da65b71ce810019c1a4c7c9cc2bbe0abfc2ce00b1c82065983b01ef3065941ea72280b1b019b9001981a02c710b2fd92cca42d7d0b8062b5e2720aef4ad01c38142be90af9c40adf419bd0bbfedba8904293107a941f392fc0adcc1ba706ea02c6c20906dd819630b1a81fb3066de1c7102c13d4d9c9c2c734a35ee001942be40aee8f841bb21f53244b300190ca8189fe4f801eaa0aee42d7d0a2a040aeac2b700a4a81ba406e942c6906e8d7e959030a28aa1b10ec11f5232001926436068e4193001f061071fc293f46a0b1981fad752c41b042c63b9dc75a041b6e07e9c193b)) (cond (Nat.blt j 50) (cond (Nat.blt j 49) 0x106dbc2cb807ccc29bdfdca74905edc00ab0ad3720630aebcb1c2d66062801e3706188d0b4919942c200afc8297306fb41bee0b2c81bec06db4542907bcc2bab0b2d86e82bb50a38c407cc46e1e906d86b3aff2a2817a2ca7fd4b042b250040aec82bbd6a61b40c07c2d260c2bb10649090b481984192d5a90b0a02de2002a080b3fc1f8292c0a2a82cab068e400a737215d1c2cfe63f0afe82cb00ae942ba907d072f4688297b0b2b02c700a0ad08c1b7f061841e311b40ddf46c2e7b216811b106ed418b87a60b2a41ff2068dddec1d38060e000a53700a36c2ba70c50b3f18f42bf8072ec29790b1b8282906df41e2f0b2c029b9068e81dbb4290b2b81ec2b210abfc1d37074ec1d27172171068d81bb41750b2a1399df019a10fca9680400a16430b3e98ec2bf60b2b02cae0ae942b390abe41abc865c43b041b6f07cb19807c41d347750abf800a136c3680a05c3b71060100dc841042b7d0ae842c2e0750acd41c3207ffccb81f31b65c42b04ad02e3f0b3c59d02da30b6e5be41aeb301b7d7e807fdad71cca81282cbc0b0e02c340a1a41cf10b481e9830b88c2b290ac8c7e7b63e92c16b00afac036607b0793600a0fc28670ade42c2a07be41aa0060c01aee0aff02bf807ac5d98182f0abdc182d7a34f1c73d41b05aba9cb506c1061c828610afa04de569cc68195a831a07b60c4241 0x59c55f0044f3540be3b14d506fd480b2841eae0afed7dd8f0a0b19c1ff618c818ac1a255f907aa969c29e60b5d598cd806813841ab27a73bf4b606dc040f607da01bf86620b3a59c01a78069dc1a360a3b01e7a06dcc2bf6faa568106fc028754ff06ba94ae5c6810b39403ae382b750b7c0243e069d58b419bc00e4496270b8ac2b744fb4fc0adc81ea60af89d981e765a40b0a41ae162306b9c3f82ce30090e10ba28eace40f3a8141ff12e76370c1cad0b1f02d380b4d01c34071d10881b2e0a3a41bae079dc036a58810adc81a3517a06fac1db646e06b941ae20b7842c7306ca88c4edc4a400bf18ea4c382e42e880b1e81ea70afc02c6e0af842bbd060677062d01ea30b9d42e730b4d82d3227d4204a406cb01bac079ccf902b770adcc2b6f0b0908f48e9ccfb67e12c11fd00ca81306d725ce810afe41fec97da43a040202c2d0070b0b801c2e003210581005079c80101e750034650020b79003790b237d0680aed120b4a42cbb66a0b0950302d6b0aee9aac18a5078f0186708283607fb82c7b06db829a80a6982c293e30a499eecf8829e00a6c02be50b0ccefc00b10af442d2806742d1432200729c20b5e82be41e73be072901ca6002c02b8dd44282bb842c07bd900b49c1983b721601072946b8f802bb1342d68062881e390619199c2c220afd0297506fbc1bf00b2d01bee) (cond (Nat.blt j 51) 0x1060f81cac0b5c02074ac1ae50b6a01ebd071a18f82d680a1f41c6a06ad81ead0018c19cf8c2c3f067c41eac06aa8008198ef19dc0082bae0040b8b0011b6e30036c19b10020b1c407c181a3b62473b8201d67667542dec06fd41ef30a0842ba30b7e82caa0b7f82ca4083074f59a44e84e498819f806ff0078eed764ed5f203c061d9981ef20b2f54060a428780b7e58d42d6306cf41bf40b9e02d2f0a2d09a42ba40b7fc2c3f0a2f02ba00a0801d660b7ac2c7f0afb81c5fe41af57fe6f67fb061e46b9fe06bc075660ed1e1c3bd9941ef10b2f13060a028770b7e18d02d6206cf02d2e0a2ec1bf30ae841fff075942dea081b39102df032306bd019f606fe8019c0ec3b306fc82b7e1a8edcf84b049d4054ec5b1130d9881eee0b2e500609428740b7d58c42d3f06fc02ba0078d02b7e63e06cd81bfd321003681ea30023af07db800e6503a439d060ed0ec02ce62c30acfc286d0a0ac2cb20b2c01aa807a9c1a3e0a4fc20b1a82c6807ed41e7b67e07fdc1ee933b06a999981e7d0a6d41c3a6330b4e01ab506ef02d7806e9403af0e54d05cecc20a0a81aa70a1b02cb1377282ce5069b429e00a788296067b073e82c2906ad01eaa0b5dc1aa507ab01e7c070dc1c390b4dc04943ae38384f5890b2882db006fd820b1981a3b1e40b7f82b7f06ed01c7a06efc1cb7068982d3e07aad6a02d76 0x10020c2cb40030733c183f0032c28f1003141b6f0032c1b320040b5cc0101b0a06fb0010f94eb400cfa0287d0023e3072bc00624c328f981983d418c1a891c2d720b491acc18600739dabbb73faac10a4b029f20b38c287e070a41bf2073a96816bc01c620344f80180f901a02bf7071f81a736a30a4cc1d290b0e81b2a06ac01ebb))))))

theorem ok : empty (outer blk 52 700 53 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7 c8
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 52 700 53 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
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


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1988 original clauses, 383
learned clauses, 12239 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [N B D E], [N F J K], [N D E F,N O Q R], [N D E F], [P O Q R], [N I L O]]

private def sp0 : List (OrigSpec) := [
  .m2F A B D F, .m1T A B D G, .m3T A B D G, .m1T A B D J, .m1F A B E F, .m3F A B E F, .m3F A B E Q, .m3F A B F K,
  .m3F A B J K, .m3F A B J M, .m3F A B J Q, .m3F A B M O, .m3F A B M Q, .m2F A D E F, .m3F A D E F, .m1T A D E G,
  .m3T A D E G, .m3T A D F G, .m1F A D G J, .m3F A F M Q, .m3T A G I L, .m3F A K M O, .m3F A K M Q, .m3F A M O Q,
  .m2F B D E F, .m3F B D E F, .m1F B D E G, .m3F B D E G, .m1F B D E J, .m3F B D G M, .m1F B D I J, .m3F B D J M
]
private def sp1 : List (OrigSpec) := [
  .m1F B D K M, .m1F B E F K, .m1F B E F M, .m1F B E F Q, .m3F B E F Q, .m3F B E G I, .m2F B F G J, .m3F B F G J,
  .m3T B F G M, .m3F B F I M, .m3F B F I Q, .m2F B F J K, .m3F B F J K, .m1F B F J M, .m1T B F J M, .m3F B F J M,
  .m3T B F J M, .m3F B F J Q, .m1T B F K M, .m3F B F K M, .m3T B F K M, .m1F B F K Q, .m2F B F M O, .m3F B F M O,
  .m1T B F M Q, .m3F B F M Q, .m3F B F O Q, .m3F B K M O, .m3F B K M Q, .m3F B K O Q, .m3F B M O Q, .m3F D E F M
]
private def sp2 : List (OrigSpec) := [
  .m1F D E F Q, .m3F D E F Q, .m1F D E G I, .m2F D E G I, .m2T D E G I, .m3F D E G I, .m3T D E G I, .m1F D E G J,
  .m3T D E G J, .m1T D E G L, .m2T D E G L, .m3T D E G L, .m1F D E I J, .m3F D E I J, .m1T D E I L, .m2T D E I L,
  .m3T D E I L, .m2F D E J K, .m2T D E J L, .m3T D E J M, .m2F D E J Q, .m1F D E L M, .m2F D F G I, .m1F D F I J,
  .m3F D F K Q, .m3F D F Q R, .m1F D G I J, .m1F D G I L, .m2T D G I L, .m3F D G I L, .m3T D G I L, .m1F D G J L
]
private def sp3 : List (OrigSpec) := [
  .m2T D G J L, .m3T D G J L, .m1T D G J M, .m3T D G J M, .m2T D G K L, .m3T D G K L, .m3F D G L M, .m1F D I J L,
  .m2T D I J L, .m1F D I K M, .m3T D I M O, .m2T D J K L, .m3F D J K Q, .m1F D J L M, .m2F E F G I, .m2T E F G L,
  .m2T E F I M, .m1T E F I Q, .m2F E F J K, .m3F E F J K, .m3T E F J M, .m2F E F J Q, .m3F E F K M, .m3T E F K M,
  .m3F E F K O, .m3F E F K Q, .m2T E F M O, .m3T E F M O, .m1F E F M Q, .m3F E F M Q, .m3T E F M Q, .m3F E F O Q
]
private def sp4 : List (OrigSpec) := [
  .m1F E G I J, .m1T E G I J, .m3F E G I J, .m1F E G I K, .m2F E G I K, .m3F E G I K, .m1F E G I L, .m1T E G I L,
  .m2T E G I L, .m3T E G I L, .m1F E G I M, .m3F E G I M, .m1F E G J L, .m1T E G J L, .m2F E G J M, .m3T E G J M,
  .m3T E G K L, .m1F E G K M, .m2F E G K Q, .m1F E G L M, .m3T E I J K, .m1F E I J L, .m1T E I K O, .m2F E I L M,
  .m2F E I L O, .m1T E I M O, .m2F E I M O, .m3T E I O Q, .m1F E J K M, .m3T E J K M, .m2F E J K Q, .m3F E J L M
]
private def sp5 : List (OrigSpec) := [
  .m2F E J M Q, .m3F E J M Q, .m2F E K L M, .m1T E L M O, .m3T E L M O, .m1F F G I J, .m3F F G I J, .m1F F G I K,
  .m3F F G I K, .m1F F G I M, .m3F F G I M, .m3F F G I O, .m2T F G J K, .m1F F G J M, .m1F F G J Q, .m1F F G K M,
  .m3F F G K Q, .m1F F G L M, .m1F F G M O, .m1F F G M Q, .m2T F I J K, .m2T F I J L, .m1F F I J M, .m2T F I J M,
  .m1F F I J O, .m1F F I J Q, .m2F F I K M, .m3F F I K M, .m1F F I K O, .m1F F I M O, .m2T F I M O, .m3T F I M O
]
private def sp6 : List (OrigSpec) := [
  .m3F F I M R, .m1F F J K M, .m2F F J K M, .m3F F J K M, .m1F F J K O, .m2F F J K O, .m3F F J K O, .m1F F J K Q,
  .m2F F J K Q, .m3F F J K Q, .m2F F J K R, .m3F F J K R, .m1F F J K S, .m2F F J K S, .m3F F J K S, .m2F F J K T,
  .m3F F J K T, .m1F F J L M, .m3F F J L M, .m2F F J L Q, .m1F F J M O, .m2F F J M O, .m2T F J M O, .m3T F J M O,
  .m1F F J M Q, .m2F F J M Q, .m1F F J M R, .m1F F J M S, .m2F F J M S, .m2F F J M T, .m1F F J O Q, .m2F F J O Q
]
private def sp7 : List (OrigSpec) := [
  .m2F F J O R, .m3F F J O R, .m2F F J Q R, .m2F F J Q S, .m2F F J R S, .m1F F K M O, .m3F F K M O, .m1F F K M Q,
  .m2F F K M Q, .m3F F K M Q, .m1F F K M R, .m3T F K M R, .m3F F K O Q, .m1F F K O R, .m2F F K O R, .m3F F K O R,
  .m2F F K Q R, .m2T F K Q R, .m3F F K Q R, .m1F F L M O, .m1F F M O Q, .m2F F M O Q, .m3F F M O Q, .m1F F M O R,
  .m2F F M O R, .m3F F M O R, .m3F F M O S, .m2F F M Q R, .m2T F M Q R, .m3T F M Q R, .m2F F M Q S, .m3F F M Q S
]
private def sp8 : List (OrigSpec) := [
  .m2F F M Q T, .m3F F M Q T, .m2T F O Q T, .m3T F O R T, .m2F F Q R S, .m3F F Q R S, .m3F F Q S T, .m2T G I J K,
  .m3T G I J K, .m1F G I J L, .m2T G I J L, .m2F G I J M, .m2T G I J M, .m3F G I J M, .m3T G I J M, .m1F G I J O,
  .m3F G I J O, .m2F G I J Q, .m3F G I J Q, .m2T G I K L, .m1T G I K M, .m2F G I K M, .m3T G I K M, .m1T G I K O,
  .m2F G I K Q, .m2F G I L M, .m2F G I L O, .m3F G I L O, .m2F G I L Q, .m1T G I M O, .m3T G I M O, .m3T G I M Q
]
private def sp9 : List (OrigSpec) := [
  .m2T G J K L, .m3T G J K L, .m1F G J K M, .m1T G J K M, .m2F G J K M, .m2T G J K M, .m3F G J K M, .m1F G J K O,
  .m2F G J K Q, .m3F G J K Q, .m2F G J K T, .m3F G J K T, .m1F G J L M, .m3F G J L O, .m2F G J M O, .m1F G K L M,
  .m2F G K L M, .m1T G K L O, .m2F G K L R, .m3F G K L R, .m3F G K O Q, .m3F G K O R, .m1T G L M O, .m3T G L M O,
  .m3T G L O R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m1T I J K Q
]
private def sp10 : List (OrigSpec) := [
  .m2F I J K Q, .m2T I J K Q, .m3T I J K Q, .m2T I J L O, .m1T I J L Q, .m1T I J M O, .m2F I J M O, .m2T I J M O,
  .m3T I J M O, .m2T I J O Q, .m1F I K L O, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m2T I K M R, .m3F I K M R,
  .m2T I K O Q, .m2T I K O R, .m2T I K O S, .m3T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K Q S, .m1T I L M O,
  .m3T I L M O, .m1F I L O Q, .m2F I M O Q, .m3F I M O Q, .m2F I M O R, .m3F I M O R, .m2F I M O S, .m3F I M O S
]
private def sp11 : List (OrigSpec) := [
  .m2T I M Q R, .m2T I M R S, .m3T I M R S, .m2T I O Q R, .m3T I O Q R, .m3T J K L M, .m1T J K L Q, .m3T J K L Q,
  .m1T J K L R, .m1F J K M O, .m1T J K M O, .m2F J K M O, .m2T J K M O, .m3F J K M O, .m1F J K M Q, .m1T J K M Q,
  .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m3T J K M Q, .m1F J K M R, .m3F J K M R, .m3T J K M R, .m3T J K M S,
  .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m1F J K O R, .m2F J K Q R, .m3F J K Q R
]
private def sp12 : List (OrigSpec) := [
  .m2F J K Q T, .m3F J K Q T, .m2F J K S T, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q, .m2F J M O R, .m3F J M O R,
  .m3F J M Q R, .m2F K L M Q, .m2F K L O R, .m2F K M O Q, .m3F K M O Q, .m2F K M O R, .m2T K M O R, .m3F K M O R,
  .m3T K M O R, .m1T K M O S, .m2F K M O S, .m3T K M O S, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R, .m2F K M Q S,
  .m2F K M R S, .m2T K M R S, .m2F K M S T, .m2T K O Q R, .m3T K O Q R, .m2F K O Q S, .m2F K O R S, .m2T K O R S
]
private def sp13 : List (OrigSpec) := [
  .m2F K O R T, .m2T K O R T, .m2F K O S T, .m3F K O S T, .m1T K Q R S, .m2T K Q R S, .m2F K Q S T, .m2T K Q S T,
  .m1T L M O Q, .m1T L M O R, .m2T L M O R, .m3T L M O R, .m3T L O Q R, .m2F L O R S, .m2T L O R S, .m3F L O R S,
  .m3F L O R T, .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O Q S, .m3T M O Q S, .m2F M O Q T,
  .m3F M O Q T, .m1F M O R S, .m3F M O R S, .m3T M O R S, .m2F M O R T, .m3F M O R T, .m2F M O S T, .m3F M O S T
]
private def sp14 : List (OrigSpec) := [
  .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2F M Q S T, .m2T M Q S T, .m2F O Q R S, .m2T O Q R S, .m3T O Q R S,
  .m1T O Q R T, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m3T O Q S T, .m1F O R S T, .m1T O R S T,
  .m2F O R S T, .m2T O R S T, .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .m3T Q R S T,
  .k5 A B D G I, .k5 A B D G K, .k5 A B D G L, .k5 A B D G M, .k5 A B D G O, .k5 A B D I K, .k5 A B D I L, .k5 A B D I M
]
private def sp15 : List (OrigSpec) := [
  .k5 A B D J L, .k5 A B D J M, .k5 A B D K L, .k5 A B E G I, .k5 A B E G L, .k5 A B E I L, .k5 A B E J L, .k5 A B F G M,
  .k5 A B F J L, .k5 A B F K M, .k5 A B F M O, .k5 A B G I L, .k5 A B G K L, .k5 A B J K L, .k5 A D E G I, .k5 A D E G L,
  .k5 A D E I L, .k5 A D E J L, .k5 A D E K L, .k5 A D G I L, .k5 A D G I M, .k5 A D G I R, .k5 A D G J R, .k5 A D G L O,
  .k5 A D G L R, .k5 A D I K L, .k5 A D J K L, .k5 A E F K M, .k5 A E F M O, .k5 A E G I L, .k5 A E G J L, .k5 A E J K L
]
private def sp16 : List (OrigSpec) := [
  .k5 A G I K L, .k5 A G I K M, .k5 A G I K Q, .k5 A G I L S, .k5 A G I O R, .k5 A G J K L, .k5 A G L M O, .k5 A G L O R,
  .k5 A G L O S, .k5 A I J K L, .k5 B D F J M, .k5 B E F J M, .k5 B E G I L, .k5 B E I O R, .k5 B E J K L, .k5 B F J M O,
  .k5 B F J M Q, .k5 B F J O R, .k5 B F M O S, .k5 B F M Q R, .k5 B F M R S, .k5 B G I K L, .k5 B G M O S, .k5 B I J K L,
  .k5 B J M O R, .k5 B K M O R, .k5 D E G I J, .k5 D E G I K, .k5 D E G I L, .k5 D E G I M, .k5 D E G I O, .k5 D E G I R
]
private def sp17 : List (OrigSpec) := [
  .k5 D E G I T, .k5 D E G J L, .k5 D E G J M, .k5 D E G J O, .k5 D E G K L, .k5 D E G K O, .k5 D E G K Q, .k5 D E G M O,
  .k5 D E G Q R, .k5 D E I J K, .k5 D E I K L, .k5 D E I L R, .k5 D E I M O, .k5 D E I M R, .k5 D E I O R, .k5 D E J K L,
  .k5 D E K Q R, .k5 D E L M O, .k5 D E M O R, .k5 D F G M R, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F I Q R,
  .k5 D F J M O, .k5 D F J M Q, .k5 D F Q R S, .k5 D G I J K, .k5 D G I K L, .k5 D G I K M, .k5 D G I K Q, .k5 D G I M O
]
private def sp18 : List (OrigSpec) := [
  .k5 D G I M Q, .k5 D G I M R, .k5 D G I O R, .k5 D G I O S, .k5 D G I Q R, .k5 D G I Q S, .k5 D G I R S, .k5 D G J K L,
  .k5 D G J M O, .k5 D G J M R, .k5 D G J O R, .k5 D G K O R, .k5 D G K R S, .k5 D G L M O, .k5 D G L O R, .k5 D G L O S,
  .k5 D G L R S, .k5 D G M O R, .k5 D G M O S, .k5 D I J K L, .k5 D I J K M, .k5 D I J K O, .k5 D I K M O, .k5 D I K O S,
  .k5 D I K R S, .k5 D I L R S, .k5 D I M O R, .k5 D I M O S, .k5 D I M Q R, .k5 D I M R S, .k5 D I O Q R, .k5 D I O R S
]
private def sp19 : List (OrigSpec) := [
  .k5 D J K M O, .k5 D J K O R, .k5 D J K O S, .k5 D J K R S, .k5 D J M R S, .k5 D K M O R, .k5 D K M O S, .k5 D K O Q R,
  .k5 D L M O R, .k5 E F I M O, .k5 E F I M Q, .k5 E F I O R, .k5 E F J M O, .k5 E F J M Q, .k5 E F J Q R, .k5 E F K M O,
  .k5 E F K M Q, .k5 E F K M R, .k5 E F K O R, .k5 E F K S T, .k5 E F L M O, .k5 E F M O R, .k5 E F M O S, .k5 E F M O T,
  .k5 E F M Q R, .k5 E F M R S, .k5 E F M S T, .k5 E F O Q R, .k5 E F O R S, .k5 E F Q R S, .k5 E F Q R T, .k5 E F Q S T
]
private def sp20 : List (OrigSpec) := [
  .k5 E G I J K, .k5 E G I J M, .k5 E G I K L, .k5 E G I K M, .k5 E G I K Q, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R,
  .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L, .k5 E G J K O, .k5 E G J M O, .k5 E G J M Q,
  .k5 E G J M R, .k5 E G J O R, .k5 E G L M O, .k5 E G L O R, .k5 E G L O S, .k5 E G L Q R, .k5 E G M O R, .k5 E G M O S,
  .k5 E G O Q R, .k5 E I J K L, .k5 E I J K M, .k5 E I J K O, .k5 E I K R S, .k5 E I M O R, .k5 E I M Q R, .k5 E I M R S
]
private def sp21 : List (OrigSpec) := [
  .k5 E I O Q R, .k5 E J K M O, .k5 E J K M R, .k5 E J K O R, .k5 E J K O S, .k5 E J K R S, .k5 E J M O R, .k5 E J M O S,
  .k5 E J M R S, .k5 E K M O R, .k5 E K M Q R, .k5 E L M O R, .k5 E L M Q R, .k5 E L O Q R, .k5 E L O R S, .k5 E L O S T,
  .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I J K Q, .k5 F I M O R, .k5 F J M O R, .k5 F K M Q R, .k5 F K M Q S,
  .k5 F M O R S, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K O, .k5 G I J K Q, .k5 G I K M O, .k5 G I K O R
]
private def sp22 : List (OrigSpec) := [
  .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T,
  .k5 G I M Q R, .k5 G I M R S, .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G J K M O, .k5 G J K M Q, .k5 G J K M R,
  .k5 G J K M S, .k5 G J K O R, .k5 G J K O S, .k5 G J K R S, .k5 G J M O R, .k5 G J M O S, .k5 G J M O T, .k5 G J M Q R,
  .k5 G J M R S, .k5 G J O Q R, .k5 G J O R S, .k5 G J Q R S, .k5 G J Q S T, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 G K O Q R, .k5 G K O R S, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S, .k5 G L M R S,
  .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G L R S T, .k5 G M Q S T, .k5 G O Q R T, .k5 G O R S T,
  .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K O T, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T
]
private def sp24 : List (OrigSpec) := [
  .k5 I J K R S, .k5 I J K R T, .k5 I J K S T, .k5 I J L M O, .k5 I J L O R, .k5 I J L R S, .k5 I J L R T, .k5 I J M O R,
  .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M R S, .k5 I J M S T, .k5 I J O Q R, .k5 I J O R S, .k5 I J O R T,
  .k5 I J O S T, .k5 I J Q R S, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M Q S,
  .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T
]
private def sp25 : List (OrigSpec) := [
  .k5 I L R S T, .k5 I M O Q R, .k5 I M Q R S, .k5 I M Q R T, .k5 I O Q R T, .k5 I O R S T, .k5 I Q R S T, .k5 J K M Q R,
  .k5 J K M R S, .k5 J K O R S, .k5 J K Q S T, .k5 J L R S T, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O R S, .k5 J M O R T,
  .k5 J M Q R S, .k5 J Q R S T, .k5 K M O Q R, .k5 K M O Q T, .k5 K M O R T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T,
  .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T
]
private def sp26 : List (OrigSpec) := [
  .k5 L M O S T, .k5 L M Q R S, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S,
  .k5 M O R S T, .k5 O Q R S T, .k6 A B D E F M, .k6 A B D E F Q, .k6 A B E F K Q, .k6 A B E F Q R, .k6 A B E F Q T, .k6 A B E F R S,
  .k6 A B E F S T, .k6 A B E J K Q, .k6 A B F J K M, .k6 A B F J K Q, .k6 A B F J K R, .k6 A B F J K S, .k6 A B F J K T, .k6 A B F J M O,
  .k6 A B F K M Q, .k6 A B F K M S, .k6 A B F K M T, .k6 A B F K O R, .k6 A B F K Q R, .k6 A B F K Q T, .k6 A B F K S T, .k6 A B F M O Q
]
private def sp27 : List (OrigSpec) := [
  .k6 A B F M Q R, .k6 A B F M Q S, .k6 A B F M Q T, .k6 A B F M S T, .k6 A B F O R S, .k6 A B F O R T, .k6 A B F Q R S, .k6 A B F Q R T,
  .k6 A B F Q S T, .k6 A B F R S T, .k6 A B G J K Q, .k6 A B K M O Q, .k6 A B K O R S, .k6 A B K Q R S, .k6 A B M O R S, .k6 A B M Q R S,
  .k6 A B M Q S T, .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E F I J, .k6 A D E F K Q, .k6 A D E F K T, .k6 A D E F M O, .k6 A D E F M Q,
  .k6 A D E F M R, .k6 A D E F M T, .k6 A D E F O Q, .k6 A D E F Q T, .k6 A D E F R S, .k6 A D E F R T, .k6 A D E F S T, .k6 A D E G J K
]
private def sp28 : List (OrigSpec) := [
  .k6 A D E G J M, .k6 A D E G K T, .k6 A D E J K M, .k6 A D E J K Q, .k6 A D F Q S T, .k6 A D J M O Q, .k6 A D J M Q S, .k6 A E F M Q T,
  .k6 A E F Q S T, .k6 A E J K Q T, .k6 A F J M O Q, .k6 A F J M Q R, .k6 A F J Q R S, .k6 A F K Q R S, .k6 A F M O Q S, .k6 A F M O R S,
  .k6 A F M Q R S, .k6 A F Q R S T, .k6 A G I J S T, .k6 A I J M O Q, .k6 A K M O R S, .k6 A K O R S T, .k6 A K Q R S T, .k6 A M Q R S T,
  .k6 B D E F I J, .k6 B D E F J K, .k6 B D E F K M, .k6 B D E F K O, .k6 B D E F K Q, .k6 B D E F K S, .k6 B D E F K T, .k6 B D E F L Q
]
private def sp29 : List (OrigSpec) := [
  .k6 B D E F M O, .k6 B D E F M Q, .k6 B D E F M R, .k6 B D E F M S, .k6 B D E F M T, .k6 B D E F O Q, .k6 B D E F O T, .k6 B D E F Q R,
  .k6 B D E F Q S, .k6 B D E F Q T, .k6 B D E F R S, .k6 B D E F R T, .k6 B D E F S T, .k6 B D E G I J, .k6 B D E G I K, .k6 B D E G I M,
  .k6 B D E G I O, .k6 B D E G J K, .k6 B D E G J M, .k6 B D E G J Q, .k6 B D E G K M, .k6 B D E G K Q, .k6 B D E G L M, .k6 B D E G L O,
  .k6 B D E G O Q, .k6 B D E I J M, .k6 B D E I J Q, .k6 B D E I K M, .k6 B D E I K Q, .k6 B D E J K M, .k6 B D E J K O, .k6 B D E J K Q
]
private def sp30 : List (OrigSpec) := [
  .k6 B D E J M Q, .k6 B D E J O Q, .k6 B D E L O Q, .k6 B D E M O Q, .k6 B D E M S T, .k6 B D E Q R S, .k6 B D E Q R T, .k6 B D F G I J,
  .k6 B D F J K M, .k6 B D F J K O, .k6 B D F J K Q, .k6 B D F J K S, .k6 B D F J K T, .k6 B D F K M T, .k6 B D F K Q T, .k6 B D F M O Q,
  .k6 B D F M O R, .k6 B D F O R S, .k6 B D F Q R T, .k6 B D F Q S T, .k6 B D F R S T, .k6 B D G I J M, .k6 B D G I J O, .k6 B D G I J Q,
  .k6 B D G I J T, .k6 B D G I K M, .k6 B D G I K O, .k6 B D G I L O, .k6 B D G I O Q, .k6 B D G J K M, .k6 B D G J K Q, .k6 B D G J M Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D G J M T, .k6 B D G J O Q, .k6 B D G M Q S, .k6 B D I K M Q, .k6 B D I M O Q, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J K Q T,
  .k6 B D J K R S, .k6 B D J M O Q, .k6 B D J Q R S, .k6 B D J Q S T, .k6 B D M O R S, .k6 B D M O R T, .k6 B D Q R S T, .k6 B E G I J M,
  .k6 B E G I J Q, .k6 B E G I K M, .k6 B E G J K M, .k6 B E G J K Q, .k6 B E G J K S, .k6 B E I M O Q, .k6 B E I M Q S, .k6 B E I M R S,
  .k6 B E J K O Q, .k6 B E J K Q T, .k6 B E K O R S, .k6 B E M O R S, .k6 B E M O R T, .k6 B E Q R S T, .k6 B F G I J M, .k6 B F G I J Q
]
private def sp32 : List (OrigSpec) := [
  .k6 B F G I K M, .k6 B F G I K O, .k6 B F G I K Q, .k6 B F G J K M, .k6 B F G J K Q, .k6 B F G M O Q, .k6 B F I M O Q, .k6 B F I M Q S,
  .k6 B F I M R S, .k6 B F J K M O, .k6 B F J K M Q, .k6 B F J K M R, .k6 B F J K M S, .k6 B F J K M T, .k6 B F J K O Q, .k6 B F J K O R,
  .k6 B F J K Q R, .k6 B F J K Q S, .k6 B F J K Q T, .k6 B F J K R S, .k6 B F J K S T, .k6 B F J M O Q, .k6 B F J M O R, .k6 B F J M Q R,
  .k6 B F J M Q S, .k6 B F J M Q T, .k6 B F J M S T, .k6 B F J O Q S, .k6 B F J O R S, .k6 B F J O R T, .k6 B F J Q R S, .k6 B F J Q R T
]
private def sp33 : List (OrigSpec) := [
  .k6 B F J Q S T, .k6 B F K M O Q, .k6 B F K M O R, .k6 B F K O Q T, .k6 B F K O R S, .k6 B F K Q R S, .k6 B F K R S T, .k6 B F M O Q S,
  .k6 B F M O Q T, .k6 B F M O R S, .k6 B F M O R T, .k6 B F M O S T, .k6 B F M Q R S, .k6 B F M Q S T, .k6 B F M R S T, .k6 B F O R S T,
  .k6 B F Q R S T, .k6 B G I M O Q, .k6 B G K M O Q, .k6 B J K M O Q, .k6 B J M O R S, .k6 B J M O R T, .k6 B J M Q R S, .k6 B K M O Q T,
  .k6 B K M O R S, .k6 B K M O R T, .k6 B K O R S T, .k6 B K Q R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D F Q R S T, .k6 D G I L O Q
]
private def sp34 : List (OrigSpec) := [
  .k6 D G I L O R, .k6 D G L O R T, .k6 D G L O S T, .k6 D J M O R S, .k6 E F M O S T, .k6 E F Q R S T, .k6 E G I J M T, .k6 E G I J Q T,
  .k6 E G I K M S, .k6 E G I K M T, .k6 E G I K O Q, .k6 E G I K Q R, .k6 E G I K Q T, .k6 E G I K R S, .k6 E G I K S T, .k6 E G I M O Q,
  .k6 E G I O Q T, .k6 E G J K O Q, .k6 E G J K Q T, .k6 E G J M O Q, .k6 E K O R S T, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I J M Q,
  .k6 F G I J O Q, .k6 F G I J Q R, .k6 F G I J Q T, .k6 F G I K M O, .k6 F G I K M Q, .k6 F G I K M R, .k6 F G I K M T, .k6 F G I K O Q
]
private def sp35 : List (OrigSpec) := [
  .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I K Q S, .k6 F G I K Q T, .k6 F G I K R S, .k6 F G I K R T, .k6 F G I L O Q, .k6 F G I L O R,
  .k6 F G I L O S, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I O Q T, .k6 F G J K M Q, .k6 F G J K M S, .k6 F G J K M T, .k6 F G J K O Q,
  .k6 F G J K Q R, .k6 F G J K Q S, .k6 F G J K Q T, .k6 F G J K S T, .k6 F G J L R S, .k6 F G J M O Q, .k6 F G J M Q R, .k6 F G J M Q S,
  .k6 F G J M Q T, .k6 F G J M S T, .k6 F G J O R S, .k6 F G J O R T, .k6 F G J Q R S, .k6 F G J Q R T, .k6 F G J Q S T, .k6 F G K M O Q
]
private def sp36 : List (OrigSpec) := [
  .k6 F G K O R S, .k6 F G K O R T, .k6 F G K O S T, .k6 F G K Q R S, .k6 F G K R S T, .k6 F G M O Q S, .k6 F G M O Q T, .k6 F G M O R S,
  .k6 F G M O R T, .k6 F G M O S T, .k6 F G M Q R S, .k6 F G O R S T, .k6 F G Q R S T, .k6 F I K M O Q, .k6 F I K M Q T, .k6 F I K M R S,
  .k6 F I K M R T, .k6 F I K R S T, .k6 F I M O R S, .k6 F I M O S T, .k6 F I O R S T, .k6 F I Q R S T, .k6 F J K M O Q, .k6 F J K M O R,
  .k6 F J K M Q R, .k6 F J K M Q S, .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K M R T, .k6 F J K M S T, .k6 F J K O Q S, .k6 F J K O Q T
]
private def sp37 : List (OrigSpec) := [
  .k6 F J K O R S, .k6 F J K O R T, .k6 F J K O S T, .k6 F J K Q R S, .k6 F J K Q R T, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J M O Q S,
  .k6 F J M O Q T, .k6 F J M O R S, .k6 F J M O R T, .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q R T, .k6 F J M Q S T, .k6 F J M R S T,
  .k6 F J O R S T, .k6 F J Q R S T, .k6 F K M O Q S, .k6 F K M O Q T, .k6 F K M O R S, .k6 F K M O R T, .k6 F K M O S T, .k6 F K M R S T,
  .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G J Q R S T, .k6 I K O R S T, .k6 J K O R S T
]
private def sp38 : List (OrigSpec) := [
  .k6 J K Q R S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G B F D E, .j44 A I B F D E,
  .j44 A J B D G I, .j44 A J B E D G, .j44 A J B E D I, .j44 A J B E G I, .j44 A J B F D E, .j44 A J B F D G, .j44 A J B F D I, .j44 A J B F G I,
  .j44 A J B G D E, .j44 A J D E G I, .j44 A J D F E G, .j44 A J E F G I, .j35 A J B D E G, .j35 A J B D E I, .j35 A J F D E G, .j35 A J F D G I,
  .j35 A J F E G I, .j35 A K B D E F, .j35 A K B D E I, .j35 A K B D F J, .j35 A K F B E J, .j35 A K F B G J, .j44 A M B D I J, .j44 A M B E D G
]
private def sp39 : List (OrigSpec) := [
  .j44 A M B F D E, .j44 A M B F I J, .j44 A M B G D E, .j44 A M D E I J, .j44 A M D F E G, .j44 A M E J B G, .j35 A M B D E F, .j35 A M B D E J,
  .j35 A M B D F K, .j35 A M B D G L, .j35 A M B G I J, .j35 A M F B E G, .j35 A M F B E K, .j35 A M F B G K, .j35 A M F D E J, .j35 A M F D I J,
  .j35 A M F E G K, .j35 A M K B F J, .j35 A M K D E G, .j35 A O M G I J, .j44 A Q B D I J, .j35 A Q B D E F, .j35 A Q B D F K, .j35 A Q B G I J,
  .j35 A Q F B E G, .j35 A Q F B E J, .j35 A Q F B E K, .j35 A Q F B G K, .j35 A Q F D E J, .j35 A Q F D E K, .j35 A Q F D J K, .j35 A Q F D J M
]
private def sp40 : List (OrigSpec) := [
  .j35 A Q F E J M, .j35 A Q F F J K, .j35 A Q F G I J, .j35 A Q K B F J, .j35 A Q K B F M, .j44 B I E F D E, .j44 B J E G D I, .j35 B J F D E G,
  .j35 B J F D E I, .j35 B J F D G I, .j35 B J F E G I, .j35 B J F F G I, .j44 B K E F F J, .j35 B K F D E F, .j35 B K F D E G, .j35 B K F D E J,
  .j35 B K F D G J, .j35 B K F E G J, .j44 B L F J D E, .j44 B L F K D E, .j44 B L J K D E, .j44 B L J K D G, .j44 B M E G D I, .j44 B M E J D G,
  .j44 B M E J D I, .j44 B M E J D K, .j44 B M E J G I, .j44 B M E K D I, .j44 B M F J D E, .j44 B M F J D I, .j44 B M F K D I, .j44 B M F K E I
]
private def sp41 : List (OrigSpec) := [
  .j44 B M G J D I, .j44 B M G K D I, .j44 B M J K D I, .j35 B M D F J K, .j35 B M E F J K, .j35 B M E G I K, .j35 B M F D E F, .j35 B M F D E G,
  .j35 B M F D E I, .j35 B M F D E J, .j35 B M F D E K, .j35 B M F D E L, .j35 B M F D G I, .j35 B M F D G J, .j35 B M F D G K, .j35 B M F D G L,
  .j35 B M F D I J, .j35 B M F D I K, .j35 B M F D J K, .j35 B M F E G I, .j35 B M F E G K, .j35 B M F E J K, .j35 B M F F J K, .j35 B M F G I J,
  .j35 B M F G I K, .j35 B M F G J K, .j35 B M J D E I, .j35 B M J E G I, .j35 B M J F G I, .j35 B M J F J K, .j35 B M K D E F, .j35 B M K D E G
]
private def sp42 : List (OrigSpec) := [
  .j35 B M K D E I, .j35 B M K D E L, .j35 B M K D F I, .j35 B M K D G I, .j35 B M K D G J, .j35 B M K D G L, .j35 B M K E G I, .j35 B M K F G I,
  .j44 B O E J D I, .j44 B O E K D I, .j44 B O F J D I, .j44 B O F K D I, .j44 B O F M D I, .j44 B O F M D K, .j44 B O G K D I, .j35 B O F D E J,
  .j35 B O F D E L, .j35 B O F D G J, .j35 B O K D E G, .j35 B O K D E I, .j35 B O K D E L, .j35 B O K F G I, .j35 B O M D E F, .j35 B O M D E I,
  .j35 B O M D E L, .j35 B O M D G I, .j35 B O M D G L, .j35 B O M D J K, .j35 B O M F J K, .j44 B Q E F F J, .j35 B Q D D E F, .j35 B Q F D E F
]
private def sp43 : List (OrigSpec) := [
  .j35 B Q F D E G, .j35 B Q F D E J, .j35 B Q F D E K, .j35 B Q F D E M, .j35 B Q F D G J, .j35 B Q F D G L, .j35 B Q F D G M, .j35 B Q F D G O,
  .j35 B Q F D I J, .j35 B Q F D I K, .j35 B Q F D J K, .j35 B Q F D J M, .j35 B Q F D J O, .j35 B Q F D M O, .j35 B Q F E G K, .j35 B Q F E G M,
  .j35 B Q F E I M, .j35 B Q F E J K, .j35 B Q F E M O, .j35 B Q F F J K, .j35 B Q F F M O, .j35 B Q F G J K, .j35 B Q F G M O, .j35 B Q F J K M,
  .j35 B Q F J K O, .j35 B Q J F J K, .j35 B Q K D E F, .j35 B Q K D F M, .j35 B Q K D G L, .j35 B Q K D I M, .j35 B Q K D J M, .j35 B Q K E I M
]
private def sp44 : List (OrigSpec) := [
  .j35 B Q K E I O, .j35 B Q K F I M, .j35 B Q K F I O, .j35 B Q K F J M, .j35 B Q K F J O, .j35 B Q K F M O, .j35 B Q K J M O, .j35 B Q M D E F,
  .j35 B Q M D F K, .j35 B Q M D G L, .j35 B Q M F J K, .j35 B Q M F M O, .j44 B R M Q J K, .j35 B R F D I K, .j35 B R F D I M, .j35 B R O F J K,
  .j35 B R Q D J K, .j35 B R Q D J M, .j35 B R Q E I M, .j35 B R Q F I M, .j35 B R Q F J K, .j35 B R Q F J M, .j35 B R Q F M O, .j44 B T K Q F J,
  .j44 D J E G G I, .j44 D M E G I J, .j44 D M E G I K, .j44 D M E I G L, .j44 D M E J G I, .j44 D M E J G K, .j44 D M E J G L, .j44 D M E J I K
]
private def sp45 : List (OrigSpec) := [
  .j44 D M E J I L, .j44 D M E K G L, .j44 D M E K I L, .j44 D M F J E G, .j44 D M F J E I, .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L,
  .j44 D M F K E I, .j44 D M F K G L, .j44 D M G J I L, .j44 D M J K G L, .j44 D M J K I L, .j35 D M F G I J, .j35 D M F G I K, .j35 D M J G I L,
  .j44 D O E G I L, .j44 D O E I G L, .j44 D O E I I L, .j44 D O E J G L, .j44 D O E K G I, .j44 D O E K G L, .j44 D O E K I L, .j44 D O E M G L,
  .j44 D O E M I K, .j44 D O E M I L, .j44 D O F I G L, .j44 D O F J E I, .j44 D O F J G I, .j44 D O F J G L, .j44 D O F J I L, .j44 D O F K E I
]
private def sp46 : List (OrigSpec) := [
  .j44 D O F K G L, .j44 D O F M G L, .j44 D O G K I L, .j44 D O G K J L, .j44 D O G M I J, .j44 D O G M I K, .j44 D O G M I L, .j44 D O I M G L,
  .j44 D O J K G L, .j44 D O J K I L, .j44 D O J M G K, .j44 D O J M G L, .j35 D O F G I K, .j35 D O M G I J, .j44 D Q I K G O, .j35 D Q F G L O,
  .j35 D Q F I L O, .j35 D Q F I M O, .j35 D Q F J M O, .j44 D R F J G L, .j44 D R G O I L, .j44 D R I K G O, .j44 D R J M G L, .j44 D R J O G L,
  .j44 D R M O G L, .j44 D R M O I L, .j35 D R Q G I J, .j35 D R Q G M O, .j35 D R Q J L O, .j44 E K I J G I, .j44 E M F J G I, .j44 E M F J G L
]
private def sp47 : List (OrigSpec) := [
  .j44 E M F J I L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G J G I, .j44 E M G J I K, .j44 E M G J I L,
  .j44 E M G K I L, .j44 E M J K G I, .j44 E M J K G L, .j35 E M F G I J, .j35 E M F G I K, .j35 E M F G I L, .j35 E M F G J K, .j35 E M F G K L,
  .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L, .j44 E O F K I L, .j44 E O F K I M, .j44 E O F M G I,
  .j44 E O F M G K, .j44 E O F M G L, .j44 E O F M I K, .j44 E O F M I L, .j44 E O G K I L, .j44 E O G K I M, .j44 E O G M I K, .j44 E O G M I L
]
private def sp48 : List (OrigSpec) := [
  .j44 E O I M G L, .j44 E O J K G I, .j44 E O J K G L, .j44 E O J M G I, .j44 E O J M G L, .j44 E O J M I L, .j44 E O K M G I, .j44 E O K M G L,
  .j35 E O F F J K, .j35 E O F G I J, .j35 E O F G I K, .j35 E O F G I L, .j35 E O F G I M, .j35 E O F G J K, .j35 E O K G I L, .j35 E O M G I J,
  .j44 E Q F J M O, .j44 E Q F K G I, .j44 E Q F K G M, .j44 E Q F K I L, .j44 E Q F K I M, .j44 E Q F K I O, .j44 E Q F M G I, .j44 E Q F M I J,
  .j44 E Q F M I K, .j44 E Q F M I O, .j44 E Q F M J K, .j44 E Q G J I K, .j44 E Q G K I M, .j44 E Q G K I O, .j44 E Q G K J O, .j44 E Q G K M O
]
private def sp49 : List (OrigSpec) := [
  .j44 E Q G M I J, .j44 E Q G M I K, .j44 E Q G M I O, .j44 E Q G M J K, .j44 E Q J K G I, .j44 E Q J M G I, .j44 E Q K M G I, .j35 E Q F F J K,
  .j35 E Q F G I J, .j35 E Q F G I K, .j35 E Q F G I M, .j35 E Q F G I O, .j35 E Q F G J K, .j35 E Q F G J M, .j35 E Q F G K M, .j35 E Q F G K O,
  .j35 E Q F G L M, .j35 E Q F G L O, .j35 E Q F G M O, .j35 E Q F I K M, .j35 E Q F I K O, .j35 E Q F I L O, .j35 E Q F I M O, .j35 E Q F J K M,
  .j35 E Q F J K O, .j35 E Q F J L O, .j35 E Q F J M O, .j35 E Q F K M O, .j44 E R F J L M, .j44 E R F K I M, .j44 E R F M G I, .j44 E R F M I K
]
private def sp50 : List (OrigSpec) := [
  .j44 E R F O G I, .j44 E R F O G K, .j44 E R F O I K, .j44 E R F O I L, .j44 E R F O I M, .j44 E R F O J K, .j44 E R F O J L, .j44 E R F O J M,
  .j44 E R F Q G I, .j44 E R F Q G L, .j44 E R F Q I K, .j44 E R F Q I L, .j44 E R F Q I M, .j44 E R F Q I O, .j44 E R F Q J K, .j44 E R F Q J L,
  .j44 E R F Q J M, .j44 E R F Q J O, .j44 E R G O J K, .j44 E R G Q I K, .j44 E R G Q I M, .j44 E R G Q J K, .j44 E R G Q J L, .j44 E R G Q J M,
  .j44 E R G Q K L, .j44 E R G Q K O, .j44 E R J O G K, .j44 E R J O G L, .j44 E R J O I K, .j44 E R J Q G I, .j44 E R J Q G K, .j44 E R J Q I K
]
private def sp51 : List (OrigSpec) := [
  .j44 E R J Q K M, .j44 E R M O I L, .j44 E R M O K L, .j44 E R M Q G L, .j35 E R F G I K, .j35 E R F G I Q, .j35 E R F I K M, .j35 E R F I K Q,
  .j35 E R F J K Q, .j35 E R F L M Q, .j35 E R Q G I K, .j35 E R Q G J M, .j35 E R Q J K M, .j35 E S F G I J, .j35 E S F G I M, .j35 E S F G I Q,
  .j35 E S F G O R, .j35 E S F I K Q, .j35 E S F I K R, .j35 E S F I O R, .j35 E S F J K M, .j35 E S F J K R, .j35 E S F J O Q, .j35 E S F J O R,
  .j35 E S F K O R, .j35 E S F M O R, .j35 E S M G I K, .j35 F M G G J K, .j35 F M J G I K, .j35 F M J G I L, .j35 F M K G I J, .j35 F M K G I L
]
private def sp52 : List (OrigSpec) := [
  .j35 F M K G J K, .j35 F O J G I L, .j35 F O K G I J, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L, .j35 F O M G K L,
  .j44 F Q K M M O, .j35 F Q K G I J, .j35 F Q K G I M, .j35 F Q K G I O, .j35 F Q K G J M, .j35 F Q K G J O, .j35 F Q K G M O, .j35 F Q K I M O,
  .j35 F Q K J M O, .j35 F Q M G I J, .j35 F Q M G I K, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M I K O, .j35 F Q M J K M, .j35 F Q M J K O,
  .j35 F Q M J M O, .j35 F Q M K M O, .j35 F Q O G I J, .j35 F Q O G J K, .j44 F R K M M O, .j44 F R M O G I, .j44 F R M O I K, .j44 F R M Q G I
]
private def sp53 : List (OrigSpec) := [
  .j44 F R M Q J K, .j44 F R M Q J O, .j44 F R O Q G I, .j44 F R O Q M O, .j35 F R M G I J, .j35 F R M I K Q, .j35 F R M J K O, .j35 F R M J K Q,
  .j35 F R M J M Q, .j35 F R O G J K, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K,
  .j35 F R Q G J L, .j35 F R Q G J M, .j35 F R Q G M O, .j35 F R Q I K O, .j35 F R Q I M O, .j35 F R Q J K M, .j35 F R Q J K O, .j35 F R Q J M O,
  .j35 F R Q K M O, .j44 F S M Q J R, .j44 F S O Q Q R, .j44 F S O R J O, .j44 F S Q R I L, .j44 F S Q R J K, .j44 F S Q R K L, .j44 F S Q R K O
]
private def sp54 : List (OrigSpec) := [
  .j44 F S Q R M O, .j44 F S Q R M Q, .j35 F S K G J K, .j35 F S K J O R, .j35 F S K M O R, .j35 F S K M Q R, .j35 F S M G J K, .j35 F S M J K M,
  .j35 F S M J K Q, .j35 F S M J O Q, .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K O R, .j35 F S M K Q R, .j35 F S Q G I J, .j35 F S Q G I K,
  .j35 F S Q G I O, .j35 F S Q G J K, .j35 F S Q G J M, .j35 F S Q G J R, .j35 F S Q G K L, .j35 F S Q G M O, .j35 F S Q I K M, .j35 F S Q I O R,
  .j35 F S Q J K M, .j35 F S Q J K O, .j35 F S Q J K Q, .j35 F S Q J K R, .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S Q J O R, .j35 F S Q J Q R
]
private def sp55 : List (OrigSpec) := [
  .j35 F S Q K M O, .j35 F S Q K M R, .j35 F S Q K O R, .j35 F S Q K Q R, .j35 F S Q M O R, .j35 F S R J K M, .j35 F S R J K Q, .j35 F S R J M Q,
  .j35 F S R K M O, .j44 F T Q R J K, .j44 F T Q S G I, .j44 F T Q S M O, .j44 F T Q S M Q, .j44 F T Q S O Q, .j35 F T J Q R S, .j35 F T K G I J,
  .j35 F T K G O Q, .j35 F T K I O Q, .j35 F T K J K M, .j35 F T K J M Q, .j35 F T K J O Q, .j35 F T K M O R, .j35 F T K M O S, .j35 F T K Q R S,
  .j35 F T M G J K, .j35 F T M I O Q, .j35 F T M J K M, .j35 F T M J K Q, .j35 F T M J K S, .j35 F T M J O Q, .j35 F T M J O R, .j35 F T M J Q R
]
private def sp56 : List (OrigSpec) := [
  .j35 F T M J Q S, .j35 F T M K O S, .j35 F T M K R S, .j35 F T M O Q S, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T O Q R S, .j35 F T Q I M O,
  .j35 F T Q I R S, .j35 F T Q J K M, .j35 F T Q J K O, .j35 F T Q J K Q, .j35 F T Q J K R, .j35 F T Q J K S, .j35 F T Q J M O, .j35 F T Q J M R,
  .j35 F T Q J M S, .j35 F T Q J O R, .j35 F T Q J Q R, .j35 F T Q J Q S, .j35 F T Q J R S, .j35 F T Q K R S, .j35 F T Q L O R, .j35 F T Q M O R,
  .j35 F T Q M O S, .j35 F T Q M Q R, .j35 F T Q M Q S, .j35 F T Q M R S, .j35 F T Q O R S, .j35 F T Q Q R S, .j35 F T R J K Q, .j35 F T R J M Q
]
private def sp57 : List (OrigSpec) := [
  .j35 F T R J Q S, .j35 F T S J K M, .j35 F T S J K Q, .j35 F T S J M Q, .j35 F T S J M S, .j35 F T S J Q R, .j35 F T S K M O, .j35 F T S K Q R,
  .j35 F T S M O R, .j35 F T S M Q R, .j44 G M J K I L, .j44 G O J K I L, .j44 G O J M I K, .j44 G O J M I L, .j44 G O K M I L, .j44 G O L M I L,
  .j44 G Q J K I O, .j44 G Q J K M O, .j44 G R I O M O, .j44 G R J O I K, .j44 G R J Q I L, .j44 G R J Q M O, .j44 G R M O I L, .j44 G R M O J L,
  .j44 G R M O K L, .j44 G R M Q I L, .j44 G R M Q J K, .j44 G R M Q J L, .j44 G R O Q J K, .j44 G R O Q J L, .j35 G R Q I M O, .j44 G S J Q M R
]
private def sp58 : List (OrigSpec) := [
  .j44 I O J K K M, .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L M, .j44 I R J K L O,
  .j44 I R J K M O, .j44 I R J M L O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I S J K L O,
  .j44 I S J K M O, .j44 I S J K M R, .j44 I S J K O R, .j44 I S J K Q R, .j44 I S J M L R, .j44 I S J M O R, .j44 I S J M Q R, .j44 I S J Q L O,
  .j44 I S J Q L R, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R L O, .j44 I S K M L O, .j44 I S K M L R, .j44 I S K M O R
]
private def sp59 : List (OrigSpec) := [
  .j44 I S K M Q R, .j44 I S K O M R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q M O, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S K R M O,
  .j44 I S M Q O R, .j35 I S J L M Q, .j35 I S J L O R, .j44 I T J K L O, .j44 I T J K O Q, .j44 I T J K O R, .j44 I T J K R S, .j44 I T K M O Q,
  .j44 I T K M O R, .j44 I T K M O S, .j44 I T K M Q R, .j44 I T K M R S, .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K Q R S,
  .j44 I T K R O S, .j44 I T K S O R, .j44 I T K S Q R, .j44 I T M Q O R, .j44 I T M Q O S, .j44 I T M Q R S, .j44 I T M S Q R, .j44 I T Q R O S
]
private def sp60 : List (OrigSpec) := [
  .j44 I T Q S O R, .j35 I T J M O Q, .j35 I T J O R S, .j44 J R M Q K M, .j35 J R Q K M O, .j44 J S M R K M, .j35 J S K M O R, .j35 J S Q K M O,
  .j35 J S Q M O R, .j35 J T K M O R, .j35 J T K M O S, .j35 J T K O R S, .j35 J T K Q R S, .j35 J T M O R S, .j35 J T Q L O S, .j35 J T S M O R,
  .j44 K R M Q L O, .j44 K R O Q M O, .j44 K S M O L R, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S O Q Q R,
  .j44 K S O R M O, .j44 K S Q R L O, .j44 K S Q R M O, .j35 K S Q M O R, .j44 K T M O O R, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M Q O S
]
private def sp61 : List (OrigSpec) := [
  .j44 K T M Q Q R, .j44 K T M Q R S, .j44 K T M R O S, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q R S, .j44 K T O R R S, .j44 K T Q R M O,
  .j44 K T Q R O S, .j44 K T Q S L R, .j44 K T Q S M O, .j44 K T Q S O R, .j44 K T R S M O, .j35 K T M L R S, .j35 K T M O R S, .j35 K T M Q R S,
  .j35 K T Q L O R, .j35 K T Q L R S, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M O S, .j35 K T S M O R,
  .j35 K T S M Q R, .j44 L T M O R S, .j44 L T O Q R S, .j44 L T O R R S, .j44 M S Q R O R, .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T Q S O R
]
private def sp62 : List (OrigSpec) := [
  .j35 M T Q O R S, .j35 M T S O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.leaf sp34))) (.node (.node (.leaf sp35) (.leaf sp36)) (.node (.leaf sp37) (.leaf sp38)))) (.node (.node (.node (.leaf sp39) (.leaf sp40)) (.node (.leaf sp41) (.leaf sp42))) (.node (.node (.leaf sp43) (.leaf sp44)) (.node (.leaf sp45) (.leaf sp46))))) (.node (.node (.node (.node (.leaf sp47) (.leaf sp48)) (.node (.leaf sp49) (.leaf sp50))) (.node (.node (.leaf sp51) (.leaf sp52)) (.node (.leaf sp53) (.leaf sp54)))) (.node (.node (.node (.leaf sp55) (.leaf sp56)) (.node (.leaf sp57) (.leaf sp58))) (.node (.node (.leaf sp59) (.leaf sp60)) (.node (.leaf sp61) (.leaf sp62))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P J K M,P I O Q,N E F M,N D E I,P Q R S,P R S T,N I K M,P O R S,P M S T,P M Q T],[k A A K,k F M J,k F M M,k E D E,k J I Q,k F Q L,k D E O,k I D I]), ([N F J O,N E F K,P O R S,P Q S T,P O Q T,P G I K,P E G I,P R S T,P Q R S,N I K M,P M S T,N B F J],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D B S,k B B G,k G S M,k A A F,k A K A,k A R B,k A D I,k A A D,k J L K,k J L M,k G B G,k E F M,k G T R,k G T T,k D J T,k A R R,k E R L,k B Q G,k D R J,k B T R,k J Q D,k A S M,k B Q F,k F G L,k E K I,k J R B,k E A D,k A T E,k F R B,k G S S,k D K D,k D S T,k D R D,k A S B,k J G A,k J K S,k G O E,k F O D,k B S J,k J J D,k E S G,k D F T]),
  ([N J K M,N I O R,P G I K,P O Q T,N E F K,P E G I,P E L M,P Q R S,P R S T,P O R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k B B G,k E A D,k E A E,k A A F,k A A D,k F R B,k E F M,k D S T,k B L K,k F F F,k F Q A,k F M Q,k G F S,k G S S,k G S T,k E A J,k D R D,k A G J,k F Q G,k J K S,k B S J,k I A A,k E S G,k D F T]), ([N E F K,N B F J,P R S T,N I K M,P O R S,P M S T,P E G I,P O Q T,P G I K,P Q S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R D,k B F K,k G S M,k D O R,k A A F,k G B G,k A Q G,k E F M,k F M B,k B Q G,k D E O,k B Q F,k A M G,k A O B,k J R E,k A R A,k F M E,k F M J,k F O G,k E D B,k E D E,k B G G,k F Q K,k F Q L,k E B M,k J A M,k E O B,k I A F,k I D I,k D R J]),
  ([P E F K,P E G I,P O Q T,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D O R,k D Q J,k E M I,k E M K,k E M O,k E M G,k I K T,k I T Q,k E B M,k J K T,k J A B,k D J K,k G T R,k I T S,k D R J]), ([N I O Q,P B F K,P O Q T,N I K M,P E G I,N E F K],[k A A G,k A A O,k A A F,k D R J,k E F M,k I A A,k B I J,k F E A,k B I K,k E D J,k B G K]),
  ([P E G I,P G I K,P O Q T,P Q R S,P R S T,P O R S,P M S T,N I K M,P Q S T],[k A A A,k A A G,k A A K,k J R G,k A A F,k J R F,k A E L,k J R I,k J J Q,k B M J,k F B M,k F D B,k E A D,k J G T,k F R B,k J R E,k D O K]), ([P I O Q,N E G I,P O R S,P M S T,P O Q T,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k J J Q,k D K R,k F J K,k B M J,k A O E,k D D O,k D L I,k J G T,k F D B,k F K A,k G B F,k D L L]),
  ([N E G I,N I K M,P R S T,P O Q T,P O R S,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J R K,k A J O,k A A F,k A A D,k D I O,k D L G,k D M R,k E F M,k A O K,k B I J,k B I K,k D J J,k B G K,k A O I,k E D J,k F L E,k F M Q,k E A J,k E M D,k F F J,k F Q G,k J O O,k G I A,k G I D,k I L A,k A G B,k A L I,k D D L,k A I O,k A L G,k G G T,k A I L,k B T R,k D M G,k B S O,k F R E,k I T R,k G G K,k E K D,k E I J,k D J Q,k A D D,k F R B,k F T T,k D M E]), ([N I K M,P O Q T,P O R S,P R S T,P Q R S,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J R L,k D Q J,k A A F,k A A D,k J R G,k J R J,k E F M,k B D E,k D F M,k D Q O,k F F F,k F Q A,k F R B,k D O K,k D R D,k D S T,k G F S,k J K S,k G S T,k E S G,k A G J,k B S J]),
  ([N M O R,P I O Q,P O Q T,N E F K,P E G I,N K M R,N J M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k B L O,k E B F,k D Q J,k A Q B,k D J T,k G T K,k A Q L,k E O B,k J A I]), ([P F K O,P E G K,N F M O,P O Q T,P J O Q,P O R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k F Q G,k A R B,k E A J,k J A M,k F M Q,k E O B,k D S R,k I A G]),
  ([P I O Q,P E G I,P I K M,P O R S,P R S T,P O Q T,P Q S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F G R,k J R G,k E A F,k J J L,k B F J,k D Q J,k A A F,k A Q B,k A D I,k A A D,k B D K,k D J S,k A R A,k B F I,k B B Q,k E O M,k E F M,k B D A,k D S I,k B Q G,k F O G,k D E B,k B Q F,k J R O,k F L O,k F Q K,k J R Q,k D J T,k J M B,k J O O,k F O O,k B K G,k E R M,k F B M,k F G I,k F G E,k D F L,k J G B,k G B I,k D T G,k B S J,k G Q R]), ([P M O R,P F K O,P O Q T,P O R S,P R S T,P E G I,P G I O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k F I D,k F Q K,k D Q J,k A R B,k I A F,k I B Q,k E O B,k E B M,k J A M]),
  ([P E G I,P O Q T,P O R S,P R S T,P I K M,P Q S T,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J R G,k J R R,k E A F,k D O R,k D Q J,k E A A,k A A F,k D R J,k A R A,k A O D,k E O M,k E F M,k I A A,k A O M,k F O G,k J R S,k F L E,k E B F,k J F G,k G T K,k D E B,k E M R,k I L B,k J R Q,k E B M]), ([P O Q T,P O R S,P R S T,P Q S T,P Q R S,P O S T,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B F J,k E A A,k A A F,k A Q B,k A D I,k A A D,k B F I,k E F M,k B Q G,k B Q L,k B Q O,k J R M,k A Q K,k F L M,k F L R,k A O I,k A Q J,k E A D,k J R T,k F L E,k A Q S,k D K T,k F O G,k F I O,k J O M,k J O O,k E B D,k E A J,k F M Q,k E D J,k I L D,k J E L,k E M R,k E R Q,k F E G,k F Q K,k G O O,k D M E,k J F F,k B S G,k G E F,k G E M,k D D S,k D G F,k G T O])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P G J L,P E G M,P R S T,P Q R S,P J L R,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J F F,k D O R,k A A F,k A O D,k E F M,k I O R,k I E T,k E O F]), ([P J K R,P B M O,P R S T,P O R S,N A B F,P A D E,P E J M,N E F O,N F O R],[k A A B,k A A K,k I G D,k D E Q,k F R L,k F T F,k G L Q,k A B K,k E J S]),
  ([N J M O,P A D E,P J K O,N O Q T,P R S T,P O R S,P J L R,P F M O,P B D G,P J K M,N D E G,P Q R S,N M O R],[k A A A,k A A B,k A A K,k A A M,k E E M,k D O E,k D S B,k E B F,k D I A,k A B O,k E K E,k B A E,k G M I,k A B M,k B A D,k J S B,k E K J,k D D S,k G T O,k D G F,k G E M,k A F F,k E I Q,k A F E,k F E Q,k A B B,k I G E,k J S D,k B T E,k D S A,k J O D,k F A G,k F B O,k D E Q,k F R L]), ([P K R S,P A D E,P F M O,P G K M,P B D G,N K O R,P E G K,P F J M,P J M O,N O Q T,P R S T,N K M O],[k A A B,k A A K,k A A M,k J O D,k B J L,k E F A,k J M M,k F B O,k J B O,k E K K,k I E Q,k I F G,k D G K,k D E Q,k G E O,k F R L,k E I Q]),
  ([P G K R,P J M O,P I K M,P D I K,P O R S,P R S T,N E F O,P E G K,N J O R],[k A A G,k A A J,k A A M,k A A O,k I F S,k I I J,k A A F,k F E Q,k J D L,k E F M,k G G Q,k E O I,k G M Q,k I F J]), ([N D E G,P F M O,P R S T,P O R S,P I K M,N O Q T,P Q R S,N M O R,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A G E,k B T O,k D D J,k D D K,k D D L,k D D M,k D D Q,k B F J,k E A A,k A A F,k A A D,k A G B,k A O E,k F I K,k F I M,k F I O,k I K L,k I K S,k B D D,k I M T,k D S T,k E F M,k B S G,k E A D,k B L O,k J O M,k F O R,k E K J,k F J I,k E A J,k E B D,k J S E,k B G E,k F D D,k F K D,k E B M,k B D T,k B E L,k D G F,k B D R,k E S S,k D E B,k J F A,k J S F,k D I G,k D S A,k J S G,k D G L,k G E O,k A F F,k E I Q,k F E Q,k F R L,k I G D,k D E Q]),
  ([N D E J,P D E G,N G O R,N O Q T,P R S T,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A O,k A G F,k D E Q,k D O R,k D G F,k A O D,k F J Q,k J O D,k E A R,k I G T,k J F L,k E Q G]), ([P G J K,P J K R,P F M O,N M O R,P O R S,P R S T,P D E J,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A O,k B D T,k D O R,k A A F,k A O D,k E F M,k I O I,k F K D,k F E Q,k D O E,k A F F,k G E I]),
  ([P E G J,P D E G,N M O R,P F J M],[k A A G,k A A J,k A A O,k A A F,k E O T,k G B F,k E F M,k D S B,k F D D]), ([P F M O,P I K M,P R S T,N M O R,P O R S,N O Q T,P Q R S,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k J S I,k D K R,k B F J,k A A F,k A Q B,k A O E,k B F I,k E F M,k A Q K,k D K T,k F L M,k A O I,k F I M,k I K L,k D S M,k E A D,k A O T,k B L O,k J S L,k F L K,k E A J,k D L L,k J S J,k F J Q,k E Q M,k J S K,k J O D,k D O D]),
  ([P I K M,N M O R,N E G I,P R S T,P O R S,N O Q T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J S M,k D K R,k E M I,k D K D,k I L E,k I M M,k A O E,k A K B,k E O B,k D D L,k D L K,k J S L,k J J O,k D L L,k J A G]), ([P E G J,P D E G,N M O R,P K M O,P O R S,P R S T,P K O Q],[k A A G,k A A J,k A A K,k A A O,k A A F,k E O S,k G B F,k E F M,k F B O,k D R S,k F F J,k J Q D,k A F K,k F B T,k G F Q,k J E S,k D M E]),
  ([N E G J,N M O R,P R S T,P O R S,P Q R S,P K O Q,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A L Q,k D L L,k D O R,k A A F,k D M E,k A O D,k E M G,k E F M,k F J Q,k E A J,k J Q D,k F J T,k E A M,k J G A,k F Q I,k D J I,k I L O,k A O I]), ([N M O R,N E G I,P R S T,P O R S,P Q R S,N O Q T],[k A A A,k A A G,k A A K,k A A O,k A A Q,k J S O,k D K R,k A A F,k B Q A,k B F K,k E D B,k A O E,k B I G,k E F M,k E D E,k E B F,k F M E,k B L K,k F K D,k J S R,k J S Q,k D D L,k I L A,k J E J,k F Q G,k F G S,k E A J]),
  ([P B F J,P K O Q,P R S T,P O R S,P J K M],[k A A A,k A A K,k F B M,k F B O,k J O O,k E A J]), ([N E G I,P O R S,P R S T,P Q R S,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k J S S,k D K R,k B F J,k F Q K,k F R B,k A O E,k B F I,k I L E,k E A D,k D K T,k D D L,k I L D,k E D J,k J S T,k G B F,k D L L,k F J O,k F J Q,k J O O,k E A J])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P M O R,P K O R,P R S T,P O R S,P E G I,P Q S T,P Q R S,P K O Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k F Q G,k F Q O,k F Q S,k F R B,k J O O,k J Q R,k J Q S,k D M I,k D Q J,k A D I,k E M I,k A A D,k B G J,k E A D,k D J L,k B K I,k F B M,k F M J,k I T T,k J A J,k A Q T,k B K G,k G B G,k J M B,k E M O,k E O B,k E R M,k F G E,k F O O,k I A A,k J G B,k D R J,k D T G,k J R B,k G Q R,k F G I,k B S J,k D F L,k G B I]), ([N G I K,N B F J,P K Q T,N J K M,N M O R,N I K M],[k A A A,k A A G,k A A J,k A A M,k A A O,k B D E,k D A S,k D F M,k D Q K,k A A F,k A A D,k D R D,k G B I,k D S T,k E F M,k F R G,k B S J,k J G A,k G O K,k E T F]),
  ([P D G L,P J M O,P K Q T,P G L M,N F K M,N D E L],[k A A G,k A A J,k A A K,k A A M,k A A O,k G O I,k A G J,k A A F,k A D I,k E M I,k E F M,k E R O,k G S Q,k I L R]), ([P F J M,N D G I,P E G I,N F K O,P O R S,P R S T,P F M O,P J M O,N I J M],[k A A G,k A A J,k A A M,k A A O,k A Q F,k A A F,k A Q M,k E F M,k F M B,k I L R,k D F T,k E M L,k I A A]),
  ([N B F J,N F K O,P E G I,P O R S,P K Q T,P Q S T,N M O R,P B D I,P R S T,P F M O,P B D G,N J K M,N I K M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k J T D,k B F K,k D Q K,k A A F,k A D I,k E M I,k F G L,k E B F,k G B I,k G B J,k D S T,k E F M,k A D G,k J T F,k G D L,k G D M,k G S Q,k D E T,k D I J,k B T B,k I B R,k J G A,k A R G,k F O D,k E G L,k J J D,k I A A,k D F T]), ([N J K O,P E G I,P O R S,P Q S T,P R S T,P Q R S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E A I,k E A J,k E A K,k A A F,k A Q B,k E M I,k A A D,k F F J,k F I B,k F Q G,k J Q D,k J T B,k B M O,k E F M,k I B O,k B L O,k D O K,k D S T,k F L S,k F O E,k B L R,k B G Q,k B K D,k A F K,k A T E,k B F K,k G F O,k G F S,k E B F,k D K D,k J T E,k A I L,k B S J,k B S O,k J T G,k F B T,k F D D,k J G A,k G S O,k D R D]),
  ([P B F J,P J M O,P J K O],[k A A G,k A A K,k A A O,k A A F,k A R E,k F B O,k E F M,k A S D,k B L K,k F D D,k I L G,k A Q S]), ([N F J M,N E F O,P E G I,P R S T,P O R S,P J K O,N B F J,N M Q R,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B F J,k D O R,k D Q J,k A A F,k A Q S,k A R E,k I B G,k A D I,k A A D,k B F I,k G B J,k E F M,k D Q E,k A Q G,k D B K,k G S O,k G S Q,k E R I,k B L K,k F M B,k D R G,k B T B,k G O E,k B I J,k B S J,k G B I,k D F L,k D F T,k F G J,k I E K,k E G O,k J B J,k J D L,k J K B,k I F R,k D G E]),
  ([N G I M,N D G I,P E G I,N E F O,P R S T,P O R S,P G I O,P F I M,N M Q R],[k A A G,k A A J,k A A M,k A A O,k D A B,k D F R,k D F S,k A A F,k E O R,k A Q R,k E F M,k A B R,k B I J,k I E K,k E K K,k J B G,k J D L,k D G E,k I F R]), ([N D G L,N E F O,P R S T,P O R S,N G J M,P J K O,N M O R,P E G I,P F I M,N M Q R,N E F M,N B F J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D S B,k D K D,k B F J,k D I A,k D M I,k D Q J,k A A F,k A R E,k A A D,k I B K,k A Q M,k B F I,k A K R,k E O M,k E F M,k A R D,k B S J,k A I L,k F M B,k I B M,k A K G,k G B I,k A J F,k B S O,k D A A,k D F L,k D F T,k B S R,k A B R,k G T L,k I B J,k J T L,k E T I,k E D B,k E D J,k F G Q,k G S S,k F M E,k D I J,k D R Q,k G T I,k F Q F,k F A G,k I F G,k D J B,k G D G,k E K K,k I G F,k J D L]),
  ([P G I K,P G I M,P R S T,N E F O,P D G I,P O R S,N G J M,P J K O,P E G I,N M O R,N E F M],[k A A J,k A A K,k A A M,k A A O,k G T D,k I B J,k I B L,k G T L,k A R E,k I B M,k E D J,k E D S,k E D B,k A R D,k F M E,k A K G,k D R Q,k G T I,k G S S,k E Q O,k I F G,k F Q F,k G M L,k E O I,k D S G,k J D L,k I G F]), ([N E F Q,N G I K,N J O R,P E I K,P D G K,P G K M,N O Q T,P R S T,P J M O,P G K O,P E G K],[k A A G,k A A J,k A A O,k I E Q,k A A F,k J O D,k E F M,k D R A,k B L D,k I F J,k I I L,k B L B,k G M M,k E Q S]),
  ([N G I M,N E F M,P E G I,P R S T,N M O S,N E F K,N E F O,P E I M,P E I K,P D G L,P O R S,P J M O,P F J M,P E I O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D R E,k A J R,k B Q J,k A M B,k A A F,k A A D,k I B K,k A M J,k I A E,k A K R,k D J G,k D S T,k E F M,k F Q G,k E R A,k I F E,k E A J,k A I D,k E O I,k I B M,k A G J,k J B F,k J D L,k G S T,k J Q I,k I F T,k I G B,k D R B,k D R I,k I G A,k F Q F,k A G Q,k D R Q,k B S O,k F M E,k E T B,k D J D,k J M M,k A J I,k D I G]), ([N F Q T,N G I K,N E F O,P E I K,N K M O,P R S T,P O R S,P J M O,P F J M],[k J D L,k J B O,k I F T,k J M M,k D R A]),
  ([P J M O,N O Q T,P R S T,P O R S,P J K O,P O S T,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F Q S,k F Q Q,k J T J,k J T A,k B F J,k D M I,k D O R,k D Q J,k D T R,k A A F,k A R E,k A A D,k B Q A,k B F I,k A K R,k G B G,k B I G,k D S T,k E F M,k A Q G,k A R D,k A S D,k F O R,k D E J,k F I A,k F M B,k E M K,k B A E,k E M R,k A L A,k D E O,k B A D,k G T M,k G T Q,k E O D,k J T K,k A Q E,k E L J,k F O K,k J T M,k A I O,k A J D,k G M K,k F S F,k J T R,k A A S,k J T O,k B T L,k B D B,k D Q Q,k F E T,k J T S,k E O I,k I F B,k J T Q,k D S R]), ([P E I K,N E F O,P O R S,P R S T,P E G I,P J K O,N J M O,N G I K,N O Q T,N E F Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k A L A,k F Q Q,k D Q J,k D Q Q,k I F B,k D S R,k J O D,k D R A,k I F T,k J B B,k E O B,k G T K,k I A G,k E B F,k F Q K])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D E I,P O R S,P R S T,P J K O,N J M O],[k A A A,k A A B,k A A J,k A A K,k D M I,k E Q I,k G B G,k E B F,k G I L,k F F L]), ([P M O R,N G I K,P R S T,P Q R S,P J K O,P O R S,N J M O,N O Q T],[k A A A,k A A B,k A A J,k A A K,k A A M,k F F L,k F Q K,k F Q Q,k J Q R,k K A B,k J T A,k B F J,k D Q J,k A Q B,k E M I,k A A D,k G I E,k D Q Q,k B F I,k D A R,k D E J,k F R G,k F S A,k I A J,k K A A,k G I K,k E L F,k G L F,k I M D,k F F M,k J O D,k I M R,k D J A]),
  ([N G I K,N O Q T,P R S T,P J K O,N J M O,P Q R S,P O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k F Q Q,k J T A,k K A D,k D Q J,k A Q B,k D Q Q,k E B F,k G T K,k E M R,k E M S,k I M O,k I M D,k D R A,k J O D]), ([P E F M,P J K O,P G I K],[k A A G,k A A J,k A A K,k A A M,k A A O,k E M R,k E M S,k I L D,k I M F,k E D J]),
  ([P O R S,P O R T,P R S T,P O S T,P Q S T,P Q R S],[k A A A,k A A B,k A A K,k A A O,k J S A,k D Q J,k J T A,k J T I,k F M T,k J T T,k B J J,k B J K,k K A B,k K A E,k B L S,k K A F,k G T K,k G T L,k E B F,k E D I,k F Q K,k J Q R,k I A F,k J R B,k D R J]), ([P J K O,P G I K,P Q R S,P R S T,P O R T,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B B G,k D I A,k A O G,k A A F,k A R E,k F M S,k F M T,k A D I,k A A D,k A O E,k E F M,k E F O,k A R D,k D S S,k E D K,k B M Q,k B L M,k E M K,k I L D,k E A R,k B L Q,k E A F,k D J S,k B A E,k E R Q,k F E J,k B G M,k A R A,k A O Q,k F Q L,k G O O,k F O J,k F L G,k B S G,k J E L,k G E M,k D G F,k B E F,k I O Q,k J F J,k F K K,k F E R,k E B O,k G J E,k G R B]),
  ([N G J K,N E G I,N B F J,N J K O],[k A A J,k A A Q,k D L M,k J E K,k G B F,k D D L]), ([P J K M,P G J K,N B F M,P O R T,N J K O,N M Q R,P B D J],[k A A A,k A A G,k A A J,k A A M,k A A Q,k B E E,k G E T,k D I D,k D O T,k E A J,k A A D,k G R I,k A O D,k B S O,k F J L,k G E R,k J M O,k E B J,k F K G]),
  ([N E G I,N M Q R,P Q R S,P R S T,N J M O,P M O R,P O R T,N B F M,N J K O,N G J L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k B F O,k D K R,k D M K,k A A F,k E M I,k A A D,k B G F,k A O E,k B I G,k D J L,k D L D,k A E Q,k B D I,k G B G,k K A J,k A G B,k B S G,k G E Q,k A I R,k B S R,k K A K,k B F L,k E A D,k E B J,k F Q D,k J O T,k I K Q,k F J T,k D D L,k E A M,k E O S,k F Q I,k D L O,k I L L]), ([P G J K,N M Q R,N E F K,P E I M,P E G I,P Q R S,P R S T,P M O R,P O R T,N E F Q,N E F M],[k A A A,k A A B,k D M I,k A K R,k G T O,k I E L,k E A D,k E A M,k F Q D,k F Q I,k G S S,k I D B,k D R G]),
  ([N F K M,N B F J,N I M O,N D E L,P E G I,N E F K,P G L M],[k A A A,k A A B,k A A J,k A A M,k G S S,k G S T,k D Q J,k A A D,k D F Q,k A G J,k G B I,k B S J]), ([P F M O,N E F M,N O R S,N J K O,P O R T,P G I K,P Q R S,P R S T,N J M O],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A S E,k E E O,k B B G,k B F O,k D M K,k A A F,k A A D,k E E L,k A S F,k F E J,k I O A,k J A D,k J D F,k A O E,k B G A,k B G F,k E B O,k B I G,k B A E,k A E Q,k A S O,k E M O,k E O I,k A O M,k F K K,k F Q L,k G B G,k F O S,k F L G,k B E M,k D E L,k K A L,k A M F,k G T L,k I E G,k K A M,k G E K,k E D E,k J G J,k D T I,k B F E,k K A O,k F Q D,k D R M,k F M J,k I F F,k I A S,k I A T,k D R K,k A G J,k J K K,k B S J,k I E J,k G B I,k D F Q]),
  ([P E G I,P J K M,P O R T,P Q R S,P R S T,N E F M,N I M R,N F M O,N O R S,N K M S,P G I K],[k A A A,k A A J,k A A K,k A A M,k A A Q,k D K D,k D K F,k I A F,k G T L,k B B G,k G S M,k A A D,k I A K,k B I M,k B Q L,k D R K,k J I R,k F M L,k J J R,k J G L,k F B M,k J B I,k D T I,k G B G,k E O I,k I A I,k A G R,k A G J,k B S J,k G B I,k D F Q,k D G B,k I E J,k I D E,k J K K,k F Q L,k F M J,k E D E]), ([N B F J,P B F M,P F M Q,P O R T,P D E G,P J K M,N E I L,N E G I,N J K O],[k A A A,k A A G,k A A J,k K A J,k D K R,k D M K,k E A J,k A O E,k G B K,k G B G,k F J L,k B T R,k J M O,k F R E,k E I T]),
  ([N M Q R,P D E G,N E I L,P G I K,P O R T,P J K M,N E G I,N J K O,P Q R S,P R S T,N J M O,P M O R,N G J L,N E F M],[k A A A,k A A G,k A A J,k A A K,k K A L,k D K G,k D M K,k E A J,k A R A,k K A S,k E G T,k F B J,k E D E,k J M O,k F A R,k F D I,k F R E,k E B J,k B T R,k E Q I]), ([P B F J,P J K M,P R S T,P Q R S,N B M Q],[k A A A,k A A K,k F B M,k G L J,k J O Q,k E A M])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P J K M,N E F M,P R S T,N J K O,P G I K,P O R T,N J M O,P Q R S,N O R S,P M S T],[k A A A,k A A G,k A A K,k A A Q,k B J M,k E E I,k E E O,k K A Q,k B B G,k E A L,k F M M,k J M L,k I A K,k I L E,k A O E,k B M R,k B Q L,k B B I,k F J D,k F M L,k B G O,k K A R,k D D L,k K A T,k F F M,k F Q L,k K B A,k K A J,k F J O,k I M B,k J O Q,k E A M]), ([N E G I,P A D E,P K Q T,N J M O,N B K M,P J M Q,N B F J,P Q R S,P R S T,P M O R,P O R T,N M Q R,N J K O,N G J L,N G I L],[k A A A,k A A G,k K A J,k K A L,k D D L,k D K R,k A E T,k E K Q,k A O E,k G B K,k D L O,k F R E,k I L L,k E I M]),
  ([N B F J,N F K M,N O R S,P O R T,N F M O,N E F M,P K Q T,N J M O,N B K M,P J M Q,P Q R S,P R S T,N M Q R,N J K O,P B D G],[k A A A,k A A G,k A A J,k A A M,k A A Q,k D Q G,k D B Q,k B F O,k D M K,k D Q L,k I A K,k I L E,k B G F,k G B G,k G B I,k B B I,k B T R,k D F Q,k K B D,k G S S,k I A F,k E K B,k E K D,k D F T,k I L J,k J A A,k J K K]), ([N E F M,N J M O,P R S T,N O R S,P O R T,P Q R S,N J K O,P G I K,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E O,k K A Q,k K B B,k E M I,k A A D,k A K K,k B F L,k E A D,k E A E,k D J L,k A K J,k F F I,k F Q D,k J O T,k F R D,k F J A,k D K G,k E B J,k B F Q,k A S G,k F O S,k J G J,k D O O,k D T I,k A O A,k I A I,k G F S,k A G J,k B S J,k K B E,k F B T,k G L A,k E A M,k F F K]),
  ([N J M O,P G I K,P O R T,P Q R S,P R S T,N O R S,N J K O,P M S T],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E O,k K B F,k B F O,k A D I,k A A D,k E M S,k E O B,k G F O,k E B O,k I L T,k F F I,k J A O,k E A D,k E R G,k J A J,k G Q O,k J O Q,k B S O,k E A M,k J A K,k J K D,k J K F,k D I Q,k D R K,k G G J,k G Q L,k G L J,k D G E,k F F M,k I M Q]), ([N E G I,N A B F,N E I L,N M Q R,N B J M,N F K Q,N G I L,N I M O],[k A A G,k A A J,k D D L,k D L D,k G F L,k I L J,k F R E,k D M O,k B T R,k G F J]),
  ([P B F J,N M Q R,N F K M,N E I L,N B J M,N G I L,P Q R S,P R S T,N O R S,P J K T,P K Q T,P K R T,P J O R,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F D M,k D O R,k D Q J,k A A F,k A E L,k A R R,k E I E,k F B T,k A D I,k E M I,k E M G,k E F M,k A R Q,k E A M,k J F T,k A D G,k J G A,k E M O,k F E D,k F F K,k D T G,k A B D,k D J I,k K B I,k G T S,k B T D,k E O M,k G S S,k B T Q,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([N J K Q,P E G I,N E F K,N B F J,N D E L,N F K M,N M Q R],[k A A A,k A A G,k A A O,k A A Q,k A A F,k J F T,k E F M,k B O G,k J G A,k D T D,k K A O]),
  ([P E G I,N F K M,N E F K,N B F J,N D E L,N O R S,N I K Q,P Q R S,N M Q R],[k A A G,k A A K,k A A Q,k K B K,k A A F,k F O A,k E F O,k J G M,k J G O,k D T I,k K A O,k B F F]), ([P G I K,N O R S,P R S T,P Q R S,P O R T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K A I,k B B G,k B F J,k D M I,k A O G,k A A F,k A D I,k E M I,k A A D,k B F O,k E A L,k A O E,k B I G,k E B A,k E F M,k E F O,k E B M,k E B O,k B M R,k B Q M,k B Q O,k K B G,k B J L,k B L A,k F F D,k F O J,k J L I,k F Q D,k J O T,k F Q T,k A R T,k G S R,k I K M,k A R R,k E R L,k F J A,k K B J,k A R Q,k G O F,k G B G,k G B T,k E M O,k B S O,k B T R,k K B L,k G D M,k D D L,k K A J,k D I L,k B E K,k F J T,k B E J,k E A M,k J G A,k E K S,k F L A,k D E L,k I D L]),
  ([N J K Q,N G I K,P R S T,P Q R S,P O R T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R D,k B B F,k B F T,k D Q A,k D Q M,k E A M,k A A F,k E M I,k A A D,k J F T,k A O L,k D G F,k B F S,k E M G,k B M K,k F F K,k F Q I,k J M F,k J O Q,k E F M,k D O M,k D T G,k D A T,k D F O,k D L B,k F K S,k A F M,k A T L,k J G A,k F S A,k E O M,k B D F,k G I B,k D J I,k D R K,k J J M,k A R R,k B K G,k A R Q,k E M O,k I A B,k I A D,k A G J,k B T Q,k B S J,k E S R,k G B I,k E I E,k F B M,k A B B,k B E D,k D R O,k B T D,k B D B,k F R D,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([P B F J,N M Q R,P E G I,P O R T,N O R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B R Q,k B S A,k B F J,k D Q J,k D T S,k A A F,k A R I,k F B T,k A D I,k A A D,k B F I,k E F O,k A R G,k J O R,k E R J,k J O T,k E M L,k D T I,k E A D,k A R A,k F B J,k G E B,k E F D,k F A L,k K B M,k I B Q,k D F L,k E B O,k F D M,k A R B,k G Q M,k D J T,k B S J,k J M O,k E S D,k F D I,k E B J]),
  ([P G L O,P D G L,P Q R S,P R S T,P B D J,N M Q R,P A B F,P O R T,P E G I,N O R S,P D G I,N D F J,N D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k F F S,k G Q M,k D Q J,k A A F,k D O O,k B F F,k E F O,k G O E,k F O J,k G R K,k A D Q,k E T M,k G R M,k E B O,k A S S,k I M S,k J B S,k A S R,k E M S,k E O I,k E J D,k G T K,k G G R,k E B J,k A G J,k G J K,k I B B,k E J E,k E Q R,k I G S,k G Q A]), ([N G L O,P O R T,N J Q R,N O R S],[k A A A,k A A B,k A A G,k A A Q,k D T I,k D Q J,k D T S,k B O R,k J G J,k J O R,k J J K,k F I J,k B K R]),
  ([N M Q R,P O R T,P R S T,P Q R S,P E G I,N O R S,P D G I,P A G I,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k K B Q,k D M I,k D Q J,k A R I,k A D I,k A A D,k G B G,k F R Q,k G B I,k F O S,k E R J,k F R G,k B S J,k K B S,k K B R]), ([P O R T,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K A G,k B F J,k D M I,k D Q J,k A A F,k A D I,k A A D,k K B M,k B F I,k E F M,k K B O,k D A R,k D F L,k D K T,k A R I,k E R J,k F O A,k K B T,k F O S,k D Q S,k E M F,k F F M,k F Q L,k K B S,k A D F,k G L J,k G A A,k G B G,k G B I,k E B O,k D E J,k B S J,k I D G,k G Q M,k E O B,k J A O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P D G L,N D E L,P E I K,P R S T,P Q R S,P O S T,P G L O,N F M O,P F O R,N E F Q,N D F K],[k A A A,k A A J,k A A M,k A G J,k G Q R,k I A I,k A T M,k E O B,k J A S,k J A T,k J B D,k E A K,k I G J,k K A F,k D R A]), ([P J K Q,P G L O,P Q R S,N F M Q,N E M Q,N B F J,P O S T,P R S T,N O R S,N B M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D M I,k D O R,k D Q J,k A A F,k A R I,k A D I,k G L F,k A A D,k B F I,k G B G,k A O D,k I L S,k E F M,k A Q I,k A R G,k F O S,k D E J,k I M B,k A F O,k B A E,k F M D,k G L G,k J G J,k D L L,k G I E,k I L E,k D O O,k G B F,k D K L,k G I G,k D D L,k K D B,k B S J,k G B I,k D A A,k D F L,k D G B,k A B R,k I E I,k I D E,k E K I,k J A K,k J B D,k J K F,k I G G,k D G E]),
  ([P G L O,N K M S,P Q R S,N F M Q,P F K M,P J K M,P R S T,N E M Q,P O S T,N O R S,N B M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k B R D,k K B A,k B F J,k D O R,k D Q J,k A D I,k E M J,k A A D,k K D D,k B F I,k A O D,k E A M,k F Q I,k J M F,k J O Q,k A T L,k B K L,k E R M,k F J O,k G Q R,k K A J,k B S J,k I B S,k G B I,k D F L,k D G B,k F G I,k J I R]), ([P M Q R,N O R S,P R S T,P Q R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k F F M,k F I E,k F Q L,k F Q T,k F R D,k J Q T,k D Q J,k E M I,k E A E,k I L S,k D J M,k F M M,k A Q T,k K D E,k D T G,k D T I,k J F T,k J G J,k A R I,k F O S]),
  ([N J K M,N K R T,P O S T,P D G L,N D J K],[k A A G,k D I R,k G O K,k A A F,k J Q E,k D T A]), ([N G L O,P O S T,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D T I,k K D F,k D B I,k D Q J,k D T S,k E A A,k A A D,k D T G,k B D J,k F J F,k J G F,k J L R,k B L J,k J F T,k B B R,k A R I,k B J R,k B G A,k F O S,k F I F,k J G J,k J G I,k F I J,k G A B,k J L O,k E T O,k D B G,k D G Q,k D M B,k G S L,k A D B,k A L I,k B S R,k G A F,k G A T,k I E G,k E J T,k E L S,k E O I,k G L R,k I Q E,k J B L,k D I T,k K D G,k A R A,k I Q D,k J B Q,k J M T]),
  ([N F M O,N D E I,P D G L,P G L O,N E F M],[k A A Q,k I A I,k I A K,k A G J,k A G R]), ([P E G I,P F M O,P O S T,P M O R,P F J M,P Q R S,P I J Q],[k A A A,k A A B,k A A J,k A A M,k D Q J,k E M R,k I E G,k G T K,k E O F,k E O I,k I Q F,k J D G,k E B G]),
  ([P I J Q,P D G L,P J L R,P Q R S,P R S T,P M O R,P O S T,N K M O,P F J M,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A F,k A A D,k B G B,k E Q J,k A O D,k B B T,k I L S,k B F F,k B D L,k E M S,k K D J,k B A I,k K D K,k A G B,k B S G,k G E Q,k G J D,k G L I,k F E K,k F E O,k G M E,k F E R,k B M A,k E J T,k I O R,k I Q F,k B M I,k A B L,k A I S,k D O F,k D S D,k E A R,k E S M,k D L L,k E O T,k B T O,k F T F,k G A D,k D E Q,k I G O]), ([N M O S,N F Q R,P Q R S,P R S T,P M O R,P D G L,P G L M,N E F Q,P F M O,N E G I,P E G J,P J K M],[k A A A,k A A B,k A A J,k A A K,k A A M,k B Q I,k B A I,k B F J,k A R A,k F M F,k A D I,k E M R,k A A D,k B A K,k B F I,k I Q F,k B M A,k E D D,k E R R,k G T O,k D K T,k D O F,k D S D,k B M I,k D G F,k G O O,k E O T,k D S A,k B S G,k B T O,k I G O,k G D D,k G E M,k D E Q,k G L L,k G M E,k F T F,k E J T,k A B L]),
  ([N B F M,N E G I,P D G L,P G L M,P F J M],[k A A A,k A A B,k A A J,k A A M,k G E Q,k A E Q,k D M I,k A A D,k G B G,k B S G,k A G B]), ([P F M O,N E G I,P Q R S,P R S T,P M O R,P D G L,P G L M,P J K M,P J L R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B A I,k D K R,k A R A,k F M F,k B Q B,k A O E,k K D O,k F E K,k F E O,k G K B,k G M E,k B M A,k F E R,k E J T,k B M I,k I Q F,k E A R,k D S D,k I O Q,k D L L,k E O T,k K D M,k B T O,k G A D]),
  ([N E G I,P D G L,P J K M,N M Q R,P Q R S,P R S T,P M O R,P G L M,P J L R,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D Q,k B F J,k D M I,k I L E,k B F I,k A I O,k D B L,k D K T,k A G B,k A D J,k G B G,k E S I,k F B J,k E D E]), ([N E G L,N D E G,P D G L],[k A G K,k A G J]),
  ([N F M O,P F J O,N M Q R,N O R S,P G L O,P E G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k I A I,k D Q J,k E M S,k I L B,k I M S,k E B O]), ([P B F M,N I J M,P F J M,P Q R S,P R S T,P M O R,P F M O,P O S T],[k A A O,k F E K,k B Q B,k E B G,k G K B,k I Q F,k F E R])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N M O S,P D G I,P E I K,N J Q R,P Q R S,P R S T,P M O R,P F J M,N D F M,N I J M,N I M O,N K M O],[k A A J,k A A M,k A A O,k B Q I,k E B G,k D R E,k B M A,k E D D,k B Q B,k I Q F,k B M I,k G O O,k E O F,k F E R,k D R A,k I F J,k I I Q,k G M L,k G I S]), ([P D G L,N J Q R,P R S T,P J K M,P O S T,P Q R S,P M O R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k J L B,k K D F,k K D I,k B F J,k D Q J,k A A F,k A R A,k A D I,k A A D,k B Q B,k F F T,k B F I,k B F F,k B I G,k E R G,k B O O,k G Q M,k E B D,k K D L,k K D R,k J G K,k E O M,k K D S,k I A R,k K D T,k E M R,k E R Q,k G T K,k G T M,k B G D,k E B J,k K E A,k A I O,k E B O,k G E G,k G E Q,k D E J,k A A T,k K E B,k B T K,k F O K,k J D G,k G R K,k I B B,k E O I,k E Q R,k D E Q,k G Q A,k I F F,k I G S,k E D E,k F E R,k G F G,k G J K,k D A R,k F R G]),
  ([N D E G,P J L R,N B F Q,P B D G,N G M O,N M Q R,P J K M,N E F M,N B F M,N J M O,N E G I],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E F,k D D L,k D I A,k A A D,k J E M,k G E M,k D G F,k G T O,k D D S,k J F K,k G J E,k G J Q,k G R E,k G B E,k B S O]), ([P I K M,N E G I,P O S T,N B F M,N D E L,N J M O,N G M O,N B F Q,P B D G,P J K M,N E F M,N M Q R,P R S T,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K R,k B F J,k D I A,k D M I,k E A A,k G F E,k A A D,k A O E,k B F I,k G B G,k D K T,k D E J,k F I L,k F I O,k J O M,k E B D,k K E E,k G B F,k G E F,k D L L,k D L O,k I A O,k I A Q,k E D J,k A G Q,k F J Q,k B S O,k E A K,k G E R,k J M Q,k E B J,k F K G]),
  ([N E G I,N B F Q,P B D G,N G M O,N M Q R,P J K M,N E F M,N B F M,N J M O,N O R S,N K M S,P O S T,N D E L,P R S T,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K E F,k D K R,k B F J,k G F E,k E D E,k J I M,k A O E,k B O O,k F J L,k E B D,k D L L,k K E E,k G B F]), ([P F Q R,N J M O,P O S T,N E F Q,P J K M,P G I M,N E F M,P B D G,N G M O,N B F M,N O R S,N K M S,N D E L,P R S T,P Q R S],[k A A A,k A A B,k A A K,k G E L,k E L S,k F E R,k K D F,k B F J,k D Q J,k K E G,k B F I,k G T K,k I E J,k D F L,k E B J,k G T L,k E D E,k F M J,k I F F,k J K L,k D A Q,k D G A,k G A R,k I B A]),
  ([P E G I,N D G I,P J K M,P R S T,N M Q R,N F Q R,N E F Q,P G I M,N E F M],[k A A A,k A A B,k A A K,k I G G,k I E J,k B F J,k D G E,k B F I,k J K M,k D F L,k F M J,k G T L,k E D E]), ([N I K M,N B F J,N E G I,N F Q R,P J K M,N O R S,N M Q R],[k A A A,k A A G,k A A K,k A A O,k D L A,k E D E,k D K R,k A A F,k A O E,k E F M,k F J L,k B L K,k K A J,k F I Q,k I Q E,k E D K]),
  ([N G J K,N E G I,N J M O,N B F J,P B D G,N B F M],[k A A B,k A A J,k A A Q,k D G F,k D L L,k G E M,k G B F,k J E M,k D D L]), ([P M O S,P F M O,P J K M,P B D G,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B Q Q,k F E K,k F G B,k J D G,k K D F,k B F J,k D I A,k D M I,k D O R,k D Q J,k A A F,k A Q B,k A R A,k A A D,k B Q O,k G F E,k E O I,k B F I,k A O D,k B I G,k A O F,k A Q E,k F O K,k F M M,k G B G,k G B I,k A O M,k F M A,k D F L,k F L I,k D E L,k D F Q,k A M F,k G E K,k K E I,k K E J,k K E K,k K E L,k B D D,k F I L,k B E E,k I O Q,k G E O,k E A R,k B M Q,k J M S,k F K T,k F K G,k G Q T,k E B J,k B S O,k G E R]),
  ([P G J K,P J K R,N G Q R,N M O S,P F M O,P B D G,P Q R S,P R S T,N M Q R,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k J F J,k B E E,k D I A,k D O R,k A A F,k I M R,k A O D,k E F M,k I O Q,k F K D,k E O F,k F E R,k D O F,k E B G,k A F I,k G J E,k G E I,k D G T,k D E Q,k I E T,k I I D,k G M I,k G I R]), ([N J M O,N E G I,P Q R S,P R S T,P J K R,P M O R,P F M O,P E G J,P B D G,P D G J,N M O S],[k A A B,k A A J,k A A M,k A A O,k D O F,k D S D,k B Q B,k E O T,k G E M,k B T O,k G K B,k G L K,k G M E,k F E R,k E J T,k A B L,k G A D,k F T F,k I G O,k D E Q]),
  ([N E G I,P D K M,N J Q R,P B D K,P G K M,N K R S,N G K L,P B D G,P Q R S,P R S T,P E G J,P F J M,P M O R,P F M O,P O S T,P D G J,N M O S],[k A A A,k A A B,k A A J,k A A M,k A A O,k E A R,k D B I,k B Q B,k K E Q,k E M A,k F D D,k I Q F,k K E A,k G B F,k E L S,k E O F,k G E O,k D E B,k I F J,k D G L,k G F B,k G D I,k I I O,k B T A,k G A I]), ([P F M O,N J Q R,P R S T,P M O R,P O S T,P Q R S,N G Q R,P J K M,N O R S],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k J L B,k K D F,k K E D,k B F J,k D Q J,k A R A,k E M R,k A A D,k B Q B,k B F I,k B S J,k K E M,k B M A,k B Q I,k D J E,k D S O,k E D D,k B M I,k E A R,k K E O,k B D S,k D G F,k D L L,k A I R,k B D R,k A J K,k B S T,k K E R,k G T K,k G T L,k E B G,k D F L,k F D D,k G B I]),
  ([P E G I,P G I M,P J K M,P O S T,N D G I,N M Q R,N F M O,N E F M],[k A A A,k A A B,k A A K,k A A M,k A A Q,k A G A,k I A F,k B F J,k I A K,k D G A,k B F I,k B T R,k D F L,k G T L,k E D E,k J J S,k F M J,k J B I,k J K L,k E K K,k I E J]), ([N B F M,P B D G,P J K M,P O S T,N M Q R,N F M O,P B D I,P B D K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D B T,k G G M,k D D F,k D I A,k D O R,k D Q J,k A R A,k G F E,k G E E,k D J F,k A D O,k G E R,k A O D,k A Q E,k F O K,k G B I,k G E T,k E B J,k F M A,k D F Q,k K E T,k K E L,k B E E,k F J L,k F J Q,k F K G,k D I T,k J M Q])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P G J K,N E I L,P D E G,N M Q R,P B F M,P O S T,P K O Q,P J K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k B E E,k D M I,k D O R,k A O D,k F B A,k F J L,k F J Q,k I M B,k E A K,k J M Q,k E I T,k F K G,k F R E,k E B J,k B T R,k E Q I]), ([N E G I,P B F M,N M Q R,P J K M,P O S T,P J K Q,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B F J,k A R A,k I L E,k B F I,k A L I,k D D L,k D K T,k A L G,k I L D,k E D J,k K F B,k D G F,k D L L,k A G F,k E O T,k G B F,k E Q M,k D S F,k F B J,k F B O,k F D I,k D O B,k J M Q]),
  ([P J M Q,N K M Q,P O S T,P F J M,P B D G,N O R S,P Q R S,P R S T,P E G I,N F M O,P B F M,P F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F O L,k A S I,k B F J,k D Q J,k A Q B,k I L E,k E D E,k A F I,k E M S,k B F I,k E O M,k F E R,k G T L,k B D A,k D F L,k D E B,k G B I,k I A G,k F D I,k D S S,k J M Q,k I Q A,k D Q R]), ([P I J M,P J K Q,P R S T,N M Q R,P B D G,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B F J,k D Q J,k B F I,k E S D,k G T K,k D F L,k E M S,k E O B,k I L T,k I M Q,k J A K,k D G E,k J K F]),
  ([P J K Q,P J K M,P O S T,N O R S,P Q R S,P R S T,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K D F,k D O R,k D Q J,k D T S,k A Q B,k A R A,k A R I,k A A D,k A O D,k A O F,k A Q E,k F O S,k A O O,k K E D,k F L L,k B S J,k K E S,k I L E,k I L F,k A I L,k A J B,k B S O,k B S T,k K F A,k K F D,k K F F,k E B J,k A S I,k K F E,k A F I,k E M S,k F B J,k F E R,k G B I,k I Q B,k K E T,k D F Q]), ([P J K M,P O S T,N O R S,P Q R S,P R S T,P M O R],[k A A A,k K D F,k K F G,k B J O,k E A M,k J L A,k B M D]),
  ([N J K Q,P B F M,P E G I,N M Q R,P G L O,P K M Q,P Q R S,P R S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k D Q A,k D Q M,k E A M,k A A F,k E M G,k E O M,k E M E,k F F K,k E F M,k A F L,k G L D,k J G A,k G F O,k D J I,k D A L,k D K G,k I A I,k I A K,k G B B,k B T Q,k A B B,k B T B,k B T D,k G G E,k D R G,k G K Q,k G K S,k D E L,k F R F]), ([P K Q T,N E G L,P E G I,P B F K,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k D Q J,k A R I,k F B T,k A D I,k A R G,k G B J,k A D G,k E I M,k B T B,k A B D]),
  ([P B F M,P E G I,P M O R,P K M O,P O S T,P Q R S,P R S T,P J M Q,N M Q R,P G L O,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B O T,k K F J,k D Q J,k A A F,k A R I,k B F F,k A R G,k A S I,k F O S,k E M L,k A F I,k E M S,k F E R,k I Q G,k A F B,k D A K,k G S S,k G S T,k K F K,k J Q A,k D K E,k D R E,k E I Q,k J G K,k A B B,k E T R,k B T B]), ([N G I M,P F M O,P G L M,N D F J,P Q R S,P M O R,P O S T,P E G I,N J Q R,N M R S,N M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k D R I,k D R E,k B F J,k D Q J,k A A D,k B I L,k J G G,k J G K,k B F I,k I E G,k K D K,k A F S,k E O F,k E O I,k G O E,k E R D,k I O O,k J B L,k B S J,k E S F,k D F L,k D G A,k I J J,k J K G]),
  ([N K Q T,P J K Q,P Q R S,P R S T,P M O R,N J K M,P E G I,P G L M,P O S T,N E F M],[k A A A,k A A J,k A A K,k A A M,k A A O,k B F L,k E A D,k E A F,k A R I,k A D I,k E M I,k A A D,k B Q B,k J Q A,k J Q B,k F O S,k E R J,k D K E,k E B G,k K F M,k A L K,k G S O,k G T I,k I Q F,k E Q Q,k E O F,k F E R,k I E T,k I F J,k G J S,k D G T,k G M L,k G D F,k B S G]), ([P J K Q,P E G I,N J K M,P M O R,P Q R S,P R S T,P O S T,P G L M,N B F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D M J,k D Q K,k E A D,k A A F,k A Q B,k A R I,k G E E,k B Q B,k A K R,k F R B,k B I G,k A O F,k A R G,k F O S,k K F O,k G T M,k F K Q,k E M L,k B K S,k F B T,k F G T,k J B K,k B K R,k G B G,k B E A,k E O I,k F G F,k J G J,k J G K,k D O O,k D E L,k A O B,k A L J,k G E K,k I E T,k K A O,k F Q E,k D D E,k D R E,k D S D,k G T I,k I F J,k E L I,k F A I,k F T D,k G D J,k B T K]),
  ([P G I M,N D F M,P G L O,P R S T,P E G I,N E F Q,P O S T,P J M Q,P Q R S,N I J M,N B F M,N F K Q,N F K M],[k A A G,k A A J,k A A K,k A A M,k A A O,k I E J,k B B O,k G S S,k A A F,k E M I,k A A D,k A K T,k E M O,k E F M,k G S O,k I E M,k J A F,k A E Q,k I L R,k J A A,k I G G,k D S D,k J K M,k J A E,k D G E,k G Q S,k G B I,k B S J]), ([N F Q R,N F K Q,P I M Q,N I M O,P M O S,P O S T,N D E G,N B F M,P D G I,N L R S,P G L O,N B K Q,N D E L,P I L R],[k A A A,k A A B,k A A J,k A A K,k A A M,k D O R,k D Q J,k E M I,k G K J,k A A D,k E M G,k I G K,k D J I,k A G Q,k A E I,k B S O,k G K M,k G R F,k B S J,k D G R,k G B I,k I G I,k A E Q,k B T Q,k D J L,k J L J,k A R R,k E I E,k A R Q,k F R F,k E K D,k D E L,k I D B]),
  ([P E G I,P O S T,P G L O,N M Q R,P Q R S,P R S T,N O Q T,N J K M,P M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k E E F,k B O T,k B F L,k D O S,k D Q K,k E A D,k A A F,k A D I,k E M I,k E B J,k E M G,k E O M,k B F F,k B I G,k K F L,k D D A,k G E E,k K F Q,k G T M,k E A M,k J F S,k J F T,k J G A,k F F K,k F Q I,k D O L,k J Q J,k D J I,k G K J,k G K K,k A T F,k G E K,k D R B,k A E I,k K F R,k D F Q,k D R E,k D R G,k K F S,k J A F,k E M O,k G S T,k I D B,k K A O,k B T Q,k D E L,k A E Q,k F R F,k D J L,k E I E,k J L J]), ([P B F J,N B F Q,N M Q R,P Q R S,P R S T,N E G I,N B F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A E S,k A E M,k A E Q,k A A F,k G K A,k E M I,k A R F,k B I G,k E F M,k D J O,k G S R,k I K M,k J G A,k J L L,k K B I,k E I E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F J M,P G I M,P R S T,P Q R S,P K M O,P O S T,N M Q R,N B F J,P M O R,N G Q R,N A F Q,N B F Q,N D G L,N E G I,P E I M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k J F O,k D K R,k A A D,k B I F,k A O E,k I K M,k A I L,k D D L,k B S O,k G B F,k G D M,k D L L,k D I K,k D I L,k J Q A,k I L J,k F J T,k F Q I,k E A M]), ([P M O S,P J K Q,N B F J,N B F M,N E G I,P F J M,P O S T,P K M O],[k A A A,k A A G,k F O K,k J Q A,k D K R,k B J K,k A O E,k K A J,k F J T]),
  ([P J K Q,N I M O,N B F J,N B F Q,P K O Q,N J K M,N D F Q,N E G I,N B F M,P F J M,P O S T],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B F L,k D K R,k E A D,k A A D,k E D S,k B I F,k A O E,k K G D,k D I K,k E B G,k F K D,k G R T,k B S S,k G J J,k G O L,k B S O,k G D R,k G D T,k G K D,k G K G,k K A J]), ([N I M O,N B F Q,P Q R S,P R S T,N E G I,N J K M,N D F Q,P O S T,N M Q R,P M O R,N A F Q,N D G L,P F M Q],[k A A A,k A A G,k A A J,k A A O,k A A Q,k D L D,k E E F,k B O T,k A F I,k B F L,k D K R,k D M J,k E A D,k B I F,k A O J,k B L K,k K G A,k B G D,k E B J,k A O E,k A Q A,k G B G,k E B M,k F L L,k D E L,k K G B,k K G E,k B K J,k E A M,k K A J,k F Q I,k A T F,k I L L,k I L R,k I K Q,k D L O,k D D L,k E O S]),
  ([P F Q R,P M O R,P Q R S,P R S T,N E G I,N J K M,P O S T,N M Q R,P G L M],[k A A A,k A A J,k A A K,k A A M,k E L S,k F E R,k F F O,k B A L,k B O T,k D I B,k D M J,k A A D,k B A M,k A F I,k K G A,k G B G,k A G B,k B S G,k G E Q,k K G F,k G R S,k J G A,k B S Q,k A R I,k G J G,k F O S,k J G K]), ([N B F J,P J K Q,N F Q R,N I J M,P K M O,P O S T,P M O R,N E G I,N J K O],[k A A A,k A A G,k A A J,k A A M,k A A Q,k I Q G,k D K S,k K A J,k D M K,k A A F,k A A D,k A O E,k G B G,k B I G,k F J T,k I O Q,k A G B,k I K Q,k J Q A,k J G G,k A I O,k E B G,k D I K,k A I L,k I Q F,k B S O,k G D M]),
  ([P J K Q,P M O R,N F Q R,N I J M,P K M O,P O S T,N E G I,N J K O,P Q R S,P R S T],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k I Q G,k D K S,k K G I,k A A F,k A R I,k A D I,k B Q B,k A O E,k E I A,k F B T,k B I G,k F D O,k E R J,k J Q A,k I K Q,k E B G,k D D L,k F D D,k G O A,k D M F,k I O T,k J F D,k B T F,k E Q A,k F B B,k D L L]), ([P B F J,P M O S,P O S T,P A B F,N A K M],[k A A J,k A A K,k A A M,k F T S,k E I E,k E M I,k J L J,k D J L]),
  ([P O S T,P Q R S,P R S T,P Q R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K D A,k D O R,k D T T,k A A F,k A A D,k B R G,k B R O,k A O D,k E M G,k F R A,k B I G,k E F M,k E F Q,k K D F,k K D I,k K F I,k B F F,k B F L,k E A D,k E A E,k E A F,k K F T,k E B J,k B L M,k K G G,k I Q E,k I Q G,k K G J,k I K Q,k E A M,k J G A,k A L I,k D B L,k D D L,k E M E,k F F K,k F Q I,k D J I,k D L D,k A L G,k D M D,k A D J,k A D E,k A F L,k I L L,k A O I,k I L J,k G K L,k G F Q,k G G F,k I L O,k D I L,k D M O,k A I L,k D M F,k G F R,k B S O,k B T R,k F R E,k K G K,k G B F,k G D M,k D L O,k F O K]), ([N E G I,N F K Q,N B F J,P Q R S,P R S T,N G I L,P K M T,N I M O,N J K O],[k A A A,k A A G,k A A J,k A A M,k A A O,k A L I,k D D L,k D L D,k K A J,k D K R,k D M K,k A A D,k E D S,k A L G,k G B F,k I L J,k B B F,k A O E,k G B G,k F I O,k F J O,k A G R,k B F K,k E A E,k A G Q,k F R D,k B S O,k D I L,k E B J,k G D M,k I L L,k I L R,k D L O]),
  ([N J K M,P F J M,N B F J,N D E L,P E G I,P J L R,P R S T,P Q R S,N J K Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k B F L,k D Q K,k E A E,k E A M,k A A F,k A A D,k J F T,k A Q F,k F R D,k F F K,k F Q I,k E F M,k D T G,k E B J,k G K J,k A T I,k I L Q,k I L R,k K B K,k E M O,k J A A,k J A F,k I G G,k I G Q,k A G T,k B S R,k G K O,k G R K,k B S J,k G B I,k D F Q,k D G E,k I E J,k J K M]), ([P F J M,P E G I,N B F J,P Q S T,P Q R S,P R S T,N F K O,N J K Q,N D E L,P J L R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S B,k K G O,k D Q M,k E A M,k B F J,k A D I,k A A D,k J F T,k A Q T,k B J T,k F Q I,k J O Q,k B F I,k D T G,k E M J,k J M R,k E R M,k I B S,k B R A,k G Q R,k F M M,k B S J,k G B I,k D F L,k D G B,k F G I,k J I R]),
  ([N J K Q,N B F J,P Q S T,P Q R S,P R S T,N O Q T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R L,k D Q M,k E A M,k E A Q,k B F J,k A A F,k E M I,k A A D,k J F T,k F F K,k F Q I,k J M F,k J O Q,k E F M,k D O M,k D T G,k J Q J,k A F M,k A T L,k B K L,k J G A,k B F F,k E B D,k G I B,k I L A,k K G M,k K G Q,k A Q S,k D B Q,k G S O,k J T E,k D F Q,k B S J,k G B I]), ([N F J M,P E G I,P G I K,P Q R S,P R S T,P M O S,P M O R,N J Q R,N B F J,N E F K,N D E L,P G L M,N D F J],[k A A A,k A A G,k A A K,k A A M,k D B Q,k D B R,k D B J,k B B G,k A K A,k A Q S,k F Q S,k F Q T,k A D G,k G B J,k G S Q,k K A O,k K B L,k B T B,k J G G,k I E I,k F O E,k E G M,k J J F,k I O K]),
  ([P I M O,P E G I,P R S T,P G I K,P Q R S,P M O R,P F I M,N K Q R],[k A A J,k A A M,k I Q B,k J G O,k E O F,k I E I]), ([P J K M,N A F Q,N J Q R,P E G I,P A D E,N D G I,N I M Q,P R S T,P K M Q,N E F Q],[k A A B,k A A K,k I F F,k F M J,k D E Q,k J K M,k G A L,k D G E,k I I M])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P F Q R,P E G I,P J K Q,P G I M,N D G I,P R S T,P Q R S,N D G L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k E L S,k F E R,k F G D,k F Q R,k J B D,k J B E,k D F K,k B F J,k D O R,k A A F,k A R I,k A A D,k G A S,k I E J,k E O B,k E O E,k A K T,k B F I,k E F M,k A Q I,k F O S,k F S G,k I B K,k I E L,k D F L,k F M D,k A I L,k D A A,k D B D,k D G F,k G T L,k D G B,k B S O,k A B Q,k A B T,k I D E,k G A O,k F Q L,k D I L,k E D E,k K I A,k D I R,k G T I,k I F K,k A G S,k G J S,k G D K,k D E R,k F R I,k G A J]), ([N E F Q,P G I M,P R S T,P Q R S,N F Q R,P E G I,N D G I,P J K M,P J K Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k I G G,k B F J,k D O R,k E O Q,k A R I,k D A D,k D G E,k B F I,k A Q I,k A B R,k D F L,k F M D,k I E I,k D G B,k J K F,k J A K,k E K I,k I D E,k K E J,k F Q L]),
  ([P E G I,N D G L,P J K Q,P Q R S,P M O R,P R S T,N B F J,P M O S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F Q R,k B F J,k D O R,k D Q J,k A A F,k A R I,k A D I,k A A D,k B F I,k E O M,k D G M,k A R G,k F O S,k E R J,k B S J,k A G I,k E M L,k G B I,k D F L,k K G S,k A Q E,k K G T,k D F Q,k K A O,k K I B,k I Q G,k E A D,k I Q D,k K I D,k E O I,k G L F,k J B I,k F F M,k K F F,k E B J,k A S I,k E M S,k G T L,k E D G,k J K A,k J D K,k D G E,k I F O]), ([N D E G,P J K M,N B F J,P B D G,P M O R,N E G I,P Q R S,P R S T,P E F Q,N G J L],[k A A G,k A A K,k A A M,k A A Q,k B T O,k D D L,k F G D,k D D S,k A R A,k G A D,k I L E,k I Q F,k E J T,k E K E,k G M E,k G T O,k K E L]),
  ([P J K M,P E F Q,P J K Q,N B F J,P B D G,P M O R,N E G I,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k F G D,k D K R,k B F J,k E A A,k E O I,k G L F,k A O E,k G B I,k B F I,k J B I,k F F M,k D F L,k J O M,k K E K,k E B D,k F I L,k I O R,k K I F,k G B F,k D L L,k I M B,k I O Q,k E A R,k J M S,k B A R,k B A S]), ([P E F Q,N D G L,P M O R,P R S T,N B F J,N O R S,P M O S,P J K Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k F G D,k K I E,k D M I,k D O R,k A A F,k A R I,k E G K,k E O I,k G B G,k A O D,k B I G,k A R G,k B S J,k J B K,k E M L,k K I G,k B F L,k E A D,k E A F,k I Q G,k J M G,k J Q B,k I K Q,k I Q E,k E B K,k A I L,k D D L,k K A J,k I O S,k B S O,k G B F,k I O Q,k D L O,k E A R,k J G G,k I Q F,k J D D,k D E L,k G D M,k I F M,k D I M]),
  ([N F Q R,P B D I,N B F J,N M R S,N E F Q,P M O R,N D G J,P J M R,P G J K],[k A A A,k A A B,k A A G,k A A J,k D M I,k D O R,k G B G,k A O D,k I O Q,k I O S,k J G G,k D G G,k D E L,k I Q F,k I G L,k G D M,k D I M]), ([P D E G,N G K M,N M R S,P M O R,P J M R,P J K Q,P G J K,P Q R S,P R S T,N B F J,N E F Q,N D G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k B E I,k B B F,k D I A,k D M I,k D Q J,k A A F,k A A D,k B E G,k F Q M,k A O G,k G B G,k G B K,k B I G,k E Q D,k A O R,k G T G,k F L L,k A G R,k B T R,k A G Q,k F R E,k B S O,k K I J,k E J E,k E L S,k G I R,k G J G,k G K D,k I I F,k J G K,k D E L,k I I B,k D I M,k G D G,k G D S,k G J S,k G A K,k D E Q,k F R R]),
  ([N J K M,P G J K,P R S T,N E G I,P M O R,P J K Q,P Q R S,N B F J,N E F Q,N D G J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B E I,k I E L,k B B F,k B F L,k D I B,k D K R,k E A D,k E A F,k B F J,k E A A,k A A F,k A A D,k B Q B,k B E G,k A O G,k A O E,k B I G,k I F K,k A O R,k F K Q,k F J T,k F L L,k B E Q,k J O S,k J Q B,k E B D,k E B K,k K I K,k B T O,k D D S,k D E B,k D E G,k I O R,k A L T,k E L S,k F E R,k G A M,k G J O,k G M T,k G B E,k B S O]), ([N D E G,N A F Q,N E G J,P I K M,N B F M,P J K M,N E F Q,N E G I,P J L R,P B D G,N M Q R,N B F Q,N J M O,N E F M,N G Q R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A G G,k K E E,k D E G,k B F J,k D I A,k A A D,k E E L,k D E Q,k B F I,k I E T,k G F D,k G M J,k B S M,k D A I,k G B E,k F R J,k G A G]),
  ([P B D I,N I K R,N K M Q,P R S T,N M Q R,P G J M,N B F M],[k A A A,k A A B,k A A G,k E D E,k D I A,k D O R,k G E S,k G E R,k A O D,k D I G,k E B J,k J M S,k F K G]), ([P F Q R,N K M Q,N O R S,P R S T,P G J M,P J K Q,P B D G,P F G M,P Q S T,P J L R,P E I K,N E G J,P J K M,N E F Q,N E G I,P F M Q,P F O Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k A K M,k A Q A,k B S B,k E L S,k F E R,k F Q L,k D K R,k B J D,k E A A,k A A F,k A A D,k F L L,k K G L,k A D A,k A F I,k D O J,k E D E,k A O E,k E F M,k B R Q,k A M T,k G E J,k F K D,k G E K,k K I M,k G I R,k I I A,k I I E,k I I G,k K I O,k A G T,k B T T,k B S O,k B S R,k A G Q,k G Q E,k G E T,k I B D,k I I I,k F T O,k J O E,k D E Q,k D J A,k I I D]),
  ([P G J K,P B D G,N O R T,P J K Q,P R S T,P Q S T,N E F Q,N E G I,P Q R S,N B F J,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k E S O,k B R T,k I E L,k B B F,k D K R,k B F J,k D I A,k D M I,k E A A,k A A F,k A A D,k A O G,k A O E,k G B K,k B F I,k G B G,k E F O,k F J T,k I M B,k I M K,k D E J,k K I L,k J O S,k F Q L,k B E E,k F J L,k I K K,k E B D,k B E B,k K I Q,k I O Q,k I O R,k E A R,k D D S,k F L B,k J M S,k J O E,k E Q B,k F K G,k B F D,k E B J,k I A L,k A G R,k B T R,k A G Q,k F R E,k B S O,k E I T,k G E R]), ([N F Q R,N E F Q,N B F J,N O R T,P R S T,N E G I,P B D G,N G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k B R T,k K A J,k D K R,k B F J,k D L L,k A A F,k I Q E,k G B I,k B F I,k G B F,k B I G,k E F M,k E F O,k E D K,k J O E,k D F L,k B T O,k D D L,k D S A,k I L D,k I K M,k I G O,k I Q F,k D E Q,k K E L,k F R L,k E I Q]),
  ([N D G L,N B F J,P R S T,P Q R S,N O R T,N O Q T,P Q S T,P M O S],[k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R T,k B R L,k K G R,k A A F,k A A D,k B Q K,k B Q E,k A R I,k B I G,k D G M,k B S J,k K I E,k K I I,k F O S,k K I R,k B D S,k D G F,k D L L,k K A J,k K I S,k B D R,k G B F,k E L S,k F E R,k I Q J,k B T O,k D D L,k D E B,k G J B,k A F J,k F J E,k I L E,k J E J,k J F B,k G G S,k J Q J,k A F F,k F M E,k D S J,k D I I,k K E L,k J E O,k B K M,k I F J,k G E O,k F O E,k G M R,k D G L,k G A L,k I I O]), ([N D G I,N B F M,P D G L],[k A A G,k A A J,k A A M,k A A Q,k A I O,k A A F,k A A D,k J E Q,k B S G,k G E Q])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P J M O,P G L O,P R S T,P E G L,N G I L,N L R S,P E I K,P F M Q,P J K Q,P Q R S,P D G L,P M O R,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A I O,k B L F,k D Q J,k A A F,k A R I,k I E F,k A A D,k B Q B,k B F F,k F O S,k I F J,k G S Q,k G M O,k E L J,k F O Q,k I Q F,k E Q Q,k F S F,k F E R,k G T J,k A A S,k A F I,k G I S,k B K B,k F M E,k B T K,k I I Q,k F O E,k I B F,k D R A,k I I R,k G F G,k E D G]), ([N E F Q,N B F M,P Q R S,P R S T,P J K Q,P D G L,N D E I,N O R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J A,k B R T,k B F J,k D Q J,k A A F,k A R I,k G E E,k A A D,k A F T,k A G B,k B F I,k B I G,k E F M,k E F O,k F O S,k G M G,k K D S,k G T K,k I E G,k D E J,k G T M,k I E L,k J G J,k J G K,k D T I,k J Q K,k B G D,k B F F,k I A I,k E B O,k G E Q,k B A E,k A A T,k F Q L,k K J B,k B T K,k E B J,k G R K,k I B B,k A M S,k E Q R,k A M O,k A M R,k G Q A,k I G S,k E L S,k F E R,k G A Q,k G I T,k G J A,k G J K,k A B A,k G M S,k G Q F,k F R G,k B T M,k I F K,k G J T,k D A R,k D R M,k G E D,k G K F,k E D E]),
  ([P M R S,P F J M,N E F M,N O R S,P F O R,N I J M,N F Q T,P R S T,P E G L],[k A A Q,k F O Q,k J D K,k J G I,k B A F,k D T I,k I A I]), ([N J M O,P B F Q,P R S T,P Q R S,N O S T,P D G L,N B F J,N B F M,N F Q T,P F O R,N F Q S,N E Q R,N F Q R,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k B R R,k D B Q,k A F G,k K J A,k J D L,k B F J,k D M I,k D O R,k D Q J,k A A F,k A D I,k G E E,k A A D,k E E Q,k F F M,k B F I,k G B G,k A O D,k G B I,k I O J,k B I G,k A D G,k A F T,k A G B,k A O M,k A A T,k A E A,k K D S,k G T K,k G T M,k I O T,k E B J,k K J E,k B T K,k D D B,k E B K,k A S J,k J D B,k J I L,k D T K,k B F E,k G R K,k I B B,k G S T,k E Q R,k I Q G,k D E Q,k E A D,k G F D,k I J L,k E D G,k G F G,k D A R,k F R G,k F R K,k G L S,k A B E,k E J T]),
  ([N B F M,N B F J,N O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B R R,k B R J,k D M I,k D Q J,k A A F,k A D I,k E M I,k G E E,k A A D,k B R T,k K G R,k G B G,k E F M,k E F Q,k E F R,k A D G,k A R I,k B J E,k E R J,k K I T,k A R G,k A S A,k K J A,k K J D,k E M L,k E M Q,k G B I,k A E B,k A K O,k E O F,k E O G,k E O I,k G I O,k G I Q,k D K B,k B S K,k F A M,k B A D,k I O J,k J B K,k E T O,k E O D,k G S K,k D K L,k K J F,k I Q F,k A Q S,k A R S,k G O E,k D J S,k G B T,k B F E,k J Q B,k D E S,k D T K,k D T F,k J I L,k I F L,k J D B]), ([N G L O,P E G L,P Q R S,P R S T,P D G L,N J Q R,N O S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B R R,k D T K,k D B I,k D Q J,k A A D,k D T J,k F J G,k J G F,k J G J,k A I O,k A L I,k A R K,k G A B,k I E G,k E T O,k E O I,k G S J,k J D B,k J I L]),
  ([N M R S,N F Q R,N O R T,P R S T,N B F J,P Q R S,P B F M,P E G L,P G L O,P F J O,N K M S,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B R T,k B Q R,k B M I,k E D G,k E E G,k B F J,k D O R,k D Q J,k A A F,k E Q F,k A D I,k A A D,k B Q T,k E A R,k B F I,k A O D,k E F M,k E F O,k K D T,k B J G,k I O Q,k E I Q,k E M R,k E R Q,k I O R,k F R Q,k D A R,k G O O,k G T L,k B S G,k K I F,k K I S]), ([N F Q T,P E G L,P Q R S,P R S T,N B F J,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k J D M,k B B E,k K G L,k B F J,k D M I,k D Q J,k E A A,k A A F,k A D I,k B R J,k B R R,k K J G,k B F I,k G B G,k G B K,k E F R,k K G R,k B R T,k E F Q,k D E J,k A E G,k K I T,k A R I,k E R J,k J B K,k I O T,k A R G,k F O S,k J O S,k E M L,k K J I,k B F E,k G O S,k G Q M,k I A B,k G S T,k I Q G,k E A D,k I Q D,k I S G,k K J J,k F E O,k B A I,k I A I,k I L B,k I L E,k K D T,k E O B,k E B O,k E B R,k A L I,k D R B,k F F M,k I Q K,k G L F,k A T M,k I G J,k I G K,k I G M,k I G S,k J A T,k B T R,k D R K,k G Q A,k D R A,k E K T,k K A F,k I A S]),
  ([N F M O,N E F Q,N O R S,P E I O,P E I K,P F K R,P R S T,P Q R S,P E G L,P G L O],[k A A A,k A A J,k A A M,k I A I,k E O B,k J A T,k J B D,k E A R,k I G J,k I G O,k D R A,k I A T,k K A F]), ([P E G L,N B F J,P R S T,P Q R S,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K G L,k K J K,k B F J,k D M I,k A A F,k A D I,k B R J,k B R R,k K J G,k E O I,k B F I,k G B G,k E F M,k E F R,k B A T,k K G R,k B R T,k E F Q,k A E R,k D E J,k K I T,k B B A,k A R I,k E R J,k A R G,k F O S,k A K I,k K J I,k B F F,k G O S,k G Q M,k I A B,k G S T,k A T M,k K J L,k B A F,k G K B,k F E O,k F E R,k I Q F,k I Q G,k I B B,k E A D,k I G R,k I Q D,k J L D,k K J J]),
  ([N B F J,P Q R S,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K G L,k K J M,k D M I,k D T T,k A A F,k B R J,k B R R,k G B G,k F R A,k B I G,k D L T,k E F R,k K G R,k B R T,k E F Q,k D M D,k K I T,k A R I,k A G J,k K D S,k A R G,k A G R,k A D K,k A G D,k G B F,k E M L,k G J D,k D L L,k G T A,k F E R,k K I R,k I Q G,k K I G,k E A D]), ([N J K M,N A D E,P B F J,P F K Q,N A B Q,N M R S,N F Q R,N E G I,P M O R,N J Q R,N D F J,N E J K],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k A M M,k D M S,k D K R,k D M J,k A A F,k A J T,k B Q B,k D O G,k I Q G,k A O E,k B I G,k I O S,k G T A,k I K Q,k B T R,k D A M,k E Q J,k J G K,k D L D,k I O M,k D M Q,k G O B,k G O G,k F D D,k G A E,k D L O,k F R T]),
  ([N A D E,N M R S,P D E G,N F Q R,N E G L,N M Q R,P B F J,P F K Q,N A B Q,P M O R,N J Q R,P J K Q,N E J L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B O T,k B T S,k B F J,k D O R,k D Q J,k A D I,k E Q Q,k B F I,k A O D,k E O M,k E R J,k D K T,k K J Q,k I O K,k A R A,k F B J,k F B L,k F D D,k E D E,k B M I,k D M L,k D O D,k E Q K,k I O Q,k B T R,k D L L,k A L G,k E O T,k J E M]), ([P A B F,P B F J,P Q R S,P R S T],[k A A A,k A A J,k A A K,k A A M,k E I A,k E I E,k E M I,k E A M,k J L L,k E M E,k D J O,k G B A]),
  ([N J K Q,N F Q R,P R S T,P B F J,P Q R S,N O R T,N O Q T,N O Q S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K J S,k D Q A,k D Q M,k E A M,k A A F,k A D I,k E M I,k J F T,k E M G,k A T R,k B M K,k F F K,k F Q I,k J O Q,k E F M,k A D G,k D T G,k J Q J,k A T Q,k G K J,k F B M,k J G A,k A B D,k I K T,k I L A,k B F L,k E A E,k D J I,k E B M,k D R B,k F R D,k G L B,k I G K,k E B J,k G T S,k B T D,k G L A,k B T B,k D J L,k G L E,k K B I,k E O M,k G F K,k K F J,k B T Q,k D R G,k A E I,k G K Q,k F R F,k D E L]), ([N B F M,P A D E,P R S T,P Q R S,N F Q R,N I M O,N K Q T,N A B F,P M O R,P E G I,P B E G,P B F K],[k A A M,k B T J,k A E D,k G F A,k A F A,k A Q O,k I M L,k A Q Q,k J Q B,k A E I,k D R I,k F R F,k D E L,k G L T,k I G L,k E J T,k G A D])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N E F Q,P F M R,P E G I,N M Q R,P B F J,P R S T,P B E G,N E F K,N M R S,N F Q R,P E I M,P E I K],[k A A A,k A A G,k A A J,k A A K,k A A O,k I G G,k I G L,k I G J,k A A F,k A D J,k A E L,k B I T,k D R I,k E F M,k B I S,k G S S,k D G E,k A T J,k F D S,k F E E,k E A D,k D R A,k F B J,k E S I,k E D E]), ([N M R S,P E I M,P E G I,P B F J,P Q R S,P R S T,P A D E,N M Q R,P B E G,N E F K,N F Q R,P E I K,N E F M],[k A A A,k A A B,k A A K,k A A M,k A E D,k D K I,k D Q J,k A K A,k K K B,k E T Q,k G A D,k E B K,k E J T,k G L T,k G M D,k D R I,k G S O]),
  ([N D E I,N E F M,P E G I,P R S T,N M Q R,P B F J,N K Q T,P B F M,P Q R S,P A D E,P B E G,N E F K,N F Q R,N I M O],[k A A A,k A A B,k A A K,k D E L,k D E I,k E A Q,k B F J,k D Q J,k A K R,k B F I,k E T Q,k F A A,k D E J,k E B J,k K K D,k F E O,k J Q B,k I F Q,k D J S,k D R Q,k A Q S,k F B J,k F D I,k E D E,k J M S,k E T S,k D R A]), ([P J K M,P K R S,P R S T,P B F J,P J M Q],[k A A K,k A R A,k F B J,k F D I,k J M S]),
  ([N E G L,P E G I,P R S T,P B F J,P Q R S,P J K Q,N F Q R,P M O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k K J S,k D I A,k D M I,k D Q J,k A E L,k A R I,k F B T,k G K I,k G L J,k A D I,k A A D,k E O M,k A R G,k F D O,k F F M,k A D G,k E R J,k B T Q,k K D S,k E M L,k A B D,k A I F,k B S J,k B T B,k K F F,k E T R,k E B J,k J G K,k A S I,k D F B,k K K A,k E K F,k K K E,k A G L,k F R F,k F S D,k E L A,k A B J,k E J T,k G M A,k G M B,k D O D,k K K F,k D M T,k G T I,k J Q B,k D R I]), ([N G L M,P E G L,P R S T,P Q R S,N J Q R,N O S T,N G M O],[k A A G,k B F E,k A A F,k K J I,k D G M]),
  ([P E G I,N F Q R,P Q R S,P R S T,P B F J,N O S T,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k B R R,k B F J,k B J E,k D Q J,k D T S,k A A F,k A E L,k A R I,k G L J,k E M I,k B R T,k B F I,k E F M,k E F Q,k A R G,k A S A,k F D O,k F F M,k K K G,k E M L,k E M Q,k A J Q,k D K B,k A O S,k I O T,k K K I,k G S Q,k G S T,k A E Q,k F D D,k F D S,k E A D,k F B J,k E D E,k J L R,k D T I,k G T S,k I B B,k K D T,k B A I,k E M R,k G M E,k F E O,k G T K,k G T L,k E J T,k E B J,k E B K,k D A R,k E Q R,k I G R,k F R S,k G A D]), ([P E G L,P J K R,N F Q R,N A B Q,N A B M,N E G I,P G L O,N J M O,P G L M],[k A A B,k A A J,k A A M,k I B B,k E Q E,k B T O,k F T F,k G A D,k D E Q,k I G O]),
  ([P A D E,N A B M,N J M O,N F Q R,P J K R,N G M O,N E G I,N A B Q,N A B J],[k A A A,k A A B,k A A G,k A A M,k A A Q,k D K R,k D M I,k G A D,k A O E,k F S D,k I G O,k I O Q,k D E Q,k D L L,k F T F,k F S B,k I B D,k D D L,k D E K,k I O L]), ([N M R S,N J M O,P B F J,P M O R,P J K Q,N E G I,N F Q R,N G M O,P G L O,P G L M,P Q R S,P R S T,N K M S],[k A A A,k A A B,k A A G,k A A K,k B Q R,k B M I,k D K R,k A R I,k G K I,k G L J,k B Q T,k E A R,k A O E,k A R G,k F D O,k G M B,k I O Q,k E J T,k D L L,k A B J,k A B L,k K K K,k K K L,k A L L,k B T O,k K J R]),
  ([P J K M,N E G I,P B F J,P R S T,P M O R,P J K Q,N F Q R,P Q R S,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K B A,k K J S,k D K R,k B F J,k B J F,k D M I,k D T S,k A R A,k F B J,k F B L,k G F E,k F F M,k A O E,k B F I,k F D E,k B L I,k E D E,k J L R,k A O M,k D K T,k D T D,k D T I,k I O T,k F A R,k I O K,k K K M,k F E O,k B A I,k I L E,k A L I,k D D L,k A L G,k F R E,k B T R,k E Q I,k E Q K,k E B J,k D M L,k K K F]), ([N A D E,N F Q R,N M R S,N E G I,P M O R,P K M O,P Q R S,P R S T,P B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k B T O,k I Q G,k B Q R,k D K R,k B F J,k D M I,k A A F,k A R I,k A D I,k B Q T,k I K O,k B I G,k E B A,k A R G,k F D O,k E R J,k E B K,k I K Q,k E M L,k A L I,k G T A,k G T B,k B T R,k K J R,k E Q J,k E J T,k J G K,k G M D,k D L D,k G O B,k I O M,k D M Q]),
  ([N F Q R,P Q R S,P R S T,P B F J,N O S T,N O Q T,N O Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K J S,k B R R,k D O R,k D Q J,k A A F,k A E L,k B R T,k K J T,k A O D,k B I G,k E F M,k E F Q,k A E K,k A R I,k F B T,k K K J,k F D O,k K K O,k E A D,k E A F,k F D S,k J Q B,k I K Q,k K K Q,k D D L,k F R E,k F A Q,k F B B,k J G K,k D L L,k D L D,k F S B,k G G F,k A B G,k E J K]), ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K G L,k K J O,k D I A,k D Q J,k A A F,k A D I,k E M I,k B R J,k A E L,k K J S,k E F M,k A D G,k B R L,k A B D,k K K R,k F E R,k I Q J,k I T O,k J B D,k A E S,k A F D,k G K A,k E O B,k A S O,k D J O,k G M F,k E A M,k J F T,k J G A,k G T T,k J L L,k B O E,k J O Q,k D T G,k B T D,k E R L,k F D B,k F B M,k G T S,k A I F,k J I A,k E A E,k B T B,k D F F,k F R D,k A E J,k D K G,k A F I,k K G A,k E O M,k G F A,k B T Q,k D R G,k F R F,k G J R,k D E L]),
  ([N M Q R,N G I K,N K Q R,N Q R S,N E F Q,P E G L,P E I K],[k A A G,k E F D,k E F S,k A A F,k I F A,k I E R,k D Q O,k D T A,k J M J]), ([P E G I,N E F Q,N Q R S,P Q R T],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k D K M,k B F J,k D M I,k D Q J,k A D I,k A A D,k E G A,k B F I,k I E G,k E R T,k J F T,k E B S,k G R R,k A R I,k F O B,k F D Q,k J A Q,k A T S,k E D M,k G B G,k E O B,k I E I,k A G O,k D E J,k G T K,k D F L,k J G B,k G B I,k B S J,k A G J,k K K T,k B M B,k F O M,k A T K,k A Q S])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N B F J,P F Q R,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D I A,k D M I,k D O R,k D Q J,k A D I,k E O F,k A A D,k E G A,k B F I,k G B G,k A O D,k G B K,k E R T,k K L A,k F J E,k I F D,k J F T,k D E J,k G R R,k D D L,k B T R,k F O B,k B S O,k G B F,k F R E,k E D M,k E J F,k I D K,k G J G,k F K M,k E B S]), ([P F Q R,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L B,k B F J,k D M I,k E O F,k E G A,k B F I,k K L A,k F J E,k I F D,k J F T,k D K T,k D D L,k A R I,k E I A,k F B R,k F D Q,k E D M,k E B S,k F A T,k E Q J,k F R E,k B T R]),
  ([N A B F,N Q R S,N F Q R,N B F J],[k A A A,k A A B,k A A G,k A A O,k A A Q,k B T G,k B F J,k D Q J,k E G A,k A Q D,k F R Q,k F J E,k I Q L,k D B A]), ([P E I L,N I J M,N Q R S,N F Q R,N E F M],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k A A F,k E M I,k B R F,k I A K,k B I G,k B R E,k I Q R,k G S R,k E F O,k E B G,k I Q F]),
  ([P J K M,N L O S,P I J Q,N Q R S,N F Q R,P K M Q,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D K M,k B F J,k D M I,k D O R,k D Q J,k E A B,k A A F,k A R A,k F B J,k F M I,k I M E,k I Q D,k A A D,k B R F,k E O I,k B F I,k E Q J,k A O D,k I Q O,k A Q T,k K L E,k B Q S,k E M S,k B R E,k D E J,k E I G,k E B K,k E D G,k K L F,k E F O,k G D A,k I O S,k J B Q,k F I L,k I Q F,k A G Q,k D F L,k D S D,k B S O,k E S F,k I Q R,k E T A,k B S J,k I A J,k K D J,k D I F,k D T K,k J M T]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K K S,k B F J,k D O R,k D Q J,k A A F,k A D I,k A A D,k B R F,k E G A,k K L D,k B F I,k A O D,k B R E,k F J E,k J F T,k D F J,k D K M,k I Q M,k E F O,k A R I,k E R J,k F O B,k F O D,k A F R,k E O I,k J G Q,k A R G,k B O D,k E R E,k J B T,k E M L,k E A R,k D S K,k E B S,k I O Q,k J B L,k I L S,k D L L,k I Q S,k J D I,k E Q A,k B Q S,k E E R,k E F D,k D D L,k F I F,k E B K,k K L G,k I J K,k B K E,k D R M,k B L M,k J M J,k I Q E,k D S D,k D T A,k E F R,k D R T,k I Q F,k I Q Q,k G O E,k I A A,k B S J,k E S F,k D F L,k D G A,k I J J,k J K G]),
  ([N F Q R,N Q R T,P M O R,N Q R S,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D O R,k D Q J,k A A F,k A R K,k I Q M,k E G A,k A O D,k A R J,k A S T,k J G Q,k F J E,k I O Q,k A T R,k D S K,k E B S,k D L L,k I L S,k E Q A,k E M S,k I Q S,k D D L,k B Q S,k G T K,k D K I,k B A K,k E F D,k K L G,k B K E,k D R M,k B L M,k J M J,k I Q E,k E F R,k D R T,k J O G]), ([P J K O,P D E G,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k D O R,k F B O,k A O D,k G B F,k F J Q,k D L L]),
  ([N E G I,P O S T,N Q R T],[k A A A,k A A G,k A A K,k A A O,k A A Q,k D K R,k E F J,k E G B,k A O E,k F J E,k J F T,k D D L,k K L K,k E A K,k J O G,k F B R,k F J R,k K A J]), ([N J K O,P O S T,N K Q S,N Q R T,N E F Q,N J K M,P G L M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L L,k B F O,k D M J,k D Q K,k E A K,k E A L,k E A O,k B F J,k A A D,k E E B,k E G B,k B G A,k J O G,k B M T,k B F I,k I E K,k I F D,k I F I,k F B R,k G B G,k A G R,k B T R,k A G T,k B S R,k E T E,k G O K,k B S J,k G B I,k D F L,k D G A,k F G K,k F G O,k J K Q,k J K E,k B I E,k J D O,k D G D,k E K M,k I J D]),
  ([N M O S,N J K M,N E F Q,N K Q S,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k D M J,k D Q K,k B F J,k A A F,k A A D,k E E B,k E F J,k B F I,k D T A,k E F R,k K L L,k K L M,k E O M,k I E K,k F B O,k F M T,k I F G,k G B G,k G T J,k D E J,k K D S,k I F B,k B S J,k B I A,k G B I,k B G T,k D G A]), ([P O S T,P E L M,N K Q S,N Q R T,N E F Q,N J K M],[k A A A,k A A J,k A A K,k A A M,k K L O,k E A D,k E A G,k E A O,k J Q M,k J Q A,k B L T,k B M F,k J D O,k F M T,k E O K,k K L M,k I J I,k D T E]),
  ([P L O S,P K Q R,P E I K,P F J Q,P Q S T,N K Q S,N I J Q],[k A A J,k A A M,k A A Q,k J I F,k J I T,k J D R,k I J F,k E O K]), ([N J K M,N E F Q,P Q S T,N Q R T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B S B,k D M J,k D O S,k D Q K,k E A D,k B F J,k A A F,k A D I,k A A D,k E G B,k A O D,k B F I,k A D G,k F J E,k I F D,k J F T,k A M D,k A R I,k F O D,k A R G,k B O D,k K L O,k A K I,k E A R,k J M J,k B K O,k F B R,k F J R,k F I I,k G B G,k D L L,k A G R,k D E J,k G B F,k A G T,k D E S,k K L R,k D D L,k B S R,k K L Q,k G B J,k E T E,k D T K,k B F F,k I E S,k G O K,k B T B,k B S J,k G B I,k D F L,k F G K,k J J B,k D F Q,k K A O,k G T I,k I T G,k I J G,k E G Q]),
  ([P K Q R,N O S T,N Q R S,N E F Q,P Q S T,P L O Q,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B F J,k D M I,k D O R,k D Q J,k A R A,k A A D,k E G F,k F J E,k I F D,k J F T,k B F I,k A O D,k F M E,k A R I,k B K Q,k F B R,k F O D,k I O F,k F J R,k B K O,k G B G,k E M T,k D L L,k F I I,k A G R,k D E J,k G B F,k I F B,k K L R,k D D L,k B G L,k D T K,k G T K,k I E S,k J G B,k A G J,k F O O,k B S J,k G B I,k D F L,k D F Q,k G T L,k I E J,k E D F,k E D T,k F M G]), ([P D G I,P B D G,P L O Q,P J K M,N Q R S],[k A A A,k A A B,k A A K,k A A Q,k D Q J,k A R A,k E S D,k G B I,k J G B,k F B J,k F D F,k E F D])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P B F J,P D E G,N E I L,N Q R S,P L O Q,N B F G,P J K M],[k A A A,k A A B,k A A J,k A A K,k A A Q,k D M I,k A R A,k E G T,k F B J,k F R E,k E F D,k B T R,k F D F,k E Q I,k J G B]), ([N O S T,P L O Q,N Q R S,P J K M,P K O Q,N E F Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K L T,k B F J,k D I A,k D M I,k D O R,k D T S,k A A D,k F J E,k I F D,k E D M,k B F I,k A O D,k J M I,k D O Q,k D T K,k E Q T,k I E S,k A G Q,k A G J,k B S O,k B S J,k K M A,k D F L,k F A T,k I E I,k I L T,k D D L,k K L K,k K M B,k B J I,k G B F,k G B G,k K A J,k D L O,k B T R,k F J L,k F R E,k E F D,k E I R,k F K E,k G E R,k J G B]),
  ([P G I K,P I K M,N Q R S,P E G I,P J K Q,N E F Q],[k A A J,k A A K,k A A M,k G T L,k I E I,k E M T,k E D M,k I O F]), ([N K M Q,P E I K,P F J M,P O S T,N Q R T,N K Q S,N Q R S,N E F Q],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L L,k E A O,k D Q J,k A Q B,k E F I,k E G A,k I F B,k I F D,k J G D,k E Q K,k K M E,k B T R,k D Q R,k D Q T,k J M Q,k J O G,k I J F,k I O D,k E K M,k E K G,k J D Q,k G T K,k J G B]),
  ([P E I K,N Q R T,P O S T,N E F Q,P J K M,N K Q S,N Q R S],[k A A K,k A A O,k K L L,k A R A,k E G F,k A L A,k K M F,k F M E,k F M G,k I E O,k J Q M,k D S O]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K L I,k B F J,k D M I,k A A F,k B S B,k E F J,k E G B,k J R A,k B F I,k J F T,k E F O,k F O D,k B O D,k E A R,k K L J,k E O F,k K L S,k A R A,k K M D,k K M G,k D E J,k E Q I,k G B G,k J G B,k F B J,k F D F,k E F D]),
  ([P D E I,P F J M,P M Q R,P L O Q],[k A A A,k A A B,k A A J,k A A Q,k D M I,k E Q I,k G B G,k J G B,k F D F]), ([P J M Q,P J K M,P I K M,P F Q R,P M Q R,P R S T,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k B L G,k F Q T,k K M I,k B F J,k D O R,k D Q J,k D T S,k A R A,k A D I,k E O F,k A A D,k B R F,k E G A,k B F I,k A O D,k E L K,k F D F,k F O Q,k I O G,k I T F,k B R M,k F J E,k I F D,k K M J,k F K E,k E M T,k E O J,k E S B,k B R K,k B T R,k D E J,k A I I,k G T E,k I J E,k F S E,k J M D,k D D L,k D T K,k G T L,k G R Q,k D F L,k B S J,k G B I]),
  ([N B D G,P I J M,N O S T,P L O Q,N E F Q,N Q R S,N D E L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k D M I,k D Q J,k D T S,k A D J,k A A D,k F J E,k I F D,k J F T,k E Q I,k B S J,k D B L,k B T R,k A G J,k G T K,k I E S,k E K G,k D T K,k I O F,k J M I]), ([N K M Q,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k E A E,k B F J,k D I A,k D O R,k D Q J,k A A D,k B S D,k E F F,k A R A,k B F I,k A O D,k B R I,k B S E,k D K O,k E F E,k E G B,k B R K,k F J E,k I F D,k J F T,k J G D,k K M J,k K M K,k A G R,k B T R,k J G B,k A G Q,k B B M,k F A O,k K M L,k B S O,k B B K,k E S D,k G E R,k D F L,k K M E,k D D L,k E K R,k F R E,k D L L,k E I R,k I M B]),
  ([P G J K,P K M Q,P M O S,P J K Q,N Q R S],[k A A A,k A A B,k A A G,k D O R,k A O D,k F J L,k F J R,k E A D,k J M J]), ([P B F J,P K M Q,P M O S,P J K Q,N Q R S],[k A A K,k K M O,k F B J,k F B R,k D R M,k J M J]),
  ([N B D G,N J K M,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k D M J,k D Q K,k E A D,k B F J,k A A F,k A D K,k A A D,k B S D,k B F I,k B S G,k B S J,k B S L,k B R I,k B S E,k D T O,k E G B,k J R A,k K D S,k B R K,k F F Q,k I F D,k J F T,k I E S,k E F R,k A M D,k D T I,k D T K,k J M J,k K M Q,k J G F,k G B G,k F O E,k A G R,k B T R,k D E J,k J J E,k A G Q,k A G T,k B S O,k B S R,k E T E,k G O K,k D B E,k D T B,k A D B,k J O J,k F R Q,k I T E,k E J I,k E K L,k G L M,k I J F,k G R O]), ([N J K M,N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k K M R,k D M J,k D Q K,k E A D,k B F J,k A A F,k B S D,k B F I,k B R I,k B S E,k E G B,k B R K,k F J E,k I F D,k J F T,k E F R,k J M J,k K M O,k K M Q,k B K Q,k D L L,k G B G,k G B I,k F O E,k G B F,k B T R,k D F L,k D D L,k F I S,k E D O,k I T E,k E K L,k I J B,k I J G,k J J F,k G T I,k D F Q]),
  ([N E F Q,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M M,k K M S,k B F J,k D M I,k D O R,k D Q J,k A A F,k A A D,k B S D,k B J T,k F B J,k F M G,k F M J,k I F F,k B F I,k A O D,k E F M,k B R I,k E F J,k E G B,k B J R,k G B G,k E E A,k J Q O,k B R B,k D E Q,k F J L,k F M E,k B R K,k F J E,k I F D,k F I F,k D E J,k D L L,k A G R,k B T R,k E B K,k I F A,k I F B,k G B F,k A G Q,k F R L,k B K B,k D I E,k E D I,k B G L,k D D L,k B S O,k F O E,k I T D,k I E J,k E J I,k D F Q,k D R I,k G L M,k G B I,k G L O,k J J E,k B S J,k D T K,k G R F]), ([P R S T],[k A A A,k A A J,k A A K,k A A M,k A A O,k A A Q,k K M I,k K M T,k B S D,k E O F,k B S E,k E G B,k I T I,k I Q M,k J F T,k E A T,k B K S,k B O F])
]
private def rs14 : List (List Lit × List Cid) := [
  ([P J K M,N E F M,N D E I,N I J M,N Q S T,N F Q S,N M S T,P M O S,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k D K J,k B F J,k D Q J,k A R A,k I Q D,k I S G,k A A D,k B A O,k B F I,k A S K,k I S L,k E F G,k E D I,k E F F,k A T A,k E B F,k E B I,k I S M,k F I L,k E B T,k J Q Q,k I T K,k J G I,k D F L,k D T J,k E S F,k K D J,k B S J]), ([N Q S T,N F Q R,N F Q S,N K Q S,N E F K,N K Q T,P F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k E E J,k B O F,k B F J,k D M I,k D O R,k D Q J,k I T J,k A A F,k A D I,k A A D,k D K A,k E A T,k B F I,k A O D,k I O J,k E R J,k A R L,k I R S,k E D A,k A T A,k D L L,k A T B,k D S L,k E B T,k E O J,k E Q A,k E Q J,k I L S,k I M J,k D D R,k E M S,k I T L,k I T M,k G T K,k B R B,k B R K,k E B L,k E F R,k I R T,k K O B,k B K F,k D R M,k B L T,k I S R,k J O J,k I S I,k G S S,k D S E,k D T B,k D R S,k D R F,k I S L,k J O K,k G O E,k E F Q,k B S J,k J G G,k E S F,k I S K,k D F L,k E D Q,k I J B]),
  ([P I M O,N D G I,N F Q S,P O R T,P M O S,N F Q T],[k A A A,k A A B,k A A G,k A A K,k B I Q,k J G R,k B F J,k B I O,k J B M,k B F I,k I R R,k D F L,k D F T,k I R Q,k J K I]), ([N D G I,P M O S,N D F J,N F Q S,N E F K,N F Q T,N I J M,P K M O,N K Q S,N F Q R],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K O A,k I S R,k B F J,k A I E,k A A F,k A K A,k B F I,k B I G,k D F L,k I K Q,k I O K,k E D Q,k I S K,k J G F,k E G E,k J M K,k E B F,k E F Q,k I S L,k K O E,k D F B,k D F Q,k A O I,k G S O,k I S D,k D D L,k D M E,k G O A]),
  ([P M O S,N I J M,N F Q S,N D F J,P K M O,N K Q S,N J Q S,N J Q R,P B D G,N E F K,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K O A,k J L F,k K O F,k E A O,k D I A,k D Q J,k A A F,k B J Q,k A I J,k E S F,k G B I,k E F M,k E S Q,k J G J,k J I I,k E G E,k J M K,k D R D,k D S B,k G O D,k F D D]), ([P F J M,P D E G,N M O R,N G J M,P M R S,N F Q S],[k J S L,k I S M,k D L R]),
  ([N I M O,N M O R,P J K Q,P B D I,N G J M,P M R S,N F Q S,N F K M,N M O S],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k D I J,k D M M,k D Q B,k D R D,k A R I,k A D I,k E D S,k B I F,k A O I,k A R G,k E R J,k I K Q,k E M L,k G S S,k G T A,k D D L,k K O I,k G D M,k G O A,k G O B,k E I A,k D M E,k B T R,k F B D,k F R E]), ([N D G I,P O S T,N F Q T,P M R S,P K O Q,N G I M],[k A A A,k A A B,k A A G,k A A K,k D F S,k B F J,k J G S,k B F I,k J B M,k D F L,k B M T,k F I Q,k B O A,k J I S]),
  ([N J K M,N D G L,P J K Q,N F Q S,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B J Q,k B K A,k B F L,k D I B,k D O S,k D Q K,k E A D,k E A F,k B J E,k A A F,k A R I,k I S J,k J B K,k A D I,k A A D,k D Q I,k A O D,k B I G,k D G M,k E F M,k A R G,k A S A,k A S I,k E R J,k B S J,k I S Q,k B L K,k E M L,k E M Q,k E M S,k A I F,k K O D,k D K B,k J D A,k K O G,k D K E,k E B G,k E F R,k B A A,k F K D,k B R S,k J D E,k J D F,k B O I,k E F T,k I S S,k D A K,k G S T,k G T A,k I K Q,k A I L,k B S O,k K O J,k F J I,k K O K,k E S F,k G B I,k J I J,k E I A,k D F D,k D L F,k A B B,k F B E,k E O M,k B T D,k B T Q,k F A D,k F R F,k D E M]), ([P K O R,N D E G,P E F Q,N E F K,P G L O,P Q S T,P O R T,N K M Q,P O R S],[k A A J,k A A M,k J M B,k E O G,k E O I,k G L F,k I S T,k J D J,k E J R,k I A B,k A K O,k B T Q,k F T E]),
  ([N D E G,N A D E,P J O Q,N F Q S,P O R S,P B F K,N D G L,P G L O,N E F K,N F M O],[k A A A,k A A B,k A A J,k A A K,k A B R,k B T Q,k B F J,k D Q J,k A K A,k D A G,k I A B,k I A I,k B F I,k G T S,k F E B,k I S O,k E A J,k I I K,k K A F,k E Q S,k D A R,k F R S]), ([N E G I,P D G I,N F Q T,P F K M,P M O R,P O R S,N F Q S,P B D G,N D F J,P E G J,N D M O,N I O R],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k A G B,k F Q B,k A K S,k D L I,k B F J,k E S K,k E A D,k A G M,k G B G,k E S L,k G I I,k B F I,k D A M,k E Q M,k A E L,k D M R,k E J O,k D K T,k F R T,k E S J,k F T G,k E D J,k G Q Q,k F B O,k F E B,k D O A]),
  ([P K O R,N I O R,N E F K,P E G I,P E F Q,P G L O,P Q S T,N K M Q,P O R S],[k A A A,k A A B,k A A J,k A A M,k D Q J,k E O G,k E O M,k I S T,k K O M,k I A A,k D R L]), ([P D G I,N D G L,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k A I K,k A I M,k B F J,k D I A,k D Q J,k A A F,k A R I,k A D I,k A F S,k E G K,k E O F,k E O G,k E O I,k E G I,k A J G,k B B J,k A I J,k E F M,k A K D,k A R G,k E R J,k B S J,k I S J,k J B K,k K O L,k I S Q,k B S R,k B D R,k A I B,k E M L,k E S D,k E S E,k E S F,k E S O,k G B I,k A R A,k K O D,k E B M,k J G J,k D L L,k A E L,k F B J,k G E A,k G F E,k A Q T,k F D D,k E T K,k D G O,k E G E,k E B F,k J I K,k E T L,k F E I,k K O Q,k E O M,k K O R,k D E B,k K O O,k D R S,k F B O,k G I L,k D S R,k E J O,k I A G,k F T E]),
  ([P E G I,N K O S,N K M O,N F Q T,N E F M,P G I O,P G I K,N E F O],[k I A F,k G T L,k I B J,k E D D,k E D L,k J D G]), ([P G I L,N M Q S,P G I K,N K M O,P O R T,N F Q T,N F Q R],[k A A A,k A A B,k A A G,k A A Q,k K O A,k E A A,k I O L,k I L E,k E D R,k J D F,k J M A,k E D B,k F I L])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N K O R,P F J M,P M R S,N D G L,N K M O,P Q S T,P E F Q,N D G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k D F K,k E A J,k B F J,k D I A,k D M I,k D O R,k E G K,k E O F,k E O G,k E O I,k E E T,k E F K,k A O E,k A R E,k B F I,k I S I,k J B J,k A Q G,k D F L,k I S F,k I O K,k K A F,k D F T,k E D Q,k A K O,k I S K,k B A D,k J D J,k E A S,k E O D,k B M S,k K O T,k K Q A,k A I L,k A L I,k D D L,k B S O,k A L G,k K L K,k E D J,k F A S,k I L D,k I T B,k K O I,k F K D,k E B F,k E Q I,k G E R,k B T R,k E I Q,k F R E]), ([N E F M,N D G I,P J K M,P K O R,P Q S T,P E F Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k A K O,k D F K,k B F J,k A R A,k E O F,k E O G,k E O I,k A O E,k B F I,k A Q T,k I Q E,k I S G,k J D J,k D F L,k A K E,k I O K,k E D Q,k I S K,k J G F,k E G E,k I S T,k J M B,k F B J,k F I L,k F J L,k J I Q,k K A J,k D F T,k I A A]),
  ([N D G L,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K O S,k B F J,k D O R,k D Q J,k A A F,k A R I,k A D I,k E O F,k E O G,k E O I,k G L F,k B F I,k E M G,k E F M,k A R G,k E R F,k I S J,k J B K,k K O L,k D F L,k A J S,k E M L,k A R A,k F M E,k I Q D,k I O K,k K O D,k A Q T,k E F G,k E D Q,k J D A,k K Q B,k I S K,k K Q D,k J G F,k E M R,k E M S,k E O A,k E G E,k I L E,k A T G,k I L S,k I R L,k D A A,k J M B,k J I K,k I A D,k A B S,k E J R,k D F T,k F T E,k F T G,k I M A,k B T R,k A M K,k G Q Q]), ([P K O R,P E G J,N D F J,N E F K,N I O R,P E F Q,P Q S T,N K M Q,P O R S,P D G L,N J M Q,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k D J R,k J M B,k D M I,k E M R,k E O A,k G L F,k I L E,k I R L,k E J R,k I A D,k F T E,k B T R,k E Q I,k J G B,k D T G,k G Q R,k K O R,k F T G,k D A M,k F R T]),
  ([P E F M,P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q E,k B F J,k D O R,k D Q J,k E A A,k A R I,k A D I,k E M R,k E M S,k E M T,k E O A,k E O B,k E O F,k E O G,k G L F,k E G I,k B F I,k A O D,k A R G,k E R J,k I L B,k A S I,k I L S,k I O B,k I R G,k J A K,k I R K,k I M B,k A T G,k E M L,k E B M,k E D A,k J G J,k D L L,k K O D,k A S Q,k E G E,k J A R,k J B A,k J I K,k K Q F,k D J T,k D R S,k A R B,k I M F,k K A F,k I R J,k J M E,k D A R,k D K T,k D T L,k E O M,k G S A,k K D S,k I Q I,k I I K,k E J R,k E Q S,k F T E,k F R S]), ([N K M Q,P O R T,N I J M,N F Q T,P B D J,N E F M,P E G L,P D G L,N L O R,N F Q S,N M Q S],[k A A A,k A A B,k A A G,k A A K,k A A O,k K O A,k D Q F,k E A A,k A A F,k B S A,k A Q S,k J M A,k B O I,k E F M,k D T L,k E F T,k B F G,k I S M,k I A I,k G S E,k I T B,k E T I,k E B F]),
  ([N K O R,N I J O,N F Q S,N D F J,N F Q T,N E F M,N M Q S,P D G L,N G I K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k D Q Q,k E A J,k B F J,k D M I,k D Q J,k E A A,k A A F,k A A D,k E F K,k A R E,k B F I,k B L J,k E F M,k I S O,k D A R,k D K T,k B O I,k E B Q,k F R G,k E O M,k G T K,k E F T,k K D S,k K Q I,k B L K,k E T D,k F B O,k D A J,k G B G,k D E J,k I A J,k I T B,k D S T,k E B F,k G O E,k G O K,k E L D,k I S L,k I S M,k F M E,k G S E,k J L T,k D T L]), ([P O R S,P F M O,P E G L,N E F K,N F Q S,P K O R],[k A A G,k I T B,k I S T,k A A F,k A T D,k D S T,k G S T]),
  ([P J K M,P J M R,N F Q S,N F Q R],[k A A K,k K O A,k A R A,k I Q D,k I S M,k E F G]), ([N O R S,P E G L,N E F K,N F Q S,N F Q R,N I J M],[k A A A,k A A B,k A A G,k A A K,k A A Q,k K O A,k D O R,k A A F,k E G E,k E G G,k A O D,k J G F,k J G I,k I O Q,k I S K,k K Q L,k D R M,k I Q G,k J O L,k G S T,k D T B]),
  ([N G I K,N F Q T,N F Q S,N K Q S,N J Q S,N E F M,N E F K,N M Q S,N F Q R,N D F J,P D G L,N E F O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K O A,k B B F,k B F J,k D M I,k D Q J,k A Q B,k B F I,k I R O,k D K T,k E O M,k G T K,k I B I,k K D S,k K Q J,k K Q M,k I S T,k J J J,k J M B,k K Q K,k I A B,k I A D,k D K D,k B F G,k D T J,k J L G,k J M K,k D T L,k D F G,k D Q O,k D R M,k I S E,k F B J,k J O A,k G B G,k J B R,k D E K,k J I B]), ([N F M O,P J K M,N K M S,N M Q S,P G I K,N E F M,N L O R,P E G L],[k A A A,k A A B,k A A J,k A A K,k A A Q,k K O A,k I A I,k D M I,k E A A,k I A K,k B F G,k A L F,k D T L,k G T L,k J M A,k J I O,k F B J,k D E K,k G B G]),
  ([P J K M,P E G L,P G I K,N M Q S,N F Q T,N F Q R,N F Q S,N E F M,P D G L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k I O K,k A A F,k I S G,k A D I,k E D Q,k E F M,k I S K,k F M E,k J G F,k E G E,k K Q Q,k E R Q,k I T B,k E D B,k E F B,k G O O,k K Q A,k A I O]), ([P E G L,N F Q S,N E F K,N K Q S,P G I K,N M Q S,N F Q T,N F Q R,N E F M,P D G L],[k A A A,k A A G,k A A K,k A A Q,k K O A,k K Q R,k I O K,k A A F,k B F L,k E A D,k E A F,k E D Q,k B I G,k K Q M,k I S K,k J M K,k J G E,k D S T,k E F T,k G S T,k I S S]),
  ([N J K M,P D E G,P F J M,P M R S,N F Q S,P O R S,N K Q S],[k A A A,k A A G,k A A O,k B F L,k D O S,k E A D,k A A F,k A O D,k J M K,k E F M,k E B F,k K O I,k F K D]), ([N M O R,P D G L,P G I K,N M Q S,N K M O,N F Q T,N F Q R,N E F M],[k A A J,k A A M,k A A O,k E D B,k E F B,k D K D,k A D I,k E E T,k K Q A,k E R Q,k A I O,k G O O])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P E F Q,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q E,k K Q G,k D I A,k D O R,k D Q J,k A A F,k A R I,k A D I,k E O F,k E O G,k E O I,k A K O,k A O D,k B I G,k E F M,k A R G,k E R J,k I O J,k I S J,k J B K,k B A D,k E M L,k A I F,k E D A,k E O D,k K O D,k I S A,k J D A,k J D J,k K Q O,k I O K,k K Q S,k E D Q,k A G J,k D L T,k K D S,k I S K,k G D B,k A J E,k G O E,k A D K,k E O M,k J G E,k J G F,k A D M,k G E Q,k E F T,k D M A,k E G E,k G I J,k G Q J,k K Q T,k I S F,k A Q T,k F F A,k K R A,k E J O,k E T L,k F E I,k F T I,k I L E,k D A E,k A I O,k E S M,k K O Q,k D L L]), ([P D G L,P G I K,N M Q R,P J K M,N E G L,N F M O,N E F M,P G L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A Q,k K D S,k K D J,k D M I,k I L E,k A D K,k G B G,k A I O,k F B J,k E S I,k E D E]),
  ([P D E G,P O R S,N M Q S,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k K L K,k D O R,k D Q J,k E A J,k A O D,k E O M,k J M B,k F B J,k F J L,k K A J]), ([P G I K,N M Q S,P J K M,N E F M,P M O R,N F Q S],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B B G,k I S G,k A A D,k E G I,k B B D,k B Q T,k I O K,k E D Q,k I S K,k J G F,k E G E,k I T B,k I L D,k I L E,k K Q Q,k E D J,k D M A,k K R E,k K R D,k D D L,k B S J,k G T L,k I A F,k E D E,k J I Q,k F B J,k D F T,k G B I]),
  ([P B F J,N M Q S,P O R S,P K O Q,P J K M],[k A A A,k A A K,k F B J,k F B O,k J M B,k E A J]), ([N M Q S,N F Q S,N E F M,P M O R,N E F Q,N J Q R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k E A D,k B F J,k D M I,k D Q J,k E A B,k A Q B,k E E S,k K R F,k B F I,k A O F,k B B D,k D Q O,k D K T,k I S B,k K Q L,k E O M,k G T K,k D E B,k J G I,k E G E,k I T B,k I A G,k D S R,k K R G,k G B G,k D E J,k I A J,k I F A,k D Q Q,k J M B]),
  ([N B F J,N F M Q,N E F M,P O R S,N K Q S,N F M O,P E G J],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k B F J,k D M I,k G B F,k I L E,k B F I,k G B G,k D D L,k D E J,k I A F,k I D G,k D R J,k J J D,k I D I,k D E O]), ([N D E G,N A B J,N I O R,N E F M,N F M O,N F M Q,N J M Q],[k A A A,k A A B,k A A G,k A A O,k A A Q,k D M I,k D Q J,k I L E,k D D L,k G T K,k I A F,k J G B,k D R J,k D T G,k I D I,k I A I,k D E O,k B T Q,k F S D]),
  ([N F Q S,N E F M,P J K Q,P M O R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k E A D,k B F J,k D M I,k D O R,k D Q J,k A R I,k I S J,k A D I,k B Q B,k E G I,k D K Q,k A R A,k B F I,k A O D,k E R G,k I S Q,k A Q T,k K R I,k B A O,k B Q D,k F O O,k B A Q,k B A J,k D K G,k I D F,k I D J,k I M B,k I A K,k I L E,k J G J,k D L L,k E G E,k K R J,k A E L,k F D R,k G F M,k G L J,k J I K,k E J Q,k A B I,k K R K,k E O M,k F S B,k D A M,k D K T,k D L I,k B T R,k F R T,k I L D,k I M A,k F T G,k E D J,k D M R,k F B O,k G Q Q,k D O A,k F E B]), ([P D E I,N F K O,N E G I,P F K Q,P O R S,N K Q S,P F Q S,N O Q S,P B F M,N J M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k B R E,k B F J,k D M I,k A D I,k B F I,k E Q I,k D K T,k E B J,k J G B,k F E L,k E G D,k I L T,k E S A,k J J D,k A I G,k D L I,k G Q Q,k I M A,k D M R]),
  ([P O R S,N E I L,P J K Q,P D E G,P F Q S,P B F J,P J K M,P K O Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k K O A,k K L K,k K R E,k D O R,k D Q J,k A E L,k A R A,k A R I,k E G T,k F B S,k G F E,k G F M,k G L J,k E G I,k E A J,k E A K,k A O D,k E O M,k F D G,k A R G,k F E B,k B M M,k K R M,k B T R,k F R E,k F A O,k F B A,k E B J,k D L L,k E J Q,k F S B,k A B I]), ([P L O R,P B F M,N K M Q,N J Q R],[k A A A,k A A B,k A A G,k A A Q,k K O A,k D Q J,k D T S,k J G J,k E E S,k J L R,k I L S,k F E L]),
  ([P B F J,P D E G,P J K Q,P F Q S,P J K M,N E F M,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k B F J,k D Q J,k A R I,k F B J,k G F E,k E G I,k B F I,k E O M,k F D O,k D K T,k K R Q,k E G E,k F E I,k I A K,k I L D,k K R O,k E D J]), ([P I K O,P O R S,P M O R,P D E G,N G M O,P E I K],[k A A A,k A A B,k A A G,k A A J,k I A O,k B F J,k D Q J,k G E F,k B F I,k E O M,k F E I,k D K T,k I L D]),
  ([P O R S,N D E I,P J K Q,P F G M,P D E G,P G J K,P J K M,N B F G,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k B E I,k B E E,k F L F,k B B F,k B F J,k D I A,k D O R,k A A D,k E G I,k B E G,k B E B,k A O G,k B F I,k A O D,k E Q D,k D E J,k F J S,k I M B,k K R S,k E D J,k F J Q,k K R E,k E A J,k F K F,k F K R,k I A L,k A G R,k B T R,k A G Q,k F R E,k B S O,k E I S,k G E F,k G E R,k G F I,k E B J,k E L R,k F L J,k I D S,k I E A,k J J D,k D E Q,k D E O,k F R R,k I D T,k F T M,k D I O,k G G O]), ([P D E G,P F Q S,P J K Q,P J K M,P M O R,P F G M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k K R R,k D M I,k D O R,k D Q J,k D T S,k E G I,k G B F,k G B G,k A O D,k G B K,k D L L,k B E I,k F J L,k K R T,k F K L,k E G E,k J G J,k J L R,k K R Q,k F L J,k G E F,k I D R])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P L O R,P E I K,N E F Q,N K M O,N E F M,N D E G,N K Q R],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k E A D,k D Q J,k D T S,k B O L,k F J F,k J G M,k E F L,k A R A,k D D L,k G T K,k I E I,k J G B,k D Q O,k F O L,k I F A,k J L R]), ([P K O R,P J M Q,P F J M,P I K Q,P E I K,N K M Q,N L O R,N D J K,P D G L],[k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B J S,k E Q L,k E G E,k K R B,k F M R,k J M B,k G R G,k F O O,k D T G,k D T J,k I F D,k J M O,k J O K,k B T R,k J E A,k I J S,k E K O]),
  ([N G I K,N K M Q,P F Q S,N J M O,N E F Q,N L O R,N M Q R,P J K M,N B F M,N K Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k D Q S,k B F J,k D M I,k D Q J,k A R A,k G F E,k A A D,k B F I,k G B G,k D A R,k D D D,k D F L,k D E J,k F R G,k F R Q,k G F F,k G B I,k G E T,k E B J,k B S I,k B S J,k D A J,k K S D,k D Q Q,k I F B,k D S R,k G R J,k E L E,k G J K,k E F F,k E J G]), ([P J M Q,P I K O,N B F M,P O R S,P M O R,P F Q S,N D E G,N M Q R,P J K M,N E G I,N G M O,N E F M,N J O R,N K M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B O T,k J Q L,k A G E,k B T O,k D D J,k D D K,k B L E,k B F J,k D I A,k E A A,k G F E,k E O G,k A A D,k B L B,k A G B,k A O E,k I L D,k B L F,k B F I,k F I G,k B S G,k J E L,k E B Q,k F K F,k I E M,k J E G,k J M A,k D D S,k E K O,k E B D,k I K I,k I O R,k K E E,k E J E,k F R O,k F S R,k D A I,k G Q G]),
  ([N M Q S,P A B F,N B F M,N J M O,N M Q R,P J K M,N E G I,N G M O,N E F M,P F Q S,N D E G,N K M Q],[k A A A,k A A B,k A A J,k A A M,k A G E,k E F F,k B F J,k E A A,k A A D,k A G B,k E J G,k J M A,k B S G,k E B D,k K E E]), ([N K O Q,N K Q S,N M Q R,P G J L,N B F M,P J K M,N E G I,N G M O,N E F M,P F Q S,N D E G,N K M Q,P O R S,P M O R,N J O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k A G E,k D D L,k B O T,k B L E,k B F J,k D B I,k D I A,k E A A,k A A D,k E D J,k A G B,k I L E,k B L F,k B F I,k K S F,k B S G,k E L Q,k E B J,k F S S,k F T Q,k K S G,k D A I,k G R D,k E S T,k J F I,k J F K,k E D R,k E B E,k J M E,k J O I,k F Q J]),
  ([N K M Q,N M Q R,N B F M,P J K M,P J K Q,N G M O,N E F M,P F Q S,N D E G,P M O R,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k B M E,k D S Q,k E D E,k K R B,k B F J,k D M I,k D O R,k D Q J,k A Q B,k A R A,k G F E,k A A D,k E G E,k B M D,k E B B,k A O D,k A O F,k G B G,k F O I,k K S E,k G T L,k A G B,k B S G,k G E O,k K E L,k F J S,k G T O,k D D S,k D E A,k F K J,k K S I,k B K K,k F J Q,k F I G,k E A J,k E B Q,k F K R,k K A K,k G R A,k B S R]), ([N D G I,N M Q S,P O R S,N E F Q,P E G I,N G I O,N I M O],[k D F T,k D F Q,k J J G,k I E J]),
  ([P K M Q,N L O R,P M O R,P J K Q,N D E G,N B F J,N K M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k K O A,k B J R,k K R B,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A D,k E G E,k A R A,k F M I,k I F F,k B F I,k G B G,k A Q E,k F O I,k D E Q,k D E J,k F L T,k A G G,k E Q R,k I F A,k I E M,k I B D,k D Q O,k J E M,k A G R,k D E K,k D D L,k I B A,k I E I,k K S K,k G B I,k B S J,k A G J,k I B B,k B F G,k D T J,k D T L,k J Q Q,k J J A,k F O D]), ([P D G L,P J O Q,P E G I,N E F O,N E F Q,P O R S,P M Q R,N B F M,P M O R,N K M O,N E F M,N D E G],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K J A,k K D S,k E A D,k B F J,k D M I,k D Q J,k E A A,k A D I,k A A D,k D K K,k E G I,k A R A,k G F E,k B F I,k A K R,k G T K,k F O I,k F O L,k G T O,k J G B,k D T G,k E G B,k I A I,k I B B,k I B F,k B A B,k B A I,k G E I,k G E J,k J E I,k B A G,k B A K,k D E Q,k G Q A,k G Q D,k E O L,k E R S,k I K E,k I K F,k I K G,k D R S,k I F G,k E D J,k J M E,k G R L,k D T L,k D A R,k G S F,k F R G,k F R Q,k G J L,k E J E]),
  ([P E G I,N B F M,P J K Q,N E F M,P M O R,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k E A D,k B F J,k D M I,k D O R,k D Q J,k A A F,k A R I,k A A D,k E G I,k A R A,k G F E,k B F I,k A K R,k A O D,k E O M,k G T K,k B I G,k B B B,k F O A,k A Q E,k G B G,k G T O,k A O M,k G T M,k E O J,k D E J,k D G F,k K S B,k E G E,k K S L,k F L F,k F L T,k K S J,k B G D,k F O L,k E B M,k J G B,k A S Q,k E G B,k A K Q,k K S M,k A I L,k A I Q,k B S J,k B S O,k B S R,k G B I,k G E T,k D A A,k D F L,k A B R,k G T L,k I B J,k I J B,k E D J,k B I B,k D G B,k I D E,k I E D,k I E E,k E L R,k J E I,k G E I,k E K O,k D E Q,k G F D,k I F G,k I K B,k F R I,k D I S,k J I Q,k F T L,k I K G,k D F T,k G G I,k I E K,k D I O]), ([N G K O,N E G J,N B F M,P G K M,N D G K,N D E G],[k A A A,k A A B,k A A J,k A A M,k A A Q,k D E D,k D I A,k A A D,k G Q T,k G F B,k B S O,k G B E]),
  ([N L R S,N B F Q,P B D G,N G O R,P D I L,P G J L],[k A A O,k K O A,k E D R,k E E K,k G S B,k J F M,k G J F]), ([P L R S,N K Q S,P F M O,P G J L,N K O Q],[k A A A,k A A B,k A A G,k A A O,k B F J,k D O R,k E A A,k A A F,k A O D,k J M E,k E F M,k F K B,k F Q J,k E B E,k J O I]),
  ([P D I L,P F Q R,P B D G,N L R S,P G J L,N B F M,P A D E,N E F S,P O R S,N E M O,N D E G],[k A A O,k A A Q,k K O A,k G O R,k G Q I,k E G I,k I J R,k F S R,k K S R,k E J E]), ([N B F M,N E F M,P J K Q,N K M O,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k K S O,k E A D,k B F J,k D I A,k D M I,k D O R,k A Q B,k A A D,k B Q B,k E G I,k A R A,k G F E,k B F I,k A O D,k A O F,k F O A,k G B G,k A O M,k A G B,k D E J,k K S A,k B S G,k B T O,k D D L,k D D M,k K S B,k F J E,k I L E,k J E O,k F J I,k E G E,k K S L,k E G B,k B A E,k B A I,k G E O,k E L Q,k F L F,k F O I,k D E F,k K S J,k J E M,k K E L,k B A K,k J E I,k A L O,k F J S,k G T O,k E K O,k F T O,k D D S,k K S Q,k I K I,k D E Q,k F K R,k G F D,k E A J,k F J Q,k E D J,k K S S,k B G K,k K S T,k B S O,k G B E,k G E S,k F T K,k D A I,k F R J])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P G I L,P B F M,P M O R],[k A A G,k A A Q,k K O A,k F J F,k I L E,k E G E,k F E I]), ([P B F J,N K Q S,N E F M,N F M O,P O R S,N I J Q,P B F M,N I J M,N D E G,P K O Q,P J K M,P J K Q],[k A A A,k A A K,k A A O,k A A Q,k K O A,k K R G,k A R A,k A R I,k F B O,k G F M,k G L J,k E G I,k F D G,k E A K,k E B J,k J G B,k B M M,k E J Q,k F E L,k E G D,k A B I,k F D R,k K R K,k J I K]),
  ([N K Q S,P O R S,N G I L,P B F M,N I M O,N E F M,N F M O,P B D G,N D E G,P J K M,P J K Q],[k A A A,k A A B,k A A O,k D D L,k K R B,k B F J,k D Q J,k I A F,k B B J,k B F I,k G T K,k I E G,k B D R,k D E B,k I A G,k D S R,k K T D,k G B I,k D F L,k D F T,k I E I,k J J D]), ([P O R S,N L R S,P B F M,N E F R,P J K Q,N D E G,P J K M,N E F M,P M O R,P F I M],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k K O A,k B O M,k K R B,k F E I,k K T B,k F L T,k B F J,k D M I,k D Q J,k A A D,k D T L,k E G I,k B O Q,k D D L,k B F I,k F O A,k B F G,k A K R,k I A F,k I A I,k G T O,k K D S,k D G F,k B S J,k K T E,k B O B,k F B S,k G B I,k D A A,k D F L,k K S K,k F R M,k F G M,k E I S,k B I B,k I D E,k D G B]),
  ([P L O R,N I J Q,P F J Q,N E F Q,N K M O,N E F M,N D E G,N K Q R],[k A A A,k A A B,k A A J,k A A Q,k K O A,k K S B,k B F J,k D M I,k J G J,k E F L,k B F I,k F D O,k D E J,k G B G]), ([P F M Q,N B F J,N E F M,P E G I,N K M Q,P B F M,P M Q S],[k A A A,k A A B,k A A O,k K O A,k E I S,k B F J,k D Q J,k E G I,k B F I,k F R Q,k F E L,k D A R,k E D E,k G T L]),
  ([N B F J,N K M Q,N E F M,P E G I,P I O Q,N K Q R,P B F M,P M Q S,N L O R,N E I L],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k A E O,k K T I,k B F J,k D M I,k D Q J,k A A D,k E F L,k D K G,k I D E,k I D I,k B F I,k G B G,k G T K,k F F E,k D E J,k J G B,k I D G,k D T G,k B I D,k G O S,k B I B,k B S J,k D G B,k G B I]), ([P B F J,N E F M,N F M O,P O R S,N I J Q,P B F M,N I J M,N D E G,P K O Q,P J K M,P J K Q],[k A A K,k K T D,k F B S]),
  ([N E F M,P M O R,P J K Q,N K M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k K R L,k K T A,k E A D,k B F J,k D O R,k D Q J,k E A A,k A R I,k E G I,k K T B,k A R A,k B F I,k A O D,k B B B,k F O A,k A Q E,k B D A,k A O M,k E O J,k K S A,k D D L,k D E B,k G T K,k I E G,k K T G,k E G E,k F E I,k K T F,k I A F,k I A G,k I A K,k D R J,k D S R,k K T K,k K S L,k J M A,k K T J]), ([N D G I,N G I O,P O R S,N E F Q,P E G I,N K Q S],[k A A A,k A A B,k D F T,k B F J,k J J D,k B F I,k I E I,k D F L]),
  ([N J K O,N B F J,P J K Q,P E F M],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k D M K,k D O T,k D Q L,k E A J,k A R I,k E G J,k E M S,k E O A,k E O B,k E G I,k G B G,k A O D,k A R G,k I L S,k I R G,k I R K,k I M B,k A K I,k J G J,k K A J,k E G E,k I R L,k I A A,k I A D,k K T M,k A G R,k D E K,k G B I,k B S J,k A G J,k I A B,k B F G,k D T J,k D T L,k J O K,k J I G,k J A R]), ([N B F J,P E F M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K Q G,k K T O,k B F J,k D M I,k D Q J,k E A A,k E G J,k E M R,k E M S,k E M T,k E O A,k E G I,k A R E,k K A F,k B F I,k G B G,k I L B,k I M F,k I O E,k D A R,k D F L,k E B M,k E F K,k F R G,k F R Q,k A F T,k G B I,k I R I,k I R J,k B S J,k J M E,k K D S,k D T L,k G S F,k I G I,k G J L,k E J E]),
  ([P G L R,P D G L,P E G L,P E F M,P B F J,P B M Q,N D F J,P A G I,N E M Q,N L O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k I J A,k B F G,k D Q J,k E M R,k E G E,k E G I,k G Q M,k I L B,k E J Q,k F D L,k E B M,k F T E,k I I K,k F R S,k E Q S]), ([P G L O,P L R S,N F M Q,P O R S,P J O Q,P B F J,N E F K,P E G L,N D F J,P D G L],[k A A A,k A A B,k A A K,k I A B,k G Q M,k E A A,k A E L,k F D K,k F E B,k J M E,k E A J,k F B O]),
  ([P D G L,P A G I,P B M Q,N K Q S,N J M Q,N L O R,P B F J,N E F K,P E G L,N D F J,N K M Q,P E F M,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K T R,k E A O,k D O R,k D Q J,k E A A,k E M R,k E M S,k E G E,k D T L,k A O D,k B E T,k I L B,k J M A,k I M B,k B F A,k E B M,k K T S,k B E S,k D T G,k D T J,k D S R,k J G B,k F B O,k F T J,k D R S,k E J R,k J O K]), ([P A G I,P D G I,P E G L,P E F M,P B M Q,P B F J,N J M Q,N L O R,N K Q S,N E F K,N D F J,N K M Q,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K T T,k E A O,k D O R,k D Q J,k E A A,k A E L,k A K A,k E G J,k E M R,k E M S,k E G E,k E G I,k D G O,k A O D,k B S J,k I L B,k G T S,k I A B,k I M B,k E S D,k E B M,k F D L,k F E B,k E B J,k F D K,k D R S,k E J Q,k F B O,k F T E,k J M E,k F R S,k D G R,k E Q S,k I I K])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N A G I,P E G L,N E F K,N L O R,P E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A Q,k K O A,k B F J,k E M R,k E O A,k E G E,k B F I,k I L E,k D A R,k A D B,k K A F,k D B F,k E A J,k I A B,k I R L]), ([P E G L,P E F M,N E F K,N L O R,P B M Q,P B F J,N J M Q,N K Q S,N D F J,N K M Q,N E M Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k K O A,k L A B,k E A O,k B F J,k D O R,k A E L,k E M S,k E G E,k K T T,k L A A,k B F I,k A O D,k D G O,k D F L,k I M B,k I A B,k K A F,k F E B,k D R S]),
  ([N I K Q,P A D F,N F K O,P E G J,N E G L,P F K M,N J M Q,P E F M,P B M Q,P M Q S,N K Q S,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k E D O,k J J D,k D Q J,k E M J,k E M S,k E J R,k I A D,k F T E,k F T G,k B T Q,k B T R,k E O M,k G Q Q,k D L I,k D M R,k I M A]), ([N G I K,P E F M,P B M Q,N E G L,N J M Q,P B D G],[k A A A,k A A B,k A A J,k A A M,k A A O,k K O A,k B F J,k D Q J,k E G I,k B F I,k D F L,k D K T,k E S D,k E O M,k E B J,k B T Q,k E J Q,k F T E]),
  ([P E F M,P F K M,P J K M,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K Q G,k K T Q,k D O R,k D Q J,k A R I,k A D I,k E M J,k E M R,k E M S,k E G I,k A K L,k A E L,k E G T,k F B J,k F B S,k G L J,k A O D,k G I M,k E R G,k I L E,k A S I,k I L S,k F D O,k I M B,k A B D,k J G J,k D L L,k E G E,k L A D,k B T B,k A D J,k L A F,k I L D,k I L T,k K A F,k E D J,k E D O,k D R S,k K R G,k F E B,k E J R,k L A E,k F T E,k F R T,k B T Q,k D A M,k E O M]), ([N A D E,P I J M,P E K M,N M O R,P J K O,N E G L,P F M O],[k A A A,k A A B,k A A G,k A A J,k A A O,k K O A,k B T Q,k D B I,k D M I,k E A A,k A A F,k K L K,k F T A,k E Q I,k E F M,k B T R,k E R A,k I I S,k I I T,k E D R,k B T T,k J M E,k G E J,k F E F]),
  ([P D E G,N K O Q,N E F Q,N M O R,P F G M,P I J M,P F M O,P A D E,N B F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k F R E,k D B I,k D I A,k E A A,k A A F,k A A D,k E F I,k D O K,k E F M,k F S O,k E I Q,k G E F,k G E K,k G E R,k D M E,k B S O,k F L D,k A G Q,k J M E,k E D R,k G S I,k I G K,k G J M,k E J E]), ([N K O Q,N J M O,P J K Q,P G K M,P B D G,P F M O,N E G I,P J K M,N M O R,P I J M,P F G M,P A D E,N B F G],[k A A A,k A A B,k A A G,k A A M,k A A O,k K O A,k K R B,k D D G,k D K R,k D I A,k E A A,k E K E,k E E L,k L A J,k A O E,k D D L,k G M I,k I E T,k J F E,k J F G,k E D R,k D E B,k J M E,k E L O,k F E F,k F T R,k A E M,k K E L,k F J S,k G T O,k K S S,k D A O]),
  ([N J M Q,P B D G,P F M O,N E G I,P J K O,P J K Q,P G K M,P J K M,N M O R,P F G M,N B F G,P E K M,N E G L],[k A A A,k A A B,k A A G,k A A K,k A A O,k K R B,k D K R,k A A F,k B Q A,k A O E,k E F M,k E B J,k B L D,k L A I,k L A K,k F B O,k F J Q,k I F G,k K E L,k D E Q,k E I Q,k F R L]), ([P G I K,N E G L,P G K M,P J K M,P J K O,P J K Q,P F G M,P E K M,N M O R,P I K M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k K R B,k D K D,k G T L,k B B G,k B J D,k E A A,k F A R,k F I K,k F I L,k I K L,k A D I,k A A D,k A O E,k B E R,k E E T,k E R Q,k G O O,k B S G,k L A L,k F I F,k E B F,k F D D,k F K D,k F O F,k B D T,k B E L,k D L L,k B D R,k G B F,k D D L,k D E B,k F J E,k A L S,k E G D,k I E T,k F O O,k J F E,k J M A,k E D R]),
  ([N E G L,N M O R,P G K M,P J K M,P J K O,P J K Q,P F G M,P E K M,P I K M,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k L A M,k B F J,k D Q J,k A A F,k A R A,k A A D,k B B F,k B F I,k E F M,k D L L,k D F L,k D K T,k J S L,k G T K,k K D S,k E B F,k B S J,k F D D,k G B I]), ([N G I K,P B D M,N M O R,N E F Q,P E G L,N O Q S,N B F J,N K O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K O A,k D Q Q,k B F J,k D M I,k D Q J,k E A A,k A A F,k A A D,k E G I,k B F I,k G B G,k E F M,k D A R,k D F L,k D E J,k F R Q,k G B I,k I F B,k B S J,k J M E,k D T L,k G S G,k I G I,k G J M,k E J E]),
  ([N I J M,N K M Q,N M O R,P E G L,N E F M,P I K M,N E F Q,N K O R,P B K M,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k E B F,k E A J,k E A A,k A A F,k A R A,k A A D,k B Q A,k J T J,k D J G,k D O K,k E F M,k D O J,k E B J,k A M A,k F O F,k I F J,k I E T,k A M L,k D B O,k A D L,k E T I,k A J M,k A J K,k B S T,k A D R,k L A Q,k G T L,k A L F,k A L I,k I F D,k J F E,k E G D,k E D R,k F O O,k J M A]), ([N K M O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k E A D,k D B I,k D O R,k D Q J,k E A A,k A A F,k A D I,k A A D,k E E T,k A R A,k A O D,k A Q T,k A O M,k L A G,k K T L,k B L R,k B O S,k D D I,k D K D,k D O I,k D O K,k D S M,k D S T,k E D B,k B L O,k D K G,k E R Q,k E A J,k L A O,k A M A,k E Q E,k I E T,k J F G,k A L R,k I E O,k L A R,k E M A,k F A O,k G O M,k G T K,k B S G,k A L F,k A L I,k B T O,k I F D,k J F E,k L A K,k E D R,k F B O,k F J Q,k F M O,k J M A,k K E L,k E G D,k F E M]),
  ([N M O R,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k D O R,k D Q J,k A A F,k A Q B,k A R I,k E M I,k A A D,k A O D,k B I G,k B O K,k D O K,k D S T,k E F M,k A R G,k B O J,k E F T,k A M A,k E Q E,k G S Q,k F L M,k F M E,k A K I,k I E T,k B F K,k E A F,k G T J,k G S T,k D G S,k E B F,k E Q Q,k F O T,k I S S,k B E O,k F D D,k F K D,k I F J,k D E A,k A J A,k G M O,k I E L,k B S J,k D G O,k J E J,k G B I,k G D F,k I E S,k D A A,k G J S,k E G D,k F R M,k E J G]), ([P J M O,N D G I,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k B F J,k A A F,k E M I,k E G I,k B Q B,k F M F,k B F I,k B I G,k E B A,k F O A,k I F J,k D F L,k A M Q,k A L M,k I E L,k J E J,k A I O,k A L I,k D G M,k I E I,k G S Q,k J G M,k F O I,k E G E])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N D G I,P E G L,P J K Q],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B A,k A A F,k A R I,k F M F,k B J K,k B I G,k A R G,k B F L,k B F O,k A K I,k E B I,k B G F,k J O L,k D F Q,k B D I,k G S T,k G T J,k F Q B,k J E E,k E G E,k E O L,k J G F,k I K D]), ([P G L M,N J M O,P J K Q,P E G L],[k A A A,k A A J,k A A K,k A A M,k A A Q,k K O A,k K R B,k L A S,k L A T,k A R I,k F M F,k A R G,k B F L,k G T J,k A K I,k E B I,k G S T,k J O L,k F Q B,k J E E,k E G E,k E O L,k J G F,k I K D]),
  ([P L O R,P K R S,P E G I,N J K M,P A G I,P D G I,P F J Q,P Q R T,N I J Q,N K Q R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k K O A,k D M J,k D Q K,k B F J,k A A F,k A A D,k J G F,k J G J,k J G M,k B S F,k B F I,k B I G,k F R G,k A R K,k F D A,k J E D,k E T G,k A S T,k F R Q,k G B G,k G B I,k E O L,k G O L,k E J E,k D E J,k B S L,k I J M,k B S O,k I J T,k J J J,k G J I,k D T Q,k G S D]), ([N J M O,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B B,k L B D,k D Q J,k A A F,k A R I,k E G I,k B L Q,k F M F,k B F F,k B I G,k D B E,k D T B,k J E Q,k F O A,k J O L,k A D B,k A L I,k B M B,k J O F,k I E G,k D T D,k L B E,k D T I,k D T J,k J M K,k J O T,k J Q F,k F O D,k B K S,k J Q Q,k B K T,k J J I,k E L T]),
  ([N L O R,P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L A S,k L A T,k L B B,k L B F,k D Q J,k A A F,k E M I,k E G E,k E G I,k B L Q,k B I G,k F G A,k F O I,k J M K,k F O A,k G O Q,k G S Q,k F O D,k B M B,k B F F,k D B E,k D T D,k D T J,k A D B,k J L Q,k J Q Q,k E L T,k J J I]), ([P E G L,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L A T,k L B B,k L B G,k B F J,k D Q J,k A A F,k A R I,k A A D,k E G I,k F M F,k B O L,k F F R,k B F I,k F O A,k I E S,k A L I,k J G M,k I E G,k I E I,k J G J,k D A R,k E L L,k F R G,k F S F,k E T J,k D A F,k A J L,k G O K,k D T B,k J O F,k J O L,k L B E]),
  ([N B D G,N E G L],[k A A J,k A A M,k A D K,k A A D,k K D S,k B S J]), ([P B F J,P L O R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k K R B,k D M I,k D Q J,k A R I,k E I A,k B O L,k F J F,k E G I,k I F D,k F D O,k J G J,k E Q J,k F A Q,k I E G,k B T R,k D D L,k F R E]),
  ([P L O R,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L B I,k L B K,k B F J,k D I A,k D M I,k D O R,k D Q J,k A A D,k B O L,k F J F,k J G F,k E G I,k L B J,k B F I,k G B G,k A O D,k G B K,k I F D,k F O A,k G B I,k D E J,k A G R,k B T R,k J G M,k D F L,k A G Q,k I E I,k B S O,k D D L,k F R E,k G B F,k D L L,k I D K,k I O Q,k F K L,k E J E,k J G J,k G J G]), ([P D E G,P I J Q,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B F R,k K R B,k L A S,k L B L,k D I A,k D M I,k D O R,k D Q J,k A A F,k A D K,k G B F,k A Q B,k A A D,k E G E,k E Q J,k A O D,k B B T,k F A Q,k I L I,k B I G,k B O I,k E F M,k D L L,k A O F,k B D G,k A K I,k E F T,k B L L,k F L M,k E S O,k F J S,k F K Q,k E Q D,k B L K,k B F K,k J M K,k G T G,k F J Q,k E B F,k E F Q,k A G R,k B T R,k E A J,k F K D,k A G Q,k F R E,k J O K,k D G I,k B S O,k G J G,k E J G,k I R S,k I S M,k I S T,k J G S,k G D M,k D E M,k D I J,k I A E]),
  ([P I J Q,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k B F R,k K R B,k L A S,k L B L,k L B M,k D O R,k D Q J,k A A F,k A Q B,k E G E,k A O D,k I E G,k B I G,k E F M,k D D K,k D D L,k F L M,k F M E,k F I T,k B F K,k J E J,k J M K,k I E L,k E B F,k D D T,k F K D]), ([P G I O,N E J M,P B D I,P J K Q,P A B E,P E G I,N J K O],[k A A G,k A A O,k K R B,k I A S,k A A F,k I E K,k E G S,k E F M,k D I O,k G D G,k B I J,k A J J,k B I K]),
  ([N M O R,N J K O,P J K Q,N D G I,P B D I,P A B E,P E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K R B,k L A S,k E A K,k A A F,k A D I,k E G G,k E G I,k B J M,k J F R,k E F M,k E F Q,k A D G,k B M O,k F O A,k B F L,k D F M,k E B F,k F G M,k I E I,k I F J,k B I B,k L B Q,k D G B,k D F T,k K T M,k J K D,k F O D,k J D T,k J K R,k E G R,k I J Q]), ([P M O R,P E G I,N E F K,N B F J,P G L M,N D E L,N K Q R,N I K Q,P K M O,P O R S],[k J G O,k F Q B,k K A O]),
  ([N G J K,N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B I,k L B L,k B F J,k D L L,k D Q J,k A A F,k A R I,k A A D,k E G I,k L B J,k E G E,k B F I,k G B F,k B I G,k B O I,k D L T,k E F M,k A R G,k F O A,k G B I,k A G K,k K D S,k E F T,k B L L,k F M E,k A K I,k D F L,k B L K,k D R R,k J E J,k B M G,k A I L,k D D L,k F J B,k B S O,k G B J,k I E I,k B I B,k B T B,k L B S,k D G B,k L B R,k F M R,k I F G,k B G S,k G T I,k D F T,k B D Q,k I E K,k B I J]), ([N B F J,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B I,k L B L,k L B O,k L B T,k D M I,k D O R,k D Q J,k A A F,k A Q B,k A A D,k L B J,k E G E,k B B F,k B E I,k I E L,k G B G,k A O D,k G B K,k B I G,k B O I,k E F M,k A O F,k E S O,k F I K,k B E G,k F J S,k E F T,k B L L,k B F K,k J M K,k B L K,k E B F,k E F Q,k F J Q,k F K D,k E A J,k D D T,k D G I,k G O J,k G T F,k F K R,k J O K,k E Q D,k B S O,k B T R,k F K O,k F R E,k J I J,k D E M,k I A M,k D I J,k G D M,k G D R,k I S M,k G K D,k E J G])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P G J K,P D E G,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k B E I,k L A S,k L B L,k L D A,k B B F,k D I A,k D M I,k D O R,k A A F,k A D K,k A R I,k A D I,k B E G,k E G E,k A E L,k E I A,k F B I,k F B S,k A O G,k A O D,k B I G,k B O I,k E F M,k E S O,k E R J,k E Q D,k B F L,k B K A,k J M K,k A E E,k F B B,k E F T,k F D S,k F K Q,k A I J,k B L K,k E B F,k E F Q,k E J J,k F R E,k I K Q,k G T G,k F B O,k F D D,k B T K,k B T R,k E A J,k E Q J,k G O B,k J O K,k D M M,k F D R,k F E S,k J I J,k D F S]), ([N E G I,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k K R B,k L A S,k L B L,k L D A,k D K R,k B F J,k A A F,k A R I,k A D I,k E G E,k A E L,k E I A,k F B I,k F B R,k F B S,k B F I,k B I G,k B O I,k E F M,k A R G,k E R F,k E R J,k B F L,k B K A,k E A G,k J M K,k D K T,k E F T,k F D S,k A K I,k B L K,k E B F,k E F Q,k B M G,k I K Q,k G T A,k F B O,k F D D,k F J B,k D D L,k E A J,k B I B,k G O A,k L D B,k J O K,k D L J,k D M E,k D L L,k F D R,k E Q A,k B B S,k J F Q,k J I J,k D F A,k D L F,k F B D,k F J I,k F R E,k D M M,k B T R,k G O B]),
  ([P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k K O A,k K R B,k L A S,k L B I,k L B L,k L D A,k L D D,k D I A,k D M I,k D Q J,k A A F,k A R I,k A D I,k E G E,k A E L,k E I A,k F B I,k F B S,k A L E,k A K R,k E O M,k I E G,k B O I,k E F M,k A R G,k G I M,k E R J,k B K A,k J M K,k I E L,k B T Q,k E F T,k F D S,k A K I,k A B D,k A I F,k B L K,k E F Q,k G S S,k B T D,k F B O,k D R D,k D R S,k F A D,k J O K,k F D R,k J I J,k D E M,k D F D,k F R F,k F B E]), ([P E G I,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k A A F,k A Q B,k A D I,k E M I,k A A D,k B Q A,k E G I,k E A M,k J F T,k B I G,k B O K,k E F M,k B M D,k E F T,k J G A,k F L Q,k F M K,k D M M,k D R D,k B F K,k A L J,k G S O,k G T I,k E B F,k F D D,k F O F,k I L R,k I M G,k E G D,k A T T,k E L M,k F E D,k I T A,k E M S,k A T R,k G B Q,k E O G,k E S A,k G T M,k I E T,k I F J,k G R T,k D G S,k A I A,k G M L,k A I T,k D E T,k B S G,k D A A,k G D F,k F R M,k F S L,k E J E,k F S Q,k G J T]),
  ([P F J M,P A B F,N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D F,k B F J,k D M I,k D O R,k A A F,k A Q B,k A D I,k A A D,k B Q A,k E G G,k E G I,k E A M,k J F T,k B F I,k A O D,k B I G,k D S T,k E F M,k A O F,k A A R,k B M D,k B M K,k D K T,k J G A,k F L A,k A B M,k F M R,k F I M,k D I J,k B F K,k E B F,k E I F,k F K D,k F O F,k I L R,k G B G,k K A J,k B E L,k E G D,k E I L,k E L M,k I T A,k A G B,k E J G,k E L B,k E L G,k B S G,k G R T,k G B R,k A I T,k G O J,k D G S,k B S O,k G K E,k I E T,k G D R,k G D E,k F S M,k G B S,k D D S,k G T F,k G B O,k B T R,k I D Q,k F S T,k D E T]), ([P A B F,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k L D E,k L D F,k L D G,k A A F,k E M I,k A A D,k E A M,k A J O,k A Q S,k B I G,k D O K,k E F M,k A K B,k G S R,k I K M,k J G A,k D K D,k D D L,k D I J,k D J I,k E I Q,k A O I,k G E F,k G E K,k D M E,k A G Q,k I L O,k B S O,k E I L,k G D O]),
  ([N F J M,N M O R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k D Q D,k L D F,k L D I,k A A F,k A Q S,k A D I,k E M I,k B Q A,k E G I,k E A M,k A J O,k B I G,k E F M,k B T I,k A K B,k G S R,k I K M,k J G A,k F E D,k D K D,k D A M,k D D L,k D J I,k K B I,k E R Q,k A O I,k G L E,k I L O,k E J M,k D M E,k F T B,k G O A,k F S K]), ([N M O R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D F,k L D I,k L D J,k B F J,k D M I,k D O R,k A A F,k A D I,k B Q A,k E G G,k E G I,k E A M,k B F I,k A O D,k B I G,k D S T,k E F M,k A D G,k B M D,k B M K,k D K T,k A B D,k F M R,k F I M,k B T A,k B F K,k E B F,k F D D,k F K D,k I L R,k A E F,k G B G,k K A J,k B E L,k F E D,k G B S,k D D S,k G T F,k F R E,k B T R]),
  ([N B F K,P D E G,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k D M I,k D Q J,k G B O,k A E L,k A Q B,k E G I,k E A M,k G B G,k G B K,k A O F,k B M K,k F R E,k F L A,k B M L,k B T R,k B F B,k I A L]), ([N B F J,P D E G,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D L,k D M I,k D Q J,k E G I,k E A M,k J F T,k G B G,k G B K,k B M K,k F E D,k D T G,k F R E,k B M L,k E Q F,k B T R,k A T L,k A L G,k I L A]),
  ([P A D E,P D E G,N E G I,N A B F],[k A A A,k A A B,k A A G,k A A K,k A A O,k A A Q,k K O A,k L D E,k L D K,k F R E,k L D L,k L D M,k D K R,k B F J,k E A M,k J F T,k B Q B,k A E K,k A O E,k B F I,k B M K,k B O L,k J G A,k D K T,k E G E,k D L D,k F A R,k G G F,k F F G,k E A D,k F B A,k F B L,k D L L,k J I Q,k F S B,k D L I,k A B G,k G I D,k E J L]), ([P J K M,N I K M,N F K O,N F K Q,N E G I,P D E I,P E G J,P B F J,P F J M],[k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D K,k A Q T,k F B K,k F B L,k A D I,k I L A,k J G L,k E R G,k D A M,k E G E,k F R T,k J I Q,k D L I,k I L K,k D M R,k G I F,k G Q Q,k E J O,k F T G]),
  ([N J K M,P B F J,N E G I,P B F M,N I M Q,P D E I],[k A A A,k A A G,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k L D K,k D L E,k A G E,k E A D,k E A E,k A J O,k A E L,k E G I,k E A M,k J F T,k A D K,k G B D,k F E D,k B O L,k E G B,k A D T,k E G E,k F A K,k F F G,k G F R,k G G A,k A M I,k D M O,k D M R,k J Q G,k I L K,k F D B,k D F T,k J G T]), ([P D E G,P F J M,N E G I,N A B F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L D L,k L D M,k L D O,k D K R,k D M I,k A D I,k E G I,k E A M,k J F T,k B Q B,k A E Q,k A O E,k A D G,k B M K,k F E D,k B O L,k D T G,k E G B,k J G A,k K T B,k A D S,k B M L,k F B Q,k E G E,k E Q F,k D L D,k A T L,k B F O,k F A J,k A L G,k I L J,k E B M,k B T R,k I L M,k E Q I,k L D R,k E R G,k F B L,k J O B,k F D J,k J I D,k D L I,k I L K,k D M R,k A M E,k G Q K,k E Q K,k F D L,k L D Q,k D L S]),
  ([N D E G,P B E G,N E G I],[k A A A,k A A G,k A A O,k A A Q,k K O A,k L D E,k L D K,k D D K,k D D L,k A A F,k E G I,k E A M,k A O G,k F J F,k K T B,k B I G,k F L A,k E G E,k I K Q,k D E E,k F Q B,k G F B,k J E O]), ([N A B F,N E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k A A F,k A D I,k E M I,k E G I,k E A M,k J F T,k B Q B,k B I G,k A D G,k B O L,k E G B,k J G A,k A B D,k E G E,k B T A,k L D T,k L D L,k L D M,k L D S,k F E D,k A R A,k D J L,k G S R,k I K M,k E A E,k F F B,k J L E,k K B I,k F D B,k J Q G])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P B F J,P A B F],[k A A A,k A A J,k A A K,k A A M,k A A Q,k K O A,k L D K,k E G T,k E I B,k E I D,k E M I,k E A D,k J G F,k E G E,k E M B,k J L E,k F T S,k D J L]), ([P B F K,P G J M,N E G I,P K M Q,N I J M,N E G J,P B D I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E A,k B B L,k D K S,k D I A,k D L L,k D M I,k E G I,k B J T,k E A M,k J F T,k B Q B,k A B F,k L E B,k F J J,k A O E,k G B E,k E A D,k E I L,k B O L,k E G B,k G B G,k B G D,k A D J,k E J K,k I L L,k E G E,k E B M,k G F O,k G G B,k E B J,k I L M,k J Q G,k D G J,k E I O,k F K A,k I R A,k I R D,k J G T,k G G J,k D E O,k D I O,k I D I]),
  ([N B F K,P K M Q,P G J K,N D E I,N F K M,P B D I,P D E G],[k A A A,k A A B,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D K,k G D O,k B B F,k D O R,k G B O,k E G I,k E A M,k J F T,k B Q B,k A O G,k A O D,k B O L,k E G B,k J G A,k F L A,k E G E,k A J J,k D E L,k D I O,k G D Q,k I D L,k I D M,k D I L,k D B M,k J Q G,k J G T,k F K A]), ([N J K M,N E G I],[k A A A,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E A,k B F L,k D K R,k D M J,k E A D,k E A E,k A A F,k A A D,k E A M,k J F T,k B Q B,k L E B,k A O E,k J L S,k B I G,k B O L,k D T G,k E G B,k J G A,k G B G,k B K L,k E G E,k B F F,k D L D,k A G B,k K A J,k F F G,k F Q B,k B S G,k I K Q,k G G D,k D D L,k A I L,k E O S,k B S O,k L E E,k E I L,k L E D,k I L J,k D L O,k F O I,k J L E,k G D M,k F K A,k D I L,k J Q G]),
  ([P B F K,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E A,k L E F,k D K R,k D M I,k A A D,k E G I,k E A M,k J F T,k A B F,k L E B,k A R A,k A O E,k B M K,k E I L,k B O L,k D O M,k E G B,k E J M,k G B G,k A Q T,k B M L,k E I K,k E G E,k A G B,k A F A,k E I I,k E M J,k A F M,k B K L,k I K T,k B S G,k J O B,k I A D,k G I B,k K A J,k E B M,k E J A,k A G Q,k E S M,k I L M,k I R E,k B S O,k D G J,k J G T,k I R J,k D E O,k G G J,k I D D,k D I O]), ([N E G K,P E I O,P G J K,P A B F,N B F K,P J K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E B,k B E E,k B B F,k D M I,k D O R,k A A D,k E G I,k E A M,k J F T,k B E B,k A O G,k G B G,k A O D,k B M K,k B O L,k E G B,k F L A,k F J M,k B M L,k F I R,k E G E,k I D M,k J O B,k B F B,k B F M,k D I O,k I A L,k E B M,k A G R,k B T R,k I D O,k A G Q,k B S O,k G G G,k G G K,k G G O,k I R L,k E J A,k G F D,k G F I,k G G L,k D E Q,k E L Q,k F R R,k F T M]),
  ([N D E G,N E G I],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k A G E,k B T O,k D D K,k D D L,k L E A,k L E F,k A A D,k E A M,k B Q B,k A G B,k A O G,k F J F,k I L E,k K T B,k L E B,k B J O,k F M F,k B M K,k B S G,k E G E,k E K E,k B L D,k J E O,k F K R,k K E L,k G E O,k G T O,k K S Q]), ([N E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E A,k L E F,k L E G,k L E J,k D K R,k D I A,k D M I,k A A D,k E A M,k J F T,k L E B,k B J O,k G B O,k A O E,k B O L,k E G B,k G B F,k G B G,k E G E,k D L L,k D L Q,k F J M,k L E I,k J O B,k D E O,k G O T,k F K I,k J G T,k B S O,k J I D,k I R E,k G E R,k E J A]),
  ([N F M S,N B F J,N E F K,P G J K],[k A A A,k A A B,k A A G,k A A O,k A A Q,k K O A,k L D E,k L E K,k D O R,k D Q J,k E G I,k E A M,k J F T,k A O D,k B M K,k I R M,k D T G,k I R E,k B M L,k I B S,k J I A,k A T L,k D G B,k I A B,k G B I,k L B J]), ([N B F K,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k D M I,k A A F,k A E L,k G B M,k J F T,k B Q B,k A K R,k L E L,k B O L,k D O M,k D T G,k J G A,k E O A,k E G E,k A O B,k B F F,k G T O,k E A D,k F F G,k F Q B,k G F S,k K A O]),
  ([P K M O,N B F J,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E M,k D O R,k D Q J,k A A F,k J F T,k B Q B,k F D T,k A O D,k B O L,k D O M,k D T G,k J G A,k E G E,k A O B,k B F F,k F F G,k G F O,k G F S,k K A O,k E M M,k I Q T,k I R B,k J G T,k I A F,k I A I,k D F T,k L B J,k G B I]), ([N B F J,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E K,k L E O,k D M I,k D O R,k E A D,k A K R,k A O D,k G T O,k I K R,k E O A,k E M J,k L E L]),
  ([P J K M,P G J K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L E M,k L E Q,k D M I,k A R A,k A D I,k E G I,k E A M,k J F T,k E G T,k A K R,k A Q T,k A D G,k B M K,k F E D,k D T G,k E T T,k E M J,k A B D,k B M L,k B T B,k A T L,k I A B]), ([N E F K,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E M,k L E Q,k L E R,k B B F,k D M I,k D O R,k A A F,k A D I,k E G I,k E A M,k J F T,k B Q B,k G B L,k L E B,k E A D,k A L D,k E O O,k A K R,k E M G,k F E D,k B O L,k D T G,k J G A,k A B D,k F D S,k A L B,k E G E,k B F F,k D J I,k G S S,k F F G,k G S T,k B D O,k G F T,k B T B,k B T Q,k D R J,k F A B,k I D D,k J G T,k D E O,k D F E,k F R F,k F S J,k G K T,k E J M]),
  ([P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E Q,k L E R,k L E S,k B B F,k D O R,k A D I,k E G I,k E A M,k J F T,k L E B,k E A D,k E M M,k E O O,k A O D,k E M G,k A D G,k B O L,k D T G,k I Q T,k A B D,k E G E,k F F G,k I R B,k J G T,k G F O,k D J K,k I A F,k I A I,k I A K,k D R J,k B T Q,k B T D,k F S I,k E J M,k G K R,k G K T,k D E O,k F R F]), ([N I O R,N A B F,P A D E,P I O Q,N B K Q,N E I O],[k A A A,k A A B,k A A M,k D E O,k D O R,k F R F,k E K A,k G K T,k D J K])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P J K S,N F K S],[k A A K,k A R M,k A R O]), ([P E F K],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k D Q J,k E M I,k E M J,k E M M,k E G I,k E A M,k J F T,k E O M,k L F B,k B O L,k D T G,k E G E,k I R B,k J G T,k J L E,k D J L,k A Q T,k D R M,k E M B,k F F G,k G F O,k D A L,k I A F,k I A I,k I A K,k D F T,k D R J,k B T Q,k L B J,k F S I,k G B I,k E J M,k F T S,k A B B,k L F A,k B T D,k G K R]),
  ([P I O Q,P E I O,N I O R,N A B F],[k A A A,k A A B,k A A K,k A A O,k K O A,k L D E,k L E T,k L F D,k D Q J,k E G I,k E A M,k J E R,k I D D,k D B B,k F E D,k F R Q,k A E L]), ([P G I O,N A B F,N I Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k E A M,k J F T,k B Q B,k D G F,k I A A,k B M K,k B O L,k E G B,k J E S,k B M L,k E G E,k B D M,k A T L,k B K L,k F E B,k I R L,k G S S,k J E F,k J E K,k A E L,k E O A,k F Q B,k E O L,k F R M,k I A F,k I B E,k I K G,k D A A,k F E I,k G Q B,k G E J]),
  ([N A B F,N I O R,N I Q R],[k A A A,k A A B,k A A J,k A A K,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F D,k L F F,k D M I,k D Q J,k E E D,k E E E,k E A M,k J F T,k D B B,k D R J,k E O M,k B M K,k D T G,k F R Q,k L F E,k A E L,k D E O,k A E K,k F E B,k I A B,k B T Q,k F S D,k L F A,k A B G,k E J M]), ([N G I O,N B F J,N I O R],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E T,k L F D,k D B B,k D F T,k D R K,k D M I,k D Q J,k A A D,k D R J,k E G I,k B F T,k E A M,k J F T,k J E T,k G B G,k F R Q,k G B I,k F R G,k B G I,k B M K,k D T G,k D E O,k B S J,k L B J,k B K J,k B F E,k I D D,k G R G,k G S T,k A T T,k I R M,k F Q B,k A T O,k E O A,k D R M,k E J B,k I A I,k G E T,k A F F]),
  ([P G I O],[k A A A,k A A B,k A A J,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k A A D,k E A M,k J F T,k B Q B,k D G F,k J E R,k I A A,k B M K,k B O L,k E G B,k J E S,k B J B,k D I O,k A T Q,k B M L,k E G E,k B D M,k B J A,k A T O,k A T L,k B K L,k I R L,k G S S,k L F F,k J E F,k I A S,k J E K,k E O A,k F Q B,k E J B,k E O L,k I A F,k D R M,k I B E,k I K G,k A F F,k E L Q,k G E J,k G F D,k G Q B,k G Q E,k D A A,k B S O,k F R I,k G G I,k F T L]), ([N E F S,N E F M,P J K M,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L F J,k B F J,k D M I,k D Q J,k A A D,k J F T,k B Q B,k L F I,k B F I,k G B G,k B O L,k D T G,k E G B,k J G A,k E G E,k I K A,k G O S,k B S J,k G B I,k D F L,k D F Q,k G T L,k I J O,k J I Q,k F M M,k I K B,k J K O,k I E B,k D G B]),
  ([N E F M,P J K M,N B F J],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F D,k L F J,k L F K,k B F J,k D Q J,k A R A,k B F T,k E A M,k J F T,k D R J,k L F I,k E O L,k B F I,k G T K,k B F S,k B O L,k D T G,k E G B,k J D S,k B G R,k E G E,k J E F,k J I D,k A T L,k I B S,k J E B,k I A B,k J O B,k L B J,k G B I,k D F L,k D G B,k F G G,k J J T]), ([P E F M,P I O R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k B F J,k D Q J,k A F Q,k E M S,k E O A,k E O B,k B J B,k E G I,k B F T,k E A M,k J F T,k B Q B,k A K F,k B F I,k B F S,k I R M,k B O L,k D T G,k E G B,k I M I,k B G R,k I B S,k E G E,k D R M,k A T L,k J G T,k I R F,k I A B,k A R O,k J A L,k J O B,k L B J,k A S L,k E R B,k J I D,k E S D,k D F L,k D G B,k I K J,k J K J]),
  ([N B F J],[k A A A,k A A G,k A A J,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k L F J,k A A F,k J F T,k B Q B,k L F I,k B O L,k D O M,k D T G,k J G A,k L F M,k E G E,k A O B,k B F F,k L F L,k D R M,k F F G,k F Q B,k G F S,k K A O]), ([P I M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L F D,k L F J,k L F O,k D O R,k D Q J,k A A F,k E G I,k B F T,k E A M,k J F T,k B Q B,k D R J,k A E L,k G B L,k L E B,k E M G,k E O M,k B F S,k B O L,k D T G,k J G A,k B I I,k F E D,k A B D,k B G R,k B O I,k D J I,k I D A,k A T L,k E F T,k B T D,k I A B,k F B G,k F A F,k B T Q,k D E L,k F R F]),
  ([P I Q R],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L E K,k L E T,k L F O,k L F Q,k D Q J,k A D I,k B J A,k E G I,k E A M,k J F T,k B I R,k L F M,k J I A,k E G B,k G T K,k E R K,k F D B,k J I E,k J Q G,k B J S,k D R O,k D F I,k F B L,k F D J,k J O B]), ([P J K M],[k A A A,k A A B,k A A K,k A A O,k A A Q,k K O A,k L D E,k L E K,k L F O,k L F R,k D Q J,k A R A,k E A M,k J F T,k E G T,k F B L,k B O L,k E G B,k L F G,k E G E,k J O B,k L F M,k F D J,k G T K,k J I D]),
  ([],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A O,k A A Q,k K O A,k L D E,k L D K,k L E K,k L E T,k L F D,k L F J,k L F O,k L F Q,k L F R,k L F S,k D O R,k D Q J,k A A F,k E G I,k E A M,k E A Q,k J F T,k B Q B,k D R J,k A E L,k G B L,k L E B,k B I M,k D R M,k D R O,k E M G,k E O M,k B O L,k D T G,k E G B,k J E S,k B I I,k F E D,k A B D,k L F G,k F D S,k D J I,k E G E,k B F F,k D E F,k I D A,k G S S,k J G T,k G S T,k I B T,k B T D,k F D B,k B T Q,k B O E,k J Q G,k D T M,k D R G,k F A E,k F B F,k D E L,k F R F])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.leaf rs21) (.node (.leaf rs22) (.leaf rs23)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have he11 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p11⟩
  have he12 : EvalCl fn [N I L O] := ⟨N I L O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 6 9 11 <;> first | rfl | exact absurd hv p12⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2.main


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.main Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case1Proof Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_case2Proof
