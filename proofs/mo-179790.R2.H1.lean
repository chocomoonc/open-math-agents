import OMAReductions.R_mo_179790_R2

-- Step mo-179790.R2.H1: hypothesis H1 of reduction mo-179790.R2
-- Credit: @zepedroc
-- H1 := ∀ (P Q : Type) [PartialOrder P] [PartialOrder Q], Finite P →     OMA.S_mo_179790.FPP P → OMA.S_mo_179790.FPP Q → OMA.S_mo_179790.FPP (P × Q)

open Function Relation OMA.S_mo_179790

private abbrev RoddyComparable {P : Type} [LE P] (a b : P) : Prop := a ≤ b ∨ b ≤ a

-- Pigeonhole applied to the entire family of iterates gives a common eventual period.
private lemma roddy_iterate_idempotent (P : Type) [Finite P] :
    ∃ n : ℕ, 0 < n ∧ ∀ (f : P → P) (p : P), f^[n] (f^[n] p) = f^[n] p := by
  let iterates (k : ℕ) (f : P → P) : P → P := f^[k]
  obtain ⟨i, j, hij, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := iterates) (fun _ => Set.mem_univ _)
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have hperiod (f : P → P) : f^[i + d] = f^[i] := by
    have hijd : i + d = j := Nat.add_sub_of_le hij.le
    rw [hijd]
    exact (congrFun heq f).symm
  let n := (i + 1) * d
  have hn : 0 < n := Nat.mul_pos (Nat.succ_pos i) hd
  have hin : i ≤ n := (Nat.le_succ i).trans (Nat.le_mul_of_pos_right _ hd)
  refine ⟨n, hn, fun f p => ?_⟩
  have hstep (k : ℕ) (hk : i ≤ k) : f^[k + d] = f^[k] := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show i + t + d = i + d + t by ac_rfl, iterate_add f (i + d) t,
      iterate_add f i t, hperiod f]
  have hrepeat (k : ℕ) : f^[n + k * d] = f^[n] := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, hstep _ (hin.trans (Nat.le_add_right _ _)), ih]
  rw [← iterate_add_apply]
  exact congrFun (hrepeat (i + 1)) p

-- A fixed-point poset is connected by paths of comparable elements.
private lemma roddy_connected {P : Type} [PartialOrder P] (hP : FPP P) (a b : P) :
    ReflTransGen RoddyComparable a b := by
  classical
  by_contra hb
  let flip : P →o P :=
    ⟨fun p => if ReflTransGen RoddyComparable a p then b else a, by
      intro p q hpq
      have hiff : ReflTransGen RoddyComparable a p ↔ ReflTransGen RoddyComparable a q :=
        ⟨fun h => h.tail (Or.inl hpq), fun h => h.tail (Or.inr hpq)⟩
      change (if ReflTransGen RoddyComparable a p then b else a) ≤
        (if ReflTransGen RoddyComparable a q then b else a)
      rw [hiff]⟩
  obtain ⟨p, hp⟩ := hP flip
  change (if ReflTransGen RoddyComparable a p then b else a) = p at hp
  split at hp
  · subst p
    contradiction
  · subst p
    exact ‹¬ ReflTransGen RoddyComparable a a› .refl

-- The upper cone at a point below its image inherits a fixed point by clamping to that point.
private lemma roddy_fixed_above {Q : Type} [PartialOrder Q] (hQ : FPP Q)
    (k : Q →o Q) (x : Q) (hx : x ≤ k x) : ∃ y, x ≤ y ∧ k y = y := by
  classical
  let g : Q →o Q := ⟨fun y => if x ≤ y then k y else x, by
    intro a b hab
    change (if x ≤ a then k a else x) ≤ (if x ≤ b then k b else x)
    by_cases ha : x ≤ a
    · rw [if_pos ha, if_pos (ha.trans hab)]
      exact k.monotone hab
    · rw [if_neg ha]
      split
      · exact hx.trans (k.monotone ‹x ≤ b›)
      · exact le_rfl⟩
  obtain ⟨y, hy⟩ := hQ g
  change (if x ≤ y then k y else x) = y at hy
  split at hy
  · exact ⟨y, ‹x ≤ y›, hy⟩
  · subst y
    exact (‹¬ x ≤ x› le_rfl).elim

private lemma roddy_fixed_comparable {Q : Type} [PartialOrder Q] (hQ : FPP Q)
    (k : Q →o Q) (x : Q) (hx : RoddyComparable x (k x)) :
    ∃ y, RoddyComparable x y ∧ k y = y := by
  rcases hx with hx | hx
  · obtain ⟨y, hxy, hy⟩ := roddy_fixed_above hQ k x hx
    exact ⟨y, Or.inl hxy, hy⟩
  · have hdual : FPP Qᵒᵈ := fun g => hQ g.dual
    obtain ⟨y, hyx, hy⟩ := roddy_fixed_above hdual k.dual x hx
    exact ⟨y, Or.inr hyx, hy⟩

private lemma roddy_periodic_fixed {P : Type} [PartialOrder P] (f : P →o P)
    {n : ℕ} (hn : 0 < n) {p : P} (hp : (f : P → P)^[n] p = p)
    (hcomp : RoddyComparable p (f p)) : f p = p := by
  rcases hcomp with h | h
  · have hle := f.monotone.monotone_iterate_of_le_map h (show 1 ≤ n from hn)
    exact le_antisymm (by simpa only [iterate_one, hp] using hle) h
  · have hle := f.monotone.antitone_iterate_of_map_le h (show 1 ≤ n from hn)
    exact le_antisymm h (by simpa only [iterate_one, hp] using hle)

-- The path argument uses only the comparability of successive vertices, as in
-- Schröder's account of Roddy's theorem (The Fixed Point Property for Ordered Sets, §8).
theorem OMA.solution : OMA.R_mo_179790_R2.H1 := by
  intro P Q _ _ hfinite hP hQ f
  obtain ⟨n, hn, hidem⟩ := @roddy_iterate_idempotent P hfinite
  let A (q : Q) : P →o P :=
    ⟨fun p => (f (p, q)).1, fun p p' h =>
      (f.monotone (show (p, q) ≤ (p', q) from ⟨h, le_rfl⟩)).1⟩
  let B (p : P) (q : Q) : Q := (f (p, q)).2
  have hA {x y : Q} (hxy : x ≤ y) (p : P) : A x p ≤ A y p :=
    (f.monotone (show (p, x) ≤ (p, y) from ⟨le_rfl, hxy⟩)).1
  have hB {p p' : P} {q q' : Q} (hp : p ≤ p') (hq : q ≤ q') : B p q ≤ B p' q' :=
    (f.monotone (show (p, q) ≤ (p', q') from ⟨hp, hq⟩)).2
  let r (q : Q) : P →o P :=
    ⟨(A q : P → P)^[n], (A q).monotone.iterate n⟩
  have hr {x y : Q} (hxy : x ≤ y) (p : P) : r x p ≤ r y p :=
    (A x).monotone.iterate_le_of_le (hA hxy) n p
  have hrr (q : Q) (p : P) : r q (r q p) = r q p := hidem (A q) p
  have hmove {x y : Q} (hxy : RoddyComparable x y) {p : P} (hp : A x p = p) :
      A y (r y p) = r y p := by
    apply roddy_periodic_fixed (A y) hn (hrr y p)
    have hcomm : r y (A y p) = A y (r y p) :=
      Function.Commute.iterate_self (A y : P → P) n p
    rcases hxy with hxy | hyx
    · left
      simpa only [hp, hcomm] using (r y).monotone (hA hxy p)
    · right
      simpa only [hp, hcomm] using (r y).monotone (hA hyx p)
  let K (p : P) : Q →o Q := ⟨fun q => B (r q p) q, fun _ _ h => hB (hr h p) h⟩
  -- The map g records the retractions applied to the remaining path so far.
  have walk {a b : P} (path : ReflTransGen RoddyComparable a b) :
      ∀ (g : P →o P) (x : Q), B (r x (g a)) x = x → A x (r x (g b)) = r x (g b) →
        ∃ z, f z = z := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro g x ha hb
        exact ⟨(r x (g b), x), Prod.ext hb ha⟩
    | @head a c hac _ ih =>
        intro g x ha hb
        let g' := (r x).comp g
        have heq : K (g' c) x = B (r x (g c)) x := by
          change B (r x (r x (g c))) x = B (r x (g c)) x
          rw [hrr]
        have hcomp : RoddyComparable x (K (g' c) x) := by
          rw [heq]
          have hc : RoddyComparable (B (r x (g a)) x) (B (r x (g c)) x) :=
            hac.imp (fun h => hB ((r x).monotone (g.monotone h)) le_rfl)
              (fun h => hB ((r x).monotone (g.monotone h)) le_rfl)
          simpa only [ha] using hc
        obtain ⟨y, hxy, hy⟩ := roddy_fixed_comparable hQ (K (g' c)) x hcomp
        exact ih g' y hy (hmove hxy hb)
  obtain ⟨a, _⟩ := hP (OrderHom.id : P →o P)
  obtain ⟨x, hx⟩ := hQ (K a)
  obtain ⟨b, hb⟩ := hP (A x)
  have hfix : r x b = b := (show IsFixedPt (A x : P → P) b from hb).iterate n
  refine walk (roddy_connected hP a b) OrderHom.id x hx ?_
  change A x (r x b) = r x b
  simpa only [hfix] using hb
