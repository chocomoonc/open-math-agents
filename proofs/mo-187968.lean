import OMAStatements.S_mo_187968

open Set Filter Topology Function
open scoped OnePoint
open OMA.S_mo_187968

namespace OMA.Mo187968

noncomputable section

/-!
Start with a countable product of circles. The nth marked subset restricts each
of the first n coordinates to a finite subgroup. Over each point of that subset,
place infinitely many compact scattered fibres whose last nonempty derivative
is the nth one. Compactify the disjoint sum of the fibres by one point and use its
product with the base to make the copies accumulate at their corresponding base
points. The finite Cantor–Bendixson derivatives recover the marked subsets.

A cyclic group acts freely by rotation in one coordinate, permuting the attached
copies. The Prüfer involution acts trivially on the finite set of connected
components of every marked subset, so it fixes the origin.
-/

private def deriv {X : Type} [TopologicalSpace X] : ℕ → Set X
  | 0 => univ
  | n + 1 => derivedSet (deriv n)

private lemma deriv_preimage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (n : ℕ) :
    f ⁻¹' (deriv n : Set Y) = (deriv n : Set X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext x
    change AccPt (f x) (𝓟 (deriv n)) ↔ AccPt x (𝓟 (deriv n))
    rw [← hf.accPt_comap_iff, comap_principal, ih]

private lemma deriv_antitone {X : Type} [TopologicalSpace X] :
    Antitone (deriv (X := X)) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact subset_univ _
  | succ n ih => exact derivedSet_mono _ _ ih

private def Fibre : ℕ → Type
  | 0 => PUnit
  | n + 1 => OnePoint (Σ _ : ℕ, Fibre n)

private instance fibreTop (n : ℕ) : TopologicalSpace (Fibre n) := by
  induction n with
  | zero => exact inferInstanceAs (TopologicalSpace PUnit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (TopologicalSpace (OnePoint (Σ _ : ℕ, Fibre n)))

private instance fibreCompact (n : ℕ) : CompactSpace (Fibre n) := by
  cases n with
  | zero => exact inferInstanceAs (CompactSpace PUnit)
  | succ n => exact inferInstanceAs (CompactSpace (OnePoint (Σ _ : ℕ, Fibre n)))

private instance sigmaWeakly {I : Type} {F : I → Type} [∀ i, TopologicalSpace (F i)]
    [∀ i, CompactSpace (F i)] : WeaklyLocallyCompactSpace (Sigma F) :=
  ⟨fun ⟨i, t⟩ => ⟨range (Sigma.mk i), isCompact_range continuous_sigmaMk,
    isOpen_range_sigmaMk.mem_nhds ⟨t, rfl⟩⟩⟩

private instance fibreT2 (n : ℕ) : T2Space (Fibre n) := by
  induction n with
  | zero => exact inferInstanceAs (T2Space PUnit)
  | succ n ih =>
    let := ih
    exact inferInstanceAs (T2Space (OnePoint (Σ _ : ℕ, Fibre n)))

private lemma sigma_embed {I : Type} {F : I → Type} [∀ i, TopologicalSpace (F i)]
    (i : I) : IsOpenEmbedding (fun t : F i => (↑(⟨i, t⟩ : Sigma F) : OnePoint (Sigma F))) :=
  OnePoint.isOpenEmbedding_coe.comp IsOpenEmbedding.sigmaMk

private lemma tendsto_copies {I : Type} {F : I → Type} [∀ i, TopologicalSpace (F i)]
    (i : ℕ → I) (hi : Injective i) (t : ∀ k, F (i k)) :
    Tendsto (fun k => (↑(⟨i k, t k⟩ : Sigma F) : OnePoint (Sigma F))) cofinite (𝓝 ∞) := by
  rw [OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
  intro s hs
  let : TopologicalSpace I := ⊥
  let : DiscreteTopology I := ⟨rfl⟩
  have hfin : (Sigma.fst '' s).Finite :=
    (hs.2.image (continuous_def.2 fun u _ => isOpen_sigma_fst_preimage u)).finite_of_discrete
  have hh : (i ⁻¹' (Sigma.fst '' s))ᶜ ∈ (cofinite : Filter ℕ) :=
    mem_cofinite.2 (by simpa only [compl_compl] using hfin.preimage hi.injOn)
  filter_upwards [hh] with k hk
  exact Or.inl ⟨⟨i k, t k⟩, fun h => hk ⟨_, h, rfl⟩, rfl⟩

/-- The nth derivative of the nth fibre is the last nonempty one. -/
private lemma fibre_rank (n : ℕ) :
    (deriv n : Set (Fibre n)).Nonempty ∧ (deriv (n+1) : Set (Fibre n)) = ∅ := by
  induction n with
  | zero =>
    refine ⟨⟨PUnit.unit, trivial⟩, ?_⟩
    ext x
    simp only [deriv, mem_derivedSet, accPt_iff_nhds, mem_empty_iff_false, iff_false]
    exact fun h => by
      obtain ⟨y, _, hne⟩ := h univ univ_mem
      exact hne (Subsingleton.elim (α := PUnit) _ _)
  | succ n ih =>
    change (deriv (n+1) : Set (OnePoint (Σ _ : ℕ, Fibre n))).Nonempty ∧ _
    have rest (i : ℕ) (t : Fibre n) (k : ℕ) :
        (↑(⟨i,t⟩ : Σ _ : ℕ, Fibre n) : OnePoint (Σ _ : ℕ, Fibre n)) ∈ deriv k ↔
          t ∈ deriv k :=
      Set.ext_iff.1 (deriv_preimage (sigma_embed (F := fun _ : ℕ => Fibre n) i) k) t
    obtain ⟨t, ht⟩ := ih.1
    have top : (∞ : OnePoint (Σ _ : ℕ, Fibre n)) ∈ deriv (n+1) := by
      change AccPt _ (𝓟 (deriv n))
      rw [accPt_iff_nhds]
      intro U hU
      have hh := (tendsto_copies id injective_id (fun _ => t)).eventually_mem hU
      obtain ⟨i, hi⟩ := hh.exists
      exact ⟨_, ⟨hi, (rest i t n).2 ht⟩, OnePoint.coe_ne_infty _⟩
    refine ⟨⟨∞, top⟩, ?_⟩
    have sub : (deriv (n+1) : Set (OnePoint (Σ _ : ℕ, Fibre n))) ⊆ {∞} := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => rfl
      | coe x => exact False.elim (by simpa [ih.2] using (rest x.1 x.2 (n+1)).1 hx)
    change (deriv (n+1+1) : Set (OnePoint (Σ _ : ℕ, Fibre n))) = ∅
    apply eq_empty_iff_forall_notMem.2
    intro x hx
    have hx' := derivedSet_mono _ _ sub hx
    have hxe : x = (∞ : OnePoint (Σ _ : ℕ, Fibre n)) := sub (deriv_antitone (Nat.le_succ _) hx)
    subst x
    obtain ⟨y, hy, hne⟩ := accPt_iff_nhds.1 hx' univ univ_mem
    exact hne (mem_singleton_iff.mp hy.2)

private abbrev Base := ℕ → UnitAddCircle
private abbrev Cyclic (n : ℕ) := ZMod (2 ^ n)
private def roots (i : ℕ) : Set UnitAddCircle :=
  range (ZMod.toAddCircle : Cyclic i → UnitAddCircle)
private def layer (n : ℕ) : Set Base := {x | ∀ i < n, x i ∈ roots i}

private lemma layer_closed (n : ℕ) : IsClosed (layer n) := by
  have h : layer n = ⋂ i, ⋂ _ : i < n, (fun x : Base => x i) ⁻¹' roots i := by
    ext x
    simp [layer]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    (finite_range _).isClosed.preimage (continuous_apply i)

private abbrev Tag := Σ n : ℕ, (layer n) × ℕ
private abbrev Pieces := Σ t : Tag, Fibre t.1
private abbrev Ambient := Base × OnePoint Pieces
private def spaceSet : Set Ambient :=
  {p | p.2.elim True (fun s : Pieces => p.1 = s.1.2.1.val)}
private abbrev Space := spaceSet

private lemma space_closed : IsClosed spaceSet := by
  rw [← isOpen_compl_iff]
  have h : spaceSetᶜ = ⋃ t : Tag, ({t.2.1.val}ᶜ : Set Base) ×ˢ
      range (fun z : Fibre t.1 => (↑(⟨t,z⟩ : Pieces) : OnePoint Pieces)) := by
    ext ⟨x, p⟩
    induction p using OnePoint.rec with
    | infty => simp [spaceSet]
    | coe s =>
      constructor
      · intro hx
        exact mem_iUnion.2 ⟨s.1, hx, ⟨s.2, rfl⟩⟩
      · intro hx
        obtain ⟨t, ht, z, hz⟩ := mem_iUnion.1 hx
        have hts : t = s.1 := congrArg Sigma.fst (OnePoint.coe_injective hz)
        subst t
        exact ht
  rw [h]
  exact isOpen_iUnion fun t => isOpen_compl_singleton.prod (sigma_embed t).isOpen_range

private instance : CompactSpace Space := isCompact_iff_compactSpace.mp space_closed.isCompact

private def base (x : Base) : Space := ⟨(x, ∞), trivial⟩
private def piece (t : Tag) (z : Fibre t.1) : Space := ⟨(t.2.1.val, ↑(⟨t,z⟩ : Pieces)), rfl⟩

private lemma base_cont : Continuous base :=
  (continuous_id.prodMk continuous_const).subtype_mk _

private lemma base_inj : Injective base := fun _ _ h => congrArg (fun p : Space => p.val.1) h

private lemma piece_open (t : Tag) : IsOpenEmbedding (piece t) := by
  have he := sigma_embed (F := fun t : Tag => Fibre t.1) t
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (continuous_const.prodMk he.continuous).subtype_mk _
  · intro x y h
    exact he.injective (congrArg (fun p : Space => p.val.2) h)
  · intro U hU
    convert (he.isOpenMap U hU).preimage (continuous_snd.comp continuous_subtype_val) using 1
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, heq⟩
      refine ⟨z, hz, Subtype.ext (Prod.ext ?_ heq)⟩
      have hp := p.property
      change p.val.2.elim True _ at hp
      change _ = p.val.2 at heq
      rw [← heq] at hp
      exact hp.symm

private lemma space_cases (p : Space) : (∃ x, p = base x) ∨ ∃ t z, p = piece t z := by
  obtain ⟨⟨x,y⟩,h⟩ := p
  induction y using OnePoint.rec with
  | infty => exact Or.inl ⟨x, rfl⟩
  | coe s =>
    change x = s.1.2.1.val at h
    subst x
    exact Or.inr ⟨s.1, s.2, rfl⟩

private lemma piece_deriv (t : Tag) (z : Fibre t.1) (n : ℕ) :
    piece t z ∈ deriv n ↔ z ∈ deriv n :=
  Set.ext_iff.1 (deriv_preimage (piece_open t) n) z

private lemma base_range : range base = ⋂ n, (deriv n : Set Space) := by
  have hp : Preperfect (range base) := by
    apply IsPreconnected.preperfect_of_nontrivial
    · let y : Base := fun _ => ZMod.toAddCircle (1 : ZMod 2)
      refine ⟨base y, mem_range_self _, base 0, mem_range_self _, fun e => ?_⟩
      have hh := congrFun (base_inj e) 0
      have h : (1 : ZMod 2) = 0 := ZMod.toAddCircle_eq_zero.mp hh
      exact one_ne_zero h
    · exact isPreconnected_range base_cont
  apply Subset.antisymm
  · have hh (n : ℕ) : range base ⊆ deriv n := by
      induction n with
      | zero => exact subset_univ _
      | succ n ih => exact (preperfect_iff_subset_derivedSet.1 hp).trans (derivedSet_mono _ _ ih)
    exact subset_iInter hh
  · intro p hp
    rcases space_cases p with ⟨x, rfl⟩ | ⟨t, z, rfl⟩
    · exact mem_range_self _
    · have h := (piece_deriv t z (t.1+1)).1 (mem_iInter.1 hp _)
      rw [(fibre_rank t.1).2] at h
      exact h.elim

private def marked (n : ℕ) : Set Space :=
  range base ∩ closure ((deriv n : Set Space) \ range base)

/-- Copies of sufficiently high rank accumulate on exactly the corresponding base layer. -/
private lemma marked_eq (n : ℕ) : marked n = base '' layer n := by
  apply Subset.antisymm
  · rintro p ⟨⟨x, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    have hc : IsClosed ((fun q : Space => q.val.1) ⁻¹' layer n) :=
      (layer_closed n).preimage (continuous_fst.comp continuous_subtype_val)
    refine (hc.closure_subset_iff.2 ?_) hx
    rintro q ⟨hqd, hqb⟩
    rcases space_cases q with ⟨y, rfl⟩ | ⟨t,z,rfl⟩
    · exact (hqb (mem_range_self _)).elim
    have hn : n ≤ t.1 := by
      by_contra! h
      have hh := deriv_antitone h ((piece_deriv t z n).1 hqd)
      rw [(fibre_rank t.1).2] at hh
      exact hh.elim
    exact fun i hi => t.2.1.property i (hi.trans_le hn)
  · rintro p ⟨x, hx, rfl⟩
    refine ⟨mem_range_self _, ?_⟩
    obtain ⟨z, hz⟩ := (fibre_rank n).1
    let t (j : ℕ) : Tag := ⟨n, ⟨⟨x,hx⟩, j⟩⟩
    have ht : Injective t := fun j k h => congrArg (fun t : Tag => t.2.2) h
    have hlim : Tendsto (fun j => piece (t j) z) cofinite (𝓝 (base x)) := by
      apply IsInducing.subtypeVal.tendsto_nhds_iff.2
      exact tendsto_const_nhds.prodMk_nhds (tendsto_copies (F := fun t : Tag => Fibre t.1) t ht (fun _ => z))
    apply mem_closure_of_tendsto hlim
    exact Eventually.of_forall fun j => ⟨(piece_deriv (t j) z n).2 hz, by
      rintro ⟨y, hy⟩
      exact OnePoint.infty_ne_coe _ (congrArg (fun p : Space => p.val.2) hy)⟩

private lemma marked_invariant (e : Space ≃ₜ Space) (n : ℕ) :
    e ⁻¹' marked n = marked n := by
  have hd (k : ℕ) : e ⁻¹' (deriv k : Set Space) = deriv k :=
    deriv_preimage e.isOpenEmbedding k
  have hb : e ⁻¹' range base = range base := by
    simp only [base_range, preimage_iInter, hd]
  rw [marked, preimage_inter, e.preimage_closure, preimage_sdiff, hb, hd]

private def shift (n : ℕ) (g : Cyclic n) (x : Base) : Base :=
  fun i => (if i = n then ZMod.toAddCircle g else 0) + x i

private lemma shift_zero (n) (x) : shift n 0 x = x := by
  funext i
  simp [shift]

private lemma shift_add (n) (g h : Cyclic n) (x) :
    shift n (g+h) x = shift n g (shift n h x) := by
  funext i
  by_cases hi : i = n <;> simp [shift, hi, add_assoc]

private lemma shift_mem (n k : ℕ) (g : Cyclic n) {x : Base} (hx : x ∈ layer k) :
    shift n g x ∈ layer k := by
  intro i hi
  by_cases h : i = n
  · subst i
    obtain ⟨a, ha⟩ := hx n hi
    exact ⟨g+a, by simp [shift, ha]⟩
  · simpa [shift, h] using hx i hi

private def tagShift (n : ℕ) (g : Cyclic n) (t : Tag) : Tag :=
  ⟨t.1, ⟨⟨shift n g t.2.1.val, shift_mem n _ g t.2.1.property⟩, t.2.2⟩⟩

private def pieceShift (n : ℕ) (g : Cyclic n) (s : Pieces) : Pieces :=
  ⟨tagShift n g s.1, s.2⟩

private lemma pieceShift_zero (n) (s) : pieceShift n 0 s = s := by
  obtain ⟨⟨k, ⟨⟨x,hx⟩,j⟩⟩,z⟩ := s
  simp [pieceShift, tagShift, shift_zero]

private lemma pieceShift_add (n) (g h : Cyclic n) (s) :
    pieceShift n (g+h) s = pieceShift n g (pieceShift n h s) := by
  obtain ⟨⟨k, ⟨⟨x,hx⟩,j⟩⟩,z⟩ := s
  simp [pieceShift, tagShift, shift_add]

private def pieceHomeo (n : ℕ) (g : Cyclic n) : Pieces ≃ₜ Pieces where
  toFun := pieceShift n g
  invFun := pieceShift n (-g)
  left_inv s := by rw [← pieceShift_add, neg_add_cancel, pieceShift_zero]
  right_inv s := by rw [← pieceShift_add, add_neg_cancel, pieceShift_zero]
  continuous_toFun := continuous_sigma fun t =>
    continuous_sigmaMk (σ := fun t : Tag => Fibre t.1) (i := tagShift n g t)
  continuous_invFun := continuous_sigma fun t =>
    continuous_sigmaMk (σ := fun t : Tag => Fibre t.1) (i := tagShift n (-g) t)

private def spaceShift (n : ℕ) (g : Cyclic n) (p : Space) : Space :=
  ⟨(shift n g p.val.1, OnePoint.map (pieceShift n g) p.val.2), by
    obtain ⟨⟨x,y⟩,hy⟩ := p
    induction y using OnePoint.rec with
    | infty => trivial
    | coe s =>
      change x = s.1.2.1.val at hy
      subst x
      rfl⟩

private abbrev finiteAction (n : ℕ) : AddAction (Cyclic n) Space where
  vadd := spaceShift n
  zero_vadd p := by
    apply Subtype.ext
    apply Prod.ext
    · exact shift_zero n _
    · change OnePoint.map (pieceShift n 0) p.val.2 = p.val.2
      rw [show pieceShift n 0 = id from funext (pieceShift_zero n), OnePoint.map_id]
      rfl
  add_vadd g h p := by
    apply Subtype.ext
    apply Prod.ext
    · exact shift_add n g h _
    · change OnePoint.map (pieceShift n (g+h)) p.val.2 =
        OnePoint.map (pieceShift n g) (OnePoint.map (pieceShift n h) p.val.2)
      rw [show pieceShift n (g+h) = pieceShift n g ∘ pieceShift n h from
        funext (pieceShift_add n g h), OnePoint.map_comp]
      rfl

private lemma finite_free (n : ℕ) : IsFreeAction (Cyclic n) Space (finiteAction n) := by
  refine ⟨fun g => ?_, fun g hg p hp => ?_⟩
  · change Continuous (spaceShift n g)
    have hc : Continuous (shift n g) := continuous_pi fun i =>
      continuous_const.add (continuous_apply i)
    have hp : Continuous (OnePoint.map (pieceShift n g)) := by
      convert (pieceHomeo n g).onePointCongr.continuous using 1
      funext x
      induction x using OnePoint.rec <;> rfl
    apply Continuous.subtype_mk
    exact (hc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hp.comp (continuous_snd.comp continuous_subtype_val))
  · have hh := congrArg (fun p : Space => p.val.1 n) hp
    change (if n = n then ZMod.toAddCircle g else 0) + p.val.1 n = p.val.1 n at hh
    exact hg (by simpa using hh)

private lemma marked_mem_iff (n : ℕ) (p : Space) :
    p ∈ marked n ↔ p ∈ base '' layer n := by rw [marked_eq]

private def baseMarked (n : ℕ) (x : layer n) : marked n :=
  ⟨base x.val, marked_eq n ▸ ⟨x.val, x.property, rfl⟩⟩

/-- Connected components are the cylinders obtained by fixing the finite prefix. -/
private lemma marked_components (n : ℕ) (x y : marked n) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      ∀ i < n, x.val.val.1 i = y.val.val.1 i := by
  constructor
  · intro h i hi
    have hm : x ∈ connectedComponent y := ConnectedComponents.coe_eq_coe'.1 h
    let f (z : marked n) := z.val.val.1 i
    have hf : Continuous f :=
      (continuous_apply i).comp (continuous_fst.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    have hfin : (f '' connectedComponent y).Finite := by
      apply (finite_range (ZMod.toAddCircle : Cyclic i → UnitAddCircle)).subset
      rintro _ ⟨z, _, rfl⟩
      have hz := (marked_mem_iff n z.val).1 z.property
      obtain ⟨v, hv, he⟩ := hz
      have hh := congrArg (fun p : Space => p.val.1 i) he
      change v i = f z at hh
      exact hh ▸ hv i hi
    have hpre : IsPreconnected (f '' connectedComponent y) :=
      isPreconnected_connectedComponent.image f hf.continuousOn
    by_contra! hne
    exact (hpre.infinite_of_nontrivial
      ⟨f x, mem_image_of_mem f hm, f y, mem_image_of_mem f mem_connectedComponent, hne⟩) hfin
  · intro h
    apply ConnectedComponents.coe_eq_coe'.2
    let S : Set Base := Set.pi univ (fun i => if i < n then {y.val.val.1 i} else univ)
    have hS : IsPreconnected S :=
      isPreconnected_univ_pi fun i => by split <;> simp [isPreconnected_singleton, isPreconnected_univ]
    have hm (z : marked n) : z.val.val.1 ∈ layer n := by
      have hz := (marked_mem_iff n z.val).1 z.property
      obtain ⟨v, hv, hvz⟩ := hz
      exact (congrArg (fun p : Space => p.val.1) hvz) ▸ hv
    let f (v : S) : marked n := baseMarked n ⟨v.val, fun i hi => by
      have hv := v.property i (mem_univ i)
      change v.val i ∈ (if i < n then {y.val.val.1 i} else univ) at hv
      rw [if_pos hi, mem_singleton_iff] at hv
      exact hv.symm ▸ hm y i hi⟩
    have hf : Continuous f := (base_cont.comp continuous_subtype_val).subtype_mk _
    have hpoint (z : marked n) (hz : z.val.val.1 ∈ S) : z ∈ range f := by
      refine ⟨⟨z.val.val.1, hz⟩, ?_⟩
      have hz' := (marked_mem_iff n z.val).1 z.property
      obtain ⟨v, _, hv⟩ := hz'
      apply Subtype.ext
      change base z.val.val.1 = z.val
      rw [← hv]
      rfl
    have hxS : x.val.val.1 ∈ S := by
      intro i _
      by_cases hi : i < n <;> simp [hi, h i]
    have hyS : y.val.val.1 ∈ S := by
      intro i _
      by_cases hi : i < n <;> simp [hi]
    let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
    exact (isPreconnected_range hf).subset_connectedComponent (hpoint y hyS) (hpoint x hxS)

private instance (n : ℕ) : Finite (ConnectedComponents (marked n)) := by
  let f (v : ∀ i : Fin n, Cyclic i.val) : Base :=
    fun i => if h : i < n then ZMod.toAddCircle (v ⟨i,h⟩) else 0
  let g (v : ∀ i : Fin n, Cyclic i.val) : marked n :=
    baseMarked n ⟨f v, fun i hi => ⟨v ⟨i,hi⟩, by simp [f, hi]⟩⟩
  apply Finite.of_surjective (ConnectedComponents.mk ∘ g)
  intro c
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
  have hz := (marked_mem_iff n z.val).1 z.property
  obtain ⟨x, hx, he⟩ := hz
  have hh (i : Fin n) : ∃ a : Cyclic i.val, ZMod.toAddCircle a = x i.val := hx i.val i.isLt
  choose v hv using hh
  refine ⟨v, (marked_components n _ _).2 fun i hi => ?_⟩
  change f v i = z.val.val.1 i
  rw [← he]
  simpa [f, hi, base] using hv ⟨i, hi⟩

private def halfRoot (n : ℕ) : Prufer2 :=
  ⟨ZMod.toAddCircle (1 : Cyclic (n+1)), ⟨n+1, by
    rw [← map_nsmul, nsmul_eq_mul]
    simp⟩⟩

private lemma halfRoot_ne : halfRoot 0 ≠ 0 := by
  intro h
  have hh : ZMod.toAddCircle (1 : ZMod 2) = 0 :=
    congrArg (fun x : Prufer2 => x.val) h
  exact one_ne_zero (ZMod.toAddCircle_eq_zero.1 hh)

private lemma halfRoot_mul (n : ℕ) : (2^n : ℕ) • halfRoot n = halfRoot 0 := by
  apply Subtype.ext
  change (2^n : ℕ) • (ZMod.toAddCircle (1 : Cyclic (n+1))) =
    ZMod.toAddCircle (1 : ZMod 2)
  rw [show (1 : Cyclic (n+1)) = (1 : ℕ) by simp,
    show (1 : ZMod 2) = (1 : ℕ) by simp, ZMod.toAddCircle_natCast,
    ZMod.toAddCircle_natCast, ← AddCircle.coe_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp

private lemma finite_prufer_trivial {Y : Type} [Finite Y] [AddAction Prufer2 Y] (y : Y) :
    halfRoot 0 +ᵥ y = y := by
  let M := Nat.card (Additive (Equiv.Perm Y))
  let p := AddAction.toPermHom Prufer2 Y (halfRoot M)
  obtain ⟨j, hj⟩ := (halfRoot M).property
  have hp : (2^j : ℕ) • p = 0 := by
    rw [← map_nsmul]
    simp [show (2 ^ j : ℕ) • halfRoot M = 0 from Subtype.ext hj]
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_iff_nsmul_eq_zero.2 hp)
  have hle : k ≤ M := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    exact (hk ▸ addOrderOf_le_card (x := p)).trans (Nat.le_of_lt M.lt_two_pow_self)
  have hz : (2^M : ℕ) • p = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (hk ▸ Nat.pow_dvd_pow 2 hle)
  rw [← map_nsmul, halfRoot_mul] at hz
  exact congrArg (fun e : Additive (Equiv.Perm Y) => e.toMul y) hz

private abbrev componentAction {G Y : Type} [AddGroup G]
    [TopologicalSpace Y] [AddAction G Y] (hc : ∀ g : G, Continuous fun y : Y => g +ᵥ y) :
    AddAction G (ConnectedComponents Y) where
  vadd g := Quotient.map (fun y : Y => g +ᵥ y) (by
    intro x y he
    apply Quotient.exact
    exact ConnectedComponents.coe_eq_coe'.2 ((hc g).mapsTo_connectedComponent y
      (ConnectedComponents.coe_eq_coe'.1 (Quotient.sound he))))
  zero_vadd c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk ((0 : G) +ᵥ y) = _
    rw [zero_vadd]
  add_vadd g h c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk ((g+h) +ᵥ y) = ConnectedComponents.mk (g +ᵥ (h +ᵥ y))
    rw [add_vadd]

private lemma no_prufer (a : AddAction Prufer2 Space) : ¬ IsFreeAction Prufer2 Space a := by
  let := a
  rintro ⟨hc, hf⟩
  let : ContinuousConstVAdd Prufer2 Space := ⟨hc⟩
  have preserve (n : ℕ) (g : Prufer2) (p : Space) (hp : p ∈ marked n) :
      g +ᵥ p ∈ marked n := by
    have hh := marked_invariant (Homeomorph.vadd (α := Space) g) n
    exact (Set.ext_iff.1 hh p).2 hp
  have hzero (n : ℕ) : (0 : Base) ∈ layer n :=
    fun i _ => ⟨0, map_zero _⟩
  have hcoord (i : ℕ) : ((halfRoot 0 +ᵥ base 0 : Space).val.1) i = 0 := by
    let n := i+1
    let : AddAction Prufer2 (marked n) :=
      { vadd := fun g p => ⟨g +ᵥ p.val, preserve n g p.val p.property⟩
        zero_vadd := fun p => Subtype.ext (zero_vadd _ _)
        add_vadd := fun g h p => Subtype.ext (add_vadd _ _ _) }
    let := componentAction (G := Prufer2) (Y := marked n)
      (fun g => ((hc g).comp continuous_subtype_val).subtype_mk _)
    let p : marked n := baseMarked n ⟨0, hzero n⟩
    have h : ConnectedComponents.mk (halfRoot 0 +ᵥ p) = ConnectedComponents.mk p :=
      finite_prufer_trivial (ConnectedComponents.mk p)
    exact (marked_components n _ _).1 h i (Nat.lt_succ_self i)
  apply hf (halfRoot 0) halfRoot_ne (base 0)
  have he := preserve 0 (halfRoot 0) (base 0) (baseMarked 0 ⟨0, hzero 0⟩).property
  rw [marked_eq] at he
  obtain ⟨x, _, hx⟩ := he
  have hx0 : x = 0 := funext fun i =>
    (congrArg (fun p : Space => p.val.1 i) hx).trans (hcoord i)
  exact hx.symm.trans (congrArg base hx0)

end
end OMA.Mo187968

open OMA.Mo187968 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187968.main) := by
  intro h
  obtain ⟨a, ha⟩ := h Space (fun n => ⟨finiteAction n, finite_free n⟩)
  exact no_prufer a ha
