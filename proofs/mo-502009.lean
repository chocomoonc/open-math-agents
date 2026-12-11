import OMAStatements.S_mo_502009

/-!
# A completely regular Hausdorff space with no Fan–Gottesman base

For the first question of Jakobian (MathOverflow 502009), take the punctured
Boolean cube `Y = 2^I ∖ {0}` on the uncountable index set `I = Set ℕ`.
The counterexample is the ordinary product `ℝ × Y^I`. The real factor
supplies a boundary point and the outer power supplies a coordinate that
the closure of the chosen basic open set ignores. In that free coordinate
we use a discrete family of single-coordinate points in the punctured cube.

Source: https://mathoverflow.net/questions/502009
Statement registration: @huddster2000
Credit: @jh005479-sudo
-/

namespace FGCounterexample

open Set Filter Function TopologicalSpace Topology

abbrev Index := Set ℕ

theorem index_uncountable : Uncountable Index := by
  rw [uncountable_iff_forall_not_surjective]
  exact fun f => cantor_surjective f

theorem freeIndex (s : Set Index) (hs : s.Countable) : ∃ j, j ∉ s := by
  let _ := index_uncountable
  by_contra! h
  exact Set.not_countable_univ (α := Index) (hs.mono fun i _ => h i)

noncomputable def signature (J : Finset ℕ) (x : Index) : Finset ℕ := by
  classical
  exact J.filter (· ∈ x)

private theorem finite_signatures (K : Finset Index) :
    ∃ J : Finset ℕ, Set.InjOn (signature J) (K : Set Index) := by
  classical
  have witness (p : Index × Index) : ∃ z : ℕ, p.1 ≠ p.2 → ¬ (z ∈ p.1 ↔ z ∈ p.2) := by
    by_cases hp : p.1 = p.2
    · exact ⟨0, fun h => (h hp).elim⟩
    · obtain ⟨z, hz⟩ : ∃ z, ¬ (z ∈ p.1 ↔ z ∈ p.2) := by
        by_contra! ha
        exact hp (Set.ext ha)
      exact ⟨z, fun _ => hz⟩
  let pick := fun p => (witness p).choose
  let J := (K.product K).image pick
  refine ⟨J, ?_⟩
  intro x hx y hy e
  by_contra hxy
  have hz : pick (x,y) ∈ J := Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩
  apply (witness (x,y)).choose_spec hxy
  have he : pick (x,y) ∈ signature J x ↔ pick (x,y) ∈ signature J y := by rw [e]
  simpa [signature, hz] using he

/-- A countable family of finite lookup tables realizes every finite list of coordinate prescriptions up to an arbitrary choice from the dense sequence. -/
theorem separablePower (A : Type) [TopologicalSpace A] [SeparableSpace A] [Nonempty A] :
    SeparableSpace (Index → A) := by
  classical
  let emit (w : Finset ℕ × (Finset ℕ →₀ ℕ)) (i : Index) : A :=
    denseSeq A (w.2 (signature w.1 i))
  apply SeparableSpace.of_denseRange emit
  apply denseRange_iff_closure_range.mpr
  apply Set.eq_univ_of_forall
  intro z
  rw [mem_closure_iff]
  intro U hU hz
  obtain ⟨K, u, hu, hsub⟩ := isOpen_pi_iff.mp hU z hz
  obtain ⟨J, hj⟩ := finite_signatures K
  have samples (i : Index) : ∃ n : ℕ, i ∈ K → denseSeq A n ∈ u i := by
    by_cases hi : i ∈ K
    · obtain ⟨v, hv, n, rfl⟩ := (denseRange_denseSeq A).inter_open_nonempty
          (u i) (hu i hi).1 ⟨z i,(hu i hi).2⟩
      exact ⟨n,fun _ => hv⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose sample supported using samples
  let table : Finset ℕ →₀ ℕ := ∑ i ∈ K, Finsupp.single (signature J i) (sample i)
  refine ⟨emit (J,table),hsub ?_,⟨(J,table),rfl⟩⟩
  intro i hi
  change denseSeq A (table (signature J i)) ∈ u i
  have lookup : table (signature J i) = sample i := by
    simp only [table, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj' hji
      apply Finsupp.single_eq_of_ne
      exact fun e => hji (hj hj' hi e.symm)
    · exact fun hn => (hn hi).elim
  simpa [lookup] using supported i hi

/-- Every open set has a closure invariant under changing one whole coordinate. Only countably many finite cylinders are needed near its dense sample. -/
theorem unused_factor {A : Type} [TopologicalSpace A] [SeparableSpace A] [Nonempty A]
    (V : Set (ℝ × (Index → A))) (hV : IsOpen V) :
    ∃ i : Index, ∀ (t : ℝ) (f : Index → A) (a : A),
      (t, f) ∈ closure V → (t, Function.update f i a) ∈ closure V := by
  classical
  let _ := separablePower A
  let D := denseSeq (ℝ × (Index → A))
  have hd : DenseRange D := denseRange_denseSeq _
  have cylinder (n : ℕ) : ∃ K : Finset Index, ∀ i ∉ K, ∀ a : A,
      D n ∈ V → ((D n).1, Function.update (D n).2 i a) ∈ V := by
    by_cases hv : D n ∈ V
    · have ho : IsOpen ((fun f : Index → A => ((D n).1,f)) ⁻¹' V) :=
        hV.preimage (continuous_const.prodMk continuous_id)
      obtain ⟨K,u,hu,hs⟩ := isOpen_pi_iff.mp ho (D n).2 hv
      refine ⟨K,fun i hi a _ => hs ?_⟩
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simpa [Function.update_of_ne hji] using (hu j hj).2
    · exact ⟨∅, fun _ _ _ h => (hv h).elim⟩
  choose supports hsup using cylinder
  obtain ⟨i, hi⟩ := freeIndex (⋃ n, (supports n : Set Index))
    (Set.countable_iUnion fun n => (supports n).finite_toSet.countable)
  refine ⟨i, fun t f a htf => ?_⟩
  let T (x : ℝ × (Index → A)) := (x.1,Function.update x.2 i a)
  have cont : Continuous T :=
    continuous_fst.prodMk ((continuous_update i).comp (continuous_snd.prodMk continuous_const))
  have hmap : MapsTo T (V ∩ range D) V := by
    rintro _ ⟨h, n,rfl⟩
    exact hsup n i (fun h => hi (Set.mem_iUnion.mpr ⟨n,h⟩)) a h
  have hdense : V ⊆ closure (V ∩ range D) := by
    intro x hx
    rw [mem_closure_iff]
    intro O hO hxo
    obtain ⟨y,⟨hyO,hyV⟩,hyD⟩ := hd.inter_open_nonempty (O ∩ V) (hO.inter hV) ⟨x,hxo,hx⟩
    exact ⟨y,hyO,hyV,hyD⟩
  exact hmap.closure cont ((closure_minimal hdense isClosed_closure) htf)

abbrev Cube := Index → Bool
abbrev Y := {x : Cube // ∃ i, x i = true}

instance : Nonempty Y := ⟨⟨fun _ => true, ∅,rfl⟩⟩

theorem open_nonzero : IsOpen {x : Cube | ∃ i, x i = true} := by
  have eq : {x : Cube | ∃ i, x i = true} = ⋃ i : Index, (fun x : Cube => x i) ⁻¹' {true} := by
    ext x
    simp
  rw [eq]
  exact isOpen_iUnion fun i => (isOpen_discrete _).preimage (continuous_apply i)

theorem separableY : SeparableSpace Y := by
  let _ := separablePower Bool
  exact open_nonzero.isOpenEmbedding_subtypeVal.separableSpace

noncomputable def planted (i : Index) (x : Cube) : Y := by
  classical
  exact ⟨Function.update x i true,i,by simp⟩

private theorem planted_cont (i : Index) : Continuous (planted i) := by
  classical
  apply Continuous.subtype_mk
  exact (continuous_update i).comp (continuous_id.prodMk continuous_const)

/-- Every sequence of nonempty open sets in the punctured cube meets a common compact face. Plant a true entry at one index outside all the cylinder supports. -/
theorem cluster_open (O : ℕ → Set Y) (ho : ∀ n, IsOpen (O n)) (hne : ∀ n, (O n).Nonempty) :
    ∃ y : Y, ∃ v : ℕ → Y, (∀ n, v n ∈ O n) ∧ MapClusterPt y atTop v := by
  classical
  choose x hx using hne
  have support (n : ℕ) : ∃ J : Finset Index,
      ∀ i ∉ J, planted i (x n).1 ∈ O n := by
    obtain ⟨U,hU,e⟩ := isOpen_induced_iff.mp (ho n)
    have hm : (x n).1 ∈ U := by simpa [← e] using hx n
    obtain ⟨J,u,hu,hs⟩ := isOpen_pi_iff.mp hU (x n).1 hm
    refine ⟨J,fun i hi => ?_⟩
    rw [← e]
    apply hs
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simpa [planted, Function.update_of_ne hji] using (hu j hj).2
  choose J hJ using support
  obtain ⟨i,hi⟩ := freeIndex (⋃ n, (J n : Set Index))
      (Set.countable_iUnion fun n => (J n).finite_toSet.countable)
  let v := fun n => planted i (x n).1
  have hval : ∀ n, v n ∈ O n := fun n =>
    hJ n i (fun h => hi (Set.mem_iUnion.mpr ⟨n,h⟩))
  have hc : IsCompact (range (planted i)) := isCompact_range (planted_cont i)
  obtain ⟨y,_,hy⟩ := hc.exists_mapClusterPt_of_frequently (f := v) (l := atTop)
    (Filter.Eventually.frequently <| Filter.Eventually.of_forall fun n => ⟨(x n).1,rfl⟩)
  exact ⟨y,v,hval,hy⟩

noncomputable def spike (n : ℕ) : Y := by
  classical
  exact ⟨fun i => decide (i = ({n} : Index)),{n},by simp⟩

theorem spike_eq (n : ℕ) (i : Index) : (spike n).1 i = true ↔ i = ({n} : Index) := by
  classical
  simp [spike]

abbrev X := ℝ × (Index → Y)

theorem boundary_sequence {E : Set ℝ} (he : IsClosed E) (h₀ : 0 ∈ E) (h₂ : 2 ∉ E) :
    ∃ t ∈ E, ∃ r : ℕ → ℝ, (∀ n, r n ∉ E) ∧ Tendsto r atTop (𝓝 t) := by
  have hn : ¬ IsOpen E := by
    intro h
    have hall := IsClopen.eq_univ ⟨he,h⟩ ⟨0,h₀⟩
    exact h₂ (hall ▸ Set.mem_univ 2)
  have hs : ∃ t ∈ E, t ∈ closure Eᶜ := by
    by_contra! h
    apply hn
    rw [← interior_eq_iff_isOpen]
    apply Set.Subset.antisymm interior_subset
    intro t ht
    simpa [closure_compl] using h t ht
  obtain ⟨t,ht,hb⟩ := hs
  obtain ⟨r,hr,hlim⟩ := mem_closure_iff_seq_limit.mp hb
  exact ⟨t,ht,r,hr,hlim⟩

/-- At any point of the ambient space, a true coordinate in the free block gives a neighborhood that meets at most one of these singleton sets. -/
theorem spike_graph_closed (r : ℕ → ℝ) (f : Index → Y) (i : Index) :
    IsClosed (⋃ n, { (r n, Function.update f i (spike n)) } : Set X) := by
  classical
  apply LocallyFinite.isClosed_iUnion _ (fun _ => isClosed_singleton)
  intro x
  obtain ⟨j,hj⟩ := (x.2 i).2
  let s : Set X := {v | (v.2 i).1 j = true}
  have h1 : Continuous (fun v : X => v.2 i) := (continuous_apply i).comp continuous_snd
  have h2 : Continuous (fun v : X => (v.2 i).1) := continuous_subtype_val.comp h1
  have hg : Continuous (fun v : X => (v.2 i).1 j) := (continuous_apply j).comp h2
  have hs : IsOpen s := (isOpen_discrete ({true} : Set Bool)).preimage hg
  refine ⟨s,hs.mem_nhds hj,Set.Subsingleton.finite ?_⟩
  have eq_of_hit (n : ℕ) (h : ({(r n,Function.update f i (spike n))} ∩ s).Nonempty) :
      j = ({n} : Index) := by
    obtain ⟨v,hv,hs'⟩ := h
    obtain rfl : v = (r n,Function.update f i (spike n)) := hv
    exact (spike_eq n j).mp (by simpa [s] using hs')
  intro a ha b hb
  simpa using (eq_of_hit a ha).symm.trans (eq_of_hit b hb)

/-- A neighborhood of the whole boundary fiber cannot have closure disjoint from the spike graph. Its complement would supply a locally finite sequence of nonempty open sets in the punctured cube. -/
theorem no_shrink {V W : Set X} (hW : IsOpen W) (incl : closure V ⊆ W)
    (i : Index) (f : Index → Y) (t : ℝ) (r : ℕ → ℝ)
    (hlim : Tendsto r atTop (𝓝 t))
    (hfib : ∀ z : Y, (t,Function.update f i z) ∈ closure V)
    (avoid : ∀ n, (r n,Function.update f i (spike n)) ∉ closure W) : False := by
  classical
  let ins (u : ℝ × Y) : X := (u.1,Function.update f i u.2)
  have hin : Continuous ins := continuous_fst.prodMk (continuous_const.update i continuous_snd)
  let O (n : ℕ) : Set Y := {z | ins (r n,z) ∉ closure W}
  have ho (n : ℕ) : IsOpen (O n) :=
    isClosed_closure.isOpen_compl.preimage (hin.comp (continuous_const.prodMk continuous_id))
  have hne (n : ℕ) : (O n).Nonempty := ⟨spike n,avoid n⟩
  obtain ⟨y,v,hv,hy⟩ := cluster_open O ho hne
  have hRect : ins ⁻¹' W ∈ 𝓝 (t,y) := (hW.preimage hin).mem_nhds (incl (hfib y))
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hRect
  obtain ⟨A,hA,B,hB,hbox⟩ := hRect
  have hf := (mapClusterPt_iff_frequently.mp hy B hB).and_eventually (hlim hA)
  obtain ⟨n,hnB,hnA⟩ := hf.exists
  exact hv n (subset_closure (hbox ⟨hnA,hnB⟩))

/-- Apply the shrinking axiom to the complement of the closed spike graph. -/
theorem no_basis (B : Set (Set X)) (hb : OMA.S_mo_502009.IsFanGottesmanBase B) : False := by
  classical
  obtain ⟨basis,_,_,_,_,shrink⟩ := hb
  let f : Index → Y := fun _ => Classical.choice (inferInstance : Nonempty Y)
  let G : Set X := {x | x.1 < 1}
  have hg : IsOpen G := isOpen_lt continuous_fst continuous_const
  obtain ⟨V,hVB,h₀,hVG⟩ := basis.exists_subset_of_mem_open (a := (0,f)) (by norm_num [G]) hg
  have hv : IsOpen V := basis.isOpen hVB
  let _ := separableY
  obtain ⟨i,sat⟩ := unused_factor V hv
  let E : Set ℝ := (fun t : ℝ => (t,f)) ⁻¹' closure V
  have he : IsClosed E := isClosed_closure.preimage (continuous_id.prodMk continuous_const)
  have hC : closure V ⊆ {x : X | x.1 ≤ 1} :=
    closure_minimal (fun x hx => (show x.1 < 1 from hVG hx).le) (isClosed_le continuous_fst continuous_const)
  have h₂ : (2 : ℝ) ∉ E := fun h => (by norm_num : ¬ (2 : ℝ) ≤ 1) (hC h)
  obtain ⟨t,ht,r,hr,hlim⟩ := boundary_sequence he (subset_closure h₀) h₂
  let F : Set X := ⋃ n, {(r n,Function.update f i (spike n))}
  have hf : IsClosed F := spike_graph_closed r f i
  have disj : closure V ⊆ Fᶜ := by
    intro x hx h
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    obtain rfl : x = (r n,Function.update f i (spike n)) := hn
    have back := sat (r n) (Function.update f i (spike n)) (f i) hx
    exact hr n (by simpa [E] using back)
  obtain ⟨W,hWB,hVW,hWF⟩ := shrink V hVB Fᶜ hf.isOpen_compl disj
  refine no_shrink (basis.isOpen hWB) hVW i f t r hlim (fun z => sat t f z ht) ?_
  intro n h
  exact hWF h (Set.mem_iUnion.mpr ⟨n,rfl⟩)

end FGCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_502009.main) := by
  intro all
  obtain ⟨B,hB⟩ := all FGCounterexample.X
  exact FGCounterexample.no_basis B hB
