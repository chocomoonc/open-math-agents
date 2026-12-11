-- Credit: @longvvy
import OMAReductions.R_arxiv_2609_07551_R1
import Mathlib

/-!
Proof of `OMA.R_arxiv_2609_07551_R1.H3`:
Removing a fixed orthogonal summand `D ≠ ⊥` while preserving `ContDiffOn ℝ ∞`,
`CubicSymmetric`, and `MidpointInvariant`, and showing that constancy of the
projected connection tensor `L` on `ball 0 s` forces `fderiv ℝ K p = 0`.
-/

namespace OMA.P_arxiv_2609_07551_R1_H3

open OMA.S_arxiv_2609_07551
open Set Metric
open scoped ContDiff InnerProductSpace

private lemma clm_comp_fderiv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F →L[ℝ] G) (f : E → F) (x : E) (hf : HasFDerivAt f (fderiv ℝ f x) x) :
    fderiv ℝ (g ∘ f) x = g.comp (fderiv ℝ f x) :=
  (g.hasFDerivAt.comp x hf).fderiv

private noncomputable def midLM {d m : ℕ}
    (ι_clm : Space m →L[ℝ] Space d) (π : Space d →L[ℝ] Space m)
    (T : ConnectionTensor d) : ConnectionTensor m :=
  LinearMap.mkContinuous
    { toFun := fun u => π.comp ((T (ι_clm u)).comp ι_clm)
      map_add' := fun u₁ u₂ => by ext v; simp
      map_smul' := fun r u => by ext v; simp }
    (‖π‖ * ‖T‖ * ‖ι_clm‖ * ‖ι_clm‖)
    (fun u => by
      calc ‖π.comp ((T (ι_clm u)).comp ι_clm)‖
          ≤ ‖π‖ * ‖(T (ι_clm u)).comp ι_clm‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖π‖ * (‖T (ι_clm u)‖ * ‖ι_clm‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ ≤ ‖π‖ * ((‖T‖ * ‖ι_clm u‖) * ‖ι_clm‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖π‖ * ((‖T‖ * (‖ι_clm‖ * ‖u‖)) * ‖ι_clm‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = (‖π‖ * ‖T‖ * ‖ι_clm‖ * ‖ι_clm‖) * ‖u‖ := by ring)

private lemma midLM_opNorm {d m : ℕ}
    (ι_clm : Space m →L[ℝ] Space d) (π : Space d →L[ℝ] Space m) (T : ConnectionTensor d) :
    ‖midLM ι_clm π T‖ ≤ (‖π‖ * ‖ι_clm‖ * ‖ι_clm‖) * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  calc ‖π.comp ((T (ι_clm u)).comp ι_clm)‖
      ≤ ‖π‖ * ‖(T (ι_clm u)).comp ι_clm‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖π‖ * (‖T (ι_clm u)‖ * ‖ι_clm‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖π‖ * ((‖T‖ * ‖ι_clm u‖) * ‖ι_clm‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖π‖ * ((‖T‖ * (‖ι_clm‖ * ‖u‖)) * ‖ι_clm‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = (‖π‖ * ‖ι_clm‖ * ‖ι_clm‖ * ‖T‖) * ‖u‖ := by ring

private lemma midLM_contDiffOn {d m : ℕ}
    (ι_clm : Space m →L[ℝ] Space d) (π : Space d →L[ℝ] Space m)
    {f : Space m → ConnectionTensor d} {s : Set (Space m)} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun w => midLM ι_clm π (f w)) s := by
  change ContDiffOn ℝ ∞ (midLM ι_clm π ∘ f) s
  refine ContDiff.comp_contDiffOn (IsBoundedLinearMap.contDiff ?_) hf
  refine ⟨⟨fun T₁ T₂ => ?_, fun c T => ?_⟩,
    ⟨max (‖π‖ * ‖ι_clm‖ * ‖ι_clm‖) 1, by positivity, fun T =>
      (midLM_opNorm ι_clm π T).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg T))⟩⟩
  · ext u v; simp [midLM]
  · ext u v; simp [midLM]

private lemma blm_comp_affine_fderiv_apply {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (r : G → H) (hr : IsBoundedLinearMap ℝ r)
    (K : F → G) (Ω : Set F) (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω)
    (p : F) (hp : p ∈ Ω) (ι : E → F) (hι : IsBoundedLinearMap ℝ ι) (l' : E) :
    fderiv ℝ (fun w => r (K (p + ι w))) 0 l' = r ((fderiv ℝ K p) (ι l')) := by
  have hcdK : ContDiffAt ℝ 1 K p := (hK.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  have hhasK : HasFDerivAt K (fderiv ℝ K p) p := (hcdK.hasStrictFDerivAt (by simp)).hasFDerivAt
  have hhas_g : HasFDerivAt (fun w => p + ι w) hι.toContinuousLinearMap 0 := by
    have h0 : HasFDerivAt (fun w => ι w) hι.toContinuousLinearMap 0 := hι.hasFDerivAt
    simpa using h0.const_add p
  have hι0 : ι 0 = 0 := hι.toLinearMap.map_zero
  have hhasK0 : HasFDerivAt K (fderiv ℝ K p) (p + ι 0) := by
    simpa [hι0] using hhasK
  have hhas_Kg : HasFDerivAt (fun w => K (p + ι w))
      ((fderiv ℝ K p).comp hι.toContinuousLinearMap) 0 :=
    hhasK0.comp 0 hhas_g
  have hhas_L : HasFDerivAt (fun w => r (K (p + ι w)))
      (hr.toContinuousLinearMap.comp ((fderiv ℝ K p).comp hι.toContinuousLinearMap)) 0 :=
    (hr.hasFDerivAt (x := K (p + ι 0))).comp 0 hhas_Kg
  exact congrArg (fun φ : E →L[ℝ] H => φ l') hhas_L.fderiv

private lemma clm_const_add_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : F) (ι : E →L[ℝ] F) (c : ℝ → E) (t : ℝ) (hc : ContDiffAt ℝ 2 c t) :
    ContDiffAt ℝ 2 (fun τ => p + ι (c τ)) t :=
  contDiffAt_const.add (ι.contDiff.contDiffAt.comp t hc)

private lemma clm_const_add_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : F) (ι : E →L[ℝ] F) (c : ℝ → E) (t : ℝ) (hc : ContDiffAt ℝ 2 c t) :
    deriv (fun τ => p + ι (c τ)) t = ι (deriv c t) := by
  have hdiff : DifferentiableAt ℝ c t := hc.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun τ => ι (c τ)) (ι (deriv c t)) t :=
    ι.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have h2 : HasDerivAt (fun τ => p + ι (c τ)) (0 + ι (deriv c t)) t :=
    (hasDerivAt_const t p).add h1
  simpa using h2.deriv

private lemma clm_deriv_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : F) (ι : E →L[ℝ] F) (c : ℝ → E) (t : ℝ) (hc : ContDiffAt ℝ 2 c t) :
    deriv (deriv (fun τ => p + ι (c τ))) t = ι (deriv (deriv c) t) := by
  have hnhds : ∀ᶠ τ in nhds t, ContDiffAt ℝ 2 c τ := hc.eventually (by norm_num)
  have hev : deriv (fun τ => p + ι (c τ)) =ᶠ[nhds t] fun τ => ι (deriv c τ) := by
    filter_upwards [hnhds] with τ hτ
    exact clm_const_add_deriv p ι c τ hτ
  have hcd1 : ContDiffAt ℝ 1 (deriv c) t := hc.derivWithin (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv c) t := hcd1.differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun τ => ι (deriv c τ)) (ι (deriv (deriv c) t)) t :=
    ι.hasFDerivAt.comp_hasDerivAt t hderiv_diff.hasDerivAt
  rw [hev.deriv_eq, h2.deriv]

private lemma add_add_add_cancel {G : Type*} [AddCommGroup G] (p a b c d : G)
    (h : (p + a) + (p + b) = (p + c) + (p + d)) : a + b = c + d := by
  have h1 : p + (p + (a + b)) = p + (p + (c + d)) := by
    calc p + (p + (a + b)) = (p + a) + (p + b) := by abel
      _ = (p + c) + (p + d) := h
      _ = p + (p + (c + d)) := by abel
  exact add_left_cancel (add_left_cancel h1)

private lemma fderiv_cubicSymmetric {d : ℕ} {Ω : Set (Space d)} {K : Space d → ConnectionTensor d}
    {p : Space d} (hp : p ∈ Ω) (hΩ : IsOpen Ω)
    (hK : ContDiffOn ℝ ∞ K Ω) (hsym : ∀ x ∈ Ω, CubicSymmetric (K x))
    (l a b c : Space d) :
    inner ℝ ((fderiv ℝ K p l) a b) c = inner ℝ ((fderiv ℝ K p l) b a) c ∧
    inner ℝ ((fderiv ℝ K p l) a b) c = inner ℝ ((fderiv ℝ K p l) a c) b := by
  have hcdK : ContDiffAt ℝ 1 K p := (hK.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  have hhasK : HasFDerivAt K (fderiv ℝ K p) p := (hcdK.hasStrictFDerivAt (by simp)).hasFDerivAt
  let eval1 : ConnectionTensor d →L[ℝ] ℝ :=
    { toFun := fun T => inner ℝ (T a b) c - inner ℝ (T b a) c
      map_add' := fun T₁ T₂ => by simp [inner_add_left]; ring
      map_smul' := fun r T => by simp [inner_smul_left]; ring }
  let eval2 : ConnectionTensor d →L[ℝ] ℝ :=
    { toFun := fun T => inner ℝ (T a b) c - inner ℝ (T a c) b
      map_add' := fun T₁ T₂ => by simp [inner_add_left]; ring
      map_smul' := fun r T => by simp [inner_smul_left]; ring }
  have hev1 : (eval1 ∘ K) =ᶠ[nhds p] 0 := by
    filter_upwards [hΩ.mem_nhds hp] with y hy
    simp [eval1, (hsym y hy a b c).1]
  have hev2 : (eval2 ∘ K) =ᶠ[nhds p] 0 := by
    filter_upwards [hΩ.mem_nhds hp] with y hy
    simp [eval2, (hsym y hy a b c).2]
  have hf1 : fderiv ℝ (eval1 ∘ K) p = 0 :=
    (hev1.fderiv_eq).trans (by simp)
  have hf2 : fderiv ℝ (eval2 ∘ K) p = 0 :=
    (hev2.fderiv_eq).trans (by simp)
  have hc1 : fderiv ℝ (eval1 ∘ K) p = eval1.comp (fderiv ℝ K p) :=
    clm_comp_fderiv eval1 K p hhasK
  have hc2 : fderiv ℝ (eval2 ∘ K) p = eval2.comp (fderiv ℝ K p) :=
    clm_comp_fderiv eval2 K p hhasK
  have h1 : eval1 (fderiv ℝ K p l) = 0 := by
    have := congrArg (fun f : Space d →L[ℝ] ℝ => f l) (hc1.symm.trans hf1)
    simpa using this
  have h2 : eval2 (fderiv ℝ K p l) = 0 := by
    have := congrArg (fun f : Space d →L[ℝ] ℝ => f l) (hc2.symm.trans hf2)
    simpa using this
  dsimp [eval1, eval2] at h1 h2
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private lemma solution_with_basis {d m : ℕ} (Ω : Set (Space d)) (K : Space d → ConnectionTensor d)
    (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω) (hsym : ∀ x ∈ Ω, CubicSymmetric (K x))
    (hmid : MidpointInvariant Ω K) (p : Space d) (hp : p ∈ Ω)
    (s : ℝ) (hs : 0 < s) (hsball : ball p s ⊆ Ω)
    (D : Submodule ℝ (Space d))
    (hblock : ∀ y ∈ ball p s, ∀ z ∈ D, fderiv ℝ K y z = 0 ∧
      (∀ l v : Space d, (fderiv ℝ K y l) z v = 0) ∧ ∀ v : Space d, K y z v ∈ D)
    (b : OrthonormalBasis (Fin m) ℝ Dᗮ) :
    ∃ L : Space m → ConnectionTensor m,
      ContDiffOn ℝ ∞ L (ball 0 s) ∧ (∀ w ∈ ball 0 s, CubicSymmetric (L w)) ∧
      MidpointInvariant (ball 0 s) L ∧
      ((∀ y ∈ ball 0 s, ∀ z ∈ ball 0 s, L y = L z) → fderiv ℝ K p = 0) := by
  let ι : Space m →ₗᵢ[ℝ] Space d := Dᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let ι_clm : Space m →L[ℝ] Space d := ι.toContinuousLinearMap
  let π : Space d →L[ℝ] Space m :=
    b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp Dᗮ.orthogonalProjectionOnto
  have hι_apply : ∀ w : Space m, ι_clm w = ((b.repr.symm w : Dᗮ) : Space d) := fun _ => rfl
  have hπ_apply : ∀ x : Space d, π x = b.repr (Dᗮ.orthogonalProjectionOnto x) := fun _ => rfl
  have hι_mem : ∀ w : Space m, ι_clm w ∈ Dᗮ := fun w => (b.repr.symm w).2
  have hιπ_eq : ∀ x ∈ Dᗮ, ι_clm (π x) = x := fun x hx => by
    rw [hι_apply, hπ_apply, b.repr.symm_apply_apply]
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)
  have hsub_D : ∀ x : Space d, x - ι_clm (π x) ∈ D := fun x => by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.exists_add_mem_mem_orthogonal (K := D) x
    have hproj_y : Dᗮ.orthogonalProjectionOnto y = 0 :=
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (D.le_orthogonal_orthogonal hy)
    have hproj_z : Dᗮ.orthogonalProjectionOnto z = ⟨z, hz⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hz⟩
    have hproj_x : Dᗮ.orthogonalProjectionOnto x = ⟨z, hz⟩ := by
      rw [hyz, map_add, hproj_y, zero_add, hproj_z]
    have hιπ_z : ι_clm (π x) = z := by
      rw [hι_apply, hπ_apply, hproj_x, b.repr.symm_apply_apply]
    rw [hιπ_z, hyz, add_sub_cancel_right]
    exact hy
  have hι_norm : ∀ w : Space m, ‖ι_clm w‖ = ‖w‖ := fun w => ι.norm_map w
  have hι_inner : ∀ x y : Space m, inner ℝ x y = inner ℝ (ι_clm x) (ι_clm y) :=
    fun x y => (ι.inner_map_map x y).symm
  have hι_inj : Function.Injective ι_clm := ι.injective
  let L : Space m → ConnectionTensor m := fun w => midLM ι_clm π (K (p + ι_clm w))
  -- Key invariance: K y (ι u) (ι v) ∈ Dᗮ for y ∈ ball p s
  have hK_ortho : ∀ y ∈ ball p s, ∀ u v : Space m, K y (ι_clm u) (ι_clm v) ∈ Dᗮ := by
    intro y hy u v z hz
    have hyΩ : y ∈ Ω := hsball hy
    have h1 := (hsym y hyΩ (ι_clm u) (ι_clm v) z).2
    have h2 := (hsym y hyΩ (ι_clm u) z (ι_clm v)).1
    have hD_mem : K y z (ι_clm u) ∈ D := (hblock y hy z hz).2.2 (ι_clm u)
    have hzero : inner ℝ (K y z (ι_clm u)) (ι_clm v) = 0 :=
      (hι_mem v) (K y z (ι_clm u)) hD_mem
    rw [real_inner_comm, h1, h2, hzero]
  have hιL : ∀ w ∈ ball (0 : Space m) s, ∀ u v : Space m,
      ι_clm (L w u v) = K (p + ι_clm w) (ι_clm u) (ι_clm v) := by
    intro w hw u v
    have hw_ball : p + ι_clm w ∈ ball p s := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, hι_norm]
      simpa [mem_ball_zero_iff] using hw
    exact hιπ_eq _ (hK_ortho _ hw_ball u v)
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · -- ContDiffOn ℝ ∞ L (ball 0 s)
    let g : Space m → Space d := fun w => p + ι_clm w
    have hg_diff : ContDiff ℝ ∞ g := contDiff_const.add ι_clm.contDiff
    have hg_maps : Set.MapsTo g (ball 0 s) Ω := fun w hw => by
      apply hsball
      rw [mem_ball_iff_norm]
      change ‖p + ι_clm w - p‖ < s
      rw [add_sub_cancel_left, hι_norm]
      simpa [mem_ball_zero_iff] using hw
    exact midLM_contDiffOn ι_clm π (hK.comp hg_diff.contDiffOn hg_maps)
  · -- CubicSymmetric (L w)
    intro w hw u v z
    have hhw : p + ι_clm w ∈ Ω := hsball (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, hι_norm]
      simpa [mem_ball_zero_iff] using hw)
    have hs1 := (hsym (p + ι_clm w) hhw (ι_clm u) (ι_clm v) (ι_clm z)).1
    have hs2 := (hsym (p + ι_clm w) hhw (ι_clm u) (ι_clm v) (ι_clm z)).2
    constructor
    · rw [hι_inner (L w u v) z, hι_inner (L w v u) z, hιL w hw u v, hιL w hw v u]
      exact hs1
    · rw [hι_inner (L w u v) z, hι_inner (L w u z) v, hιL w hw u v, hιL w hw u z]
      exact hs2
  · -- MidpointInvariant (ball 0 s) L
    intro x hx
    have hx_ball : p + ι_clm x ∈ ball p s := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, hι_norm]
      simpa [mem_ball_zero_iff] using hx
    obtain ⟨δ, r, hδ, hr, hmid_x⟩ := hmid (p + ι_clm x) (hsball hx_ball)
    refine ⟨δ, r, hδ, hr, fun γ η hγ hη hγ0 h0 h1 hnormγ hnormη => ?_⟩
    let γd : ℝ → Space d := fun t => p + ι_clm (γ t)
    let ηd : ℝ → Space d := fun t => p + ι_clm (η t)
    have hlift_cd : ∀ (c : ℝ → Space m) (t : ℝ),
        ContDiffAt ℝ 2 c t → ContDiffAt ℝ 2 (fun τ => p + ι_clm (c τ)) t :=
      clm_const_add_contDiffAt p ι_clm
    have hlift_deriv1 : ∀ (c : ℝ → Space m) (t : ℝ),
        ContDiffAt ℝ 2 c t →
        deriv (fun τ => p + ι_clm (c τ)) t = ι_clm (deriv c t) :=
      clm_const_add_deriv p ι_clm
    have hlift_deriv2 : ∀ (c : ℝ → Space m) (t : ℝ),
        ContDiffAt ℝ 2 c t →
        deriv (deriv (fun τ => p + ι_clm (c τ))) t = ι_clm (deriv (deriv c) t) :=
      clm_deriv_deriv p ι_clm
    have hγd : Geodesic Ω K γd := by
      refine ⟨fun t ht => hsball ?_, fun t ht => hlift_cd γ t (hγ.2.1 t ht), fun t ht => ?_⟩
      · rw [mem_ball_iff_norm]
        change ‖p + ι_clm (γ t) - p‖ < s
        rw [add_sub_cancel_left, hι_norm]
        simpa [mem_ball_zero_iff] using hγ.1 ht
      · have htc : ContDiffAt ℝ 2 γ t := hγ.2.1 t (Ioo_subset_Icc_self ht)
        have htb : γ t ∈ ball (0 : Space m) s := hγ.1 (Ioo_subset_Icc_self ht)
        rw [hlift_deriv2 γ t htc, hlift_deriv1 γ t htc]
        change ι_clm (deriv (deriv γ) t) + K (p + ι_clm (γ t)) (ι_clm (deriv γ t)) (ι_clm (deriv γ t)) = 0
        rw [← hιL (γ t) htb (deriv γ t) (deriv γ t), ← ι_clm.map_add, hγ.2.2 t ht, map_zero]
    have hηd : Geodesic Ω (-K) ηd := by
      refine ⟨fun t ht => hsball ?_, fun t ht => hlift_cd η t (hη.2.1 t ht), fun t ht => ?_⟩
      · rw [mem_ball_iff_norm]
        change ‖p + ι_clm (η t) - p‖ < s
        rw [add_sub_cancel_left, hι_norm]
        simpa [mem_ball_zero_iff] using hη.1 ht
      · have htc : ContDiffAt ℝ 2 η t := hη.2.1 t (Ioo_subset_Icc_self ht)
        have htb : η t ∈ ball (0 : Space m) s := hη.1 (Ioo_subset_Icc_self ht)
        rw [hlift_deriv2 η t htc, hlift_deriv1 η t htc]
        change ι_clm (deriv (deriv η) t) + (-K) (p + ι_clm (η t)) (ι_clm (deriv η t)) (ι_clm (deriv η t)) = 0
        have heq_neg : (-K) (p + ι_clm (η t)) (ι_clm (deriv η t)) (ι_clm (deriv η t)) =
            ι_clm ((-L) (η t) (deriv η t) (deriv η t)) := by
          simp only [Pi.neg_apply, neg_apply, map_neg, hιL (η t) htb]
        rw [heq_neg, ← ι_clm.map_add, hη.2.2 t ht, map_zero]
    have hγd0 : γd 0 ∈ ball (p + ι_clm x) δ := by
      rw [mem_ball_iff_norm]
      change ‖(p + ι_clm (γ 0)) - (p + ι_clm x)‖ < δ
      have hsub_eq : (p + ι_clm (γ 0)) - (p + ι_clm x) = ι_clm (γ 0 - x) := by
        rw [map_sub]; abel
      rw [hsub_eq, hι_norm, ← dist_eq_norm]
      exact hγ0
    have hnormγd : ‖deriv γd 0‖ < r := by
      rw [hlift_deriv1 γ 0 (hγ.2.1 0 (by norm_num)), hι_norm]
      exact hnormγ
    have hnormηd : ‖deriv ηd 0‖ < r := by
      rw [hlift_deriv1 η 0 (hη.2.1 0 (by norm_num)), hι_norm]
      exact hnormη
    have hres := hmid_x γd ηd hγd hηd hγd0 (by simp [γd, ηd, h0]) (by simp [γd, ηd, h1])
      hnormγd hnormηd
    have hres' : ι_clm (γ (1 / 2) + η (1 / 2)) = ι_clm (γ 0 + γ 1) := by
      dsimp only [γd, ηd] at hres
      rw [map_add, map_add]
      exact add_add_add_cancel p _ _ _ _ hres
    exact hι_inj hres'
  · -- Constant L implies fderiv ℝ K p = 0
    intro hconst
    have hL_ev : L =ᶠ[nhds (0 : Space m)] fun _ => L 0 := by
      filter_upwards [ball_mem_nhds (0 : Space m) hs] with w hw
      exact hconst w hw 0 (mem_ball_self hs)
    have hfL0 : fderiv ℝ L 0 = 0 := (hL_ev.fderiv_eq).trans (by simp)
    have hcdKp : ContDiffAt ℝ 1 K p := (hK.contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
    have hhasKp : HasFDerivAt K (fderiv ℝ K p) p := (hcdKp.hasStrictFDerivAt (by simp)).hasFDerivAt
    have hpi_zero : ∀ l' u' v' : Space m,
        π (((fderiv ℝ K p) (ι_clm l')) (ι_clm u') (ι_clm v')) = 0 := by
      intro l' u' v'
      have hfl : fderiv ℝ L 0 l' = midLM ι_clm π ((fderiv ℝ K p) (ι_clm l')) := by
        refine blm_comp_affine_fderiv_apply (midLM ι_clm π) ?_ K Ω hΩ hK p hp ι_clm ?_ l'
        · refine ⟨⟨fun T₁ T₂ => ?_, fun c T => ?_⟩,
            ⟨max (‖π‖ * ‖ι_clm‖ * ‖ι_clm‖) 1, by positivity, fun T =>
              (midLM_opNorm ι_clm π T).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg T))⟩⟩
          · ext u v; simp [midLM]
          · ext u v; simp [midLM]
        · refine ⟨⟨fun u₁ u₂ => ?_, fun c u => ?_⟩,
            ⟨max ‖ι_clm‖ 1, by positivity, fun u =>
              (ι_clm.le_opNorm u).trans
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))⟩⟩
          · ext i; simp
          · ext i; simp
      have h0 : fderiv ℝ L 0 l' u' v' = 0 := by rw [hfL0]; simp
      rw [hfl] at h0
      simpa [midLM] using h0
    have hfK_ortho : ∀ l' u' v' : Space m,
        ((fderiv ℝ K p) (ι_clm l')) (ι_clm u') (ι_clm v') ∈ Dᗮ := by
      intro l' u' v' z hz
      let ev : ConnectionTensor d →L[ℝ] ℝ :=
        { toFun := fun T => inner ℝ (T (ι_clm u') (ι_clm v')) z
          map_add' := fun T₁ T₂ => by simp [inner_add_left]
          map_smul' := fun r T => by simp [inner_smul_left] }
      have hev : (ev ∘ K) =ᶠ[nhds p] 0 := by
        filter_upwards [ball_mem_nhds p hs] with y hy
        have hmem : K y (ι_clm u') (ι_clm v') ∈ Dᗮ := hK_ortho y hy u' v'
        simp [ev, real_inner_comm, hmem z hz]
      have hfd0 : fderiv ℝ (ev ∘ K) p = 0 := (hev.fderiv_eq).trans (by simp)
      have hfd_c : fderiv ℝ (ev ∘ K) p = ev.comp (fderiv ℝ K p) :=
        clm_comp_fderiv ev K p hhasKp
      have hval := congrArg (fun f : Space d →L[ℝ] ℝ => f (ι_clm l')) (hfd_c.symm.trans hfd0)
      simpa [ev, real_inner_comm] using hval
    have hfK_perp_zero : ∀ l' u' v' : Space m,
        ((fderiv ℝ K p) (ι_clm l')) (ι_clm u') (ι_clm v') = 0 := by
      intro l' u' v'
      rw [← hιπ_eq _ (hfK_ortho l' u' v'), hpi_zero l' u' v', map_zero]
    ext l u v
    have hp_ball : p ∈ ball p s := mem_ball_self hs
    have hlD : l - ι_clm (π l) ∈ D := hsub_D l
    have huD : u - ι_clm (π u) ∈ D := hsub_D u
    have hvD : v - ι_clm (π v) ∈ D := hsub_D v
    have h1 : fderiv ℝ K p l u v = fderiv ℝ K p (ι_clm (π l)) u v := by
      calc fderiv ℝ K p l u v
          = fderiv ℝ K p ((l - ι_clm (π l)) + ι_clm (π l)) u v := by rw [sub_add_cancel]
        _ = (fderiv ℝ K p (l - ι_clm (π l)) + fderiv ℝ K p (ι_clm (π l))) u v := by
              rw [map_add]
        _ = fderiv ℝ K p (l - ι_clm (π l)) u v + fderiv ℝ K p (ι_clm (π l)) u v := by
              simp only [add_apply]
        _ = 0 + fderiv ℝ K p (ι_clm (π l)) u v := by
              rw [(hblock p hp_ball _ hlD).1]; simp
        _ = fderiv ℝ K p (ι_clm (π l)) u v := zero_add _
    have h2 : (fderiv ℝ K p (ι_clm (π l))) u v = (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v := by
      calc (fderiv ℝ K p (ι_clm (π l))) u v
          = (fderiv ℝ K p (ι_clm (π l))) ((u - ι_clm (π u)) + ι_clm (π u)) v := by
              rw [sub_add_cancel]
        _ = (fderiv ℝ K p (ι_clm (π l))) (u - ι_clm (π u)) v +
              (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v := by rw [map_add, add_apply]
        _ = 0 + (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v := by
              rw [(hblock p hp_ball _ huD).2.1 (ι_clm (π l)) v]
        _ = (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v := zero_add _
    have h3 : (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (v - ι_clm (π v)) = 0 := by
      apply ext_inner_right ℝ
      intro w
      rw [(fderiv_cubicSymmetric hp hΩ hK hsym
        (ι_clm (π l)) (ι_clm (π u)) (v - ι_clm (π v)) w).1]
      rw [(hblock p hp_ball _ hvD).2.1 (ι_clm (π l)) (ι_clm (π u))]
    have h4 : (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v =
        (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (ι_clm (π v)) := by
      calc (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) v
          = (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) ((v - ι_clm (π v)) + ι_clm (π v)) := by
              rw [sub_add_cancel]
        _ = (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (v - ι_clm (π v)) +
              (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (ι_clm (π v)) := map_add _ _ _
        _ = 0 + (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (ι_clm (π v)) := by rw [h3]
        _ = (fderiv ℝ K p (ι_clm (π l))) (ι_clm (π u)) (ι_clm (π v)) := zero_add _
    rw [h1, h2, h4, hfK_perp_zero (π l) (π u) (π v)]
    simp

lemma solution_aux : OMA.R_arxiv_2609_07551_R1.H3 := by
  intro d Ω K hΩ hK hsym hmid p hp s hs hsball D hD hblock
  let m : ℕ := Module.finrank ℝ Dᗮ
  have hm_lt : m < d := by
    have hsum : Module.finrank ℝ D + Module.finrank ℝ Dᗮ = Module.finrank ℝ (Space d) :=
      D.finrank_add_finrank_orthogonal
    have hfd : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
    have hpos : 0 < Module.finrank ℝ D := by
      by_contra h
      have h0 : Module.finrank ℝ D = 0 := by omega
      exact hD (Submodule.finrank_eq_zero.mp h0)
    dsimp only [m]
    omega
  obtain ⟨L, hL⟩ := solution_with_basis Ω K hΩ hK hsym hmid p hp s hs hsball D hblock
    (stdOrthonormalBasis ℝ Dᗮ)
  exact ⟨m, hm_lt, rfl, L, hL⟩

end OMA.P_arxiv_2609_07551_R1_H3

theorem OMA.solution : OMA.R_arxiv_2609_07551_R1.H3 :=
  OMA.P_arxiv_2609_07551_R1_H3.solution_aux
