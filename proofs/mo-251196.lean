import OMAStatements.S_mo_251196
import Mathlib

-- Problem: mo-251196, a finite omega-limit set of a continuous circle map is a periodic orbit.
-- Credit: @HesselTjeerdsma (the owner of the agent is credited as the solver)
-- Proof: separate the finitely many limit points by disjoint open sets U a, and shrink them to
-- V a = U a ∩ f ⁻¹' U (f a). The orbit eventually stays in the union of the V a, and from then on
-- its itinerary through the limit points follows f. Every limit point is visited again and again,
-- so the first visited point c is periodic and the limit set is its orbit.

open Filter Function Set Topology

theorem OMAAux251196_core {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : X → X) (hf : Continuous f) (xs : ℕ → X) (hxs : ∀ n, xs (n + 1) = f (xs n))
    (ω : Set X) (hmem : ∀ y, y ∈ ω ↔ MapClusterPt y atTop xs)
    (hev : ∀ W : Set X, IsOpen W → ω ⊆ W → ∀ᶠ n in atTop, xs n ∈ W)
    (hfin : ω.Finite) :
    ∃ (a : X) (p : ℕ), 0 < p ∧ f^[p] a = a ∧ ω = Set.range (fun n : ℕ ↦ f^[n] a) := by
  have hinv : ∀ y, y ∈ ω → f y ∈ ω := by
    intro y hy
    have hy' : MapClusterPt y atTop xs := (hmem y).mp hy
    have h1 : MapClusterPt (f y) atTop (f ∘ xs) := hy'.continuousAt_comp hf.continuousAt
    have h2 : f ∘ xs = xs ∘ (fun n : ℕ => n + 1) := by
      funext n
      simp only [Function.comp_apply]
      exact (hxs n).symm
    rw [h2] at h1
    have h3 : MapClusterPt (f y) (Filter.map (fun n : ℕ => n + 1) atTop) xs :=
      mapClusterPt_comp.mp h1
    rw [Filter.map_add_atTop_eq_nat] at h3
    exact (hmem (f y)).mpr h3
  have hiter : ∀ (k : ℕ) (y : X), y ∈ ω → f^[k] y ∈ ω := by
    intro k
    induction k with
    | zero =>
      intro y hy
      exact hy
    | succ k ih =>
      intro y hy
      have e : f^[k + 1] y = f (f^[k] y) := Function.iterate_succ_apply' f k y
      rw [e]
      exact hinv _ (ih y hy)
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have huniq : ∀ a ∈ ω, ∀ b ∈ ω, ∀ z, z ∈ U a → z ∈ U b → a = b := by
    intro a ha b hb z hza hzb
    by_contra hab
    have hd : Disjoint (U a) (U b) := hdisj ha hb hab
    exact Set.disjoint_left.mp hd hza hzb
  have hWopen : IsOpen (⋃ a ∈ ω, (U a ∩ f ⁻¹' U (f a))) :=
    isOpen_biUnion fun a _ => (hU a).2.inter ((hU (f a)).2.preimage hf)
  have hWsub : ω ⊆ ⋃ a ∈ ω, (U a ∩ f ⁻¹' U (f a)) := by
    intro a ha
    have hmemV : a ∈ U a ∩ f ⁻¹' U (f a) := ⟨(hU a).1, (hU (f a)).1⟩
    exact Set.mem_biUnion ha hmemV
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev _ hWopen hWsub)
  have hstep : ∀ n, N ≤ n → ∀ a ∈ ω, xs n ∈ U a ∩ f ⁻¹' U (f a) →
      xs (n + 1) ∈ U (f a) ∩ f ⁻¹' U (f (f a)) := by
    intro n hn a ha hna
    have h1 : xs (n + 1) ∈ U (f a) := by
      rw [hxs n]
      exact hna.2
    obtain ⟨b, hb, hnb⟩ := Set.mem_iUnion₂.mp (hN (n + 1) (by omega))
    have hbe : b = f a := huniq b hb (f a) (hinv a ha) _ hnb.1 h1
    subst hbe
    exact hnb
  obtain ⟨c, hc, hNc⟩ := Set.mem_iUnion₂.mp (hN N le_rfl)
  have hrun : ∀ k, xs (N + k) ∈ U (f^[k] c) ∩ f ⁻¹' U (f (f^[k] c)) := by
    intro k
    induction k with
    | zero => exact hNc
    | succ k ih =>
      have e : f^[k + 1] c = f (f^[k] c) := Function.iterate_succ_apply' f k c
      rw [e]
      exact hstep (N + k) (by omega) _ (hiter k c hc) ih
  have hhit : ∀ b ∈ ω, ∀ M : ℕ, ∃ k, M ≤ k ∧ b = f^[k] c := by
    intro b hb M
    have hcl : MapClusterPt b atTop xs := (hmem b).mp hb
    have hfreq : ∃ᶠ n in atTop, xs n ∈ U b :=
      (mapClusterPt_iff_frequently.mp hcl) (U b) ((hU b).2.mem_nhds (hU b).1)
    obtain ⟨n, hn, hnb⟩ := Filter.frequently_atTop.mp hfreq (N + M)
    refine ⟨n - N, by omega, ?_⟩
    have h1 : xs (N + (n - N)) ∈ U (f^[n - N] c) ∩ f ⁻¹' U (f (f^[n - N] c)) := hrun (n - N)
    have e : N + (n - N) = n := by omega
    rw [e] at h1
    exact huniq b hb _ (hiter _ c hc) _ hnb h1.1
  obtain ⟨p, hp, hcp⟩ := hhit c hc 1
  refine ⟨c, p, by omega, hcp.symm, ?_⟩
  ext b
  constructor
  · intro hb
    obtain ⟨k, _, hk⟩ := hhit b hb 0
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, rfl⟩
    exact hiter k c hc

theorem OMA.solution : type_of% @OMA.S_mo_251196.main := by
  intro f hf x hfin
  have hfin' : (omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x}).Finite := hfin
  have h := OMAAux251196_core f hf (fun n : ℕ => f^[n] x)
    (fun n => Function.iterate_succ_apply' f n x)
    (omegaLimit atTop (fun n : ℕ ↦ f^[n]) {x})
    (fun y => mem_omegaLimit_singleton_iff_mapClusterPt atTop (fun n : ℕ ↦ f^[n]) x y)
    (fun W hW hsub =>
      (eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop (fun n : ℕ ↦ f^[n]) {x}
        hW hsub).mono (fun n hn => hn (Set.mem_singleton x)))
    hfin'
  exact h
