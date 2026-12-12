import Mathlib

/-!
# A180638: Phan Thành Nam's upper bound on the number of non-relativistic electrons bound to a nucleus of charge n.

Source: https://oeis.org/A180638
Credit: @chocomoonc

The OEIS entry for A180638 (Phan Thành Nam's upper bound on the number of non-relativistic
electrons bound to a nucleus of charge `n`) states in Charles R Greathouse IV's comment:
  "Asymptotically Seco, Sigal, & Solovej show that the maximum ionization is n + O(n^(5/7))
   and it is conjectured that the maximum ionization is n + O(1)."

This is the ionization conjecture (excess charge problem) for a non-relativistic atom with a
fixed point nucleus of charge `Z : ℕ` (`Z ≥ 1`) and `N` spin-1/2 fermionic electrons in `ℝ³`.
In units where `ℏ² / (2 m_e) = e² = 1` (as in Lieb 1984 and Nam 2012; the maximal bound electron
number `N_c(Z)` is invariant under rescaling the kinetic energy factor), the atomic Hamiltonian is
  `H_{N, Z} = ∑_{i=1}^N (-Δ_{x_i} - Z / ‖x_i‖) + ∑_{1 ≤ i < j ≤ N} 1 / ‖x_i - x_j‖`
acting on antisymmetric `N`-electron spinor wavefunctions `ψ : (Fin N → Fin 2) → (Fin N → ℝ³) → ℂ`.

Reading used here:
- `groundStateEnergy N Z` is the variational infimum of the quadratic form `⟨ψ, H_{N, Z} ψ⟩`
  over unit-`L²` smooth compactly supported antisymmetric wavefunctions `ψ` (which form a form
  core for the Friedrichs extension of `H_{N, Z}` by Kato–Rellich), with `groundStateEnergy 0 Z = 0`.
- By the HVZ theorem, `N ≥ 1` electrons can be bound to a nucleus of charge `Z` iff
  `groundStateEnergy N Z < groundStateEnergy (N - 1) Z`.
- Together with Zhislin's theorem (`N_c(Z) ≥ Z`), the conjecture `N_c(Z) = Z + O(1)` states that
  there exists a universal constant `C : ℕ` such that for every nuclear charge `Z ≥ 1` and every
  `N > Z + C`, `¬ (groundStateEnergy N Z < groundStateEnergy (N - 1) Z)`.
-/

namespace OMA.S_oeis_a180638

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

/-- Spatial configuration of `N` electrons in `ℝ³`. -/
abbrev Config (N : ℕ) := Fin N → EuclideanSpace ℝ (Fin 3)

/-- Spin configuration of `N` spin-1/2 electrons (`Fin 2` indexes spin up / spin down). -/
abbrev SpinConfig (N : ℕ) := Fin N → Fin 2

/-- Wavefunction of `N` spin-1/2 electrons in `(ℝ³)^N`. -/
abbrev Wavefunction (N : ℕ) := SpinConfig N → Config N → ℂ

/-- A wavefunction is smooth and compactly supported in the spatial coordinates for every
spin configuration. -/
def IsSmoothCompact {N : ℕ} (ψ : Wavefunction N) : Prop :=
  ∀ σ : SpinConfig N, ContDiff ℝ ∞ (ψ σ) ∧ HasCompactSupport (ψ σ)

/-- Pauli exclusion principle: antisymmetry under simultaneous permutation of positions and spins. -/
def IsAntisymmetric {N : ℕ} (ψ : Wavefunction N) : Prop :=
  ∀ (τ : Equiv.Perm (Fin N)) (σ : SpinConfig N) (x : Config N),
    ψ (σ ∘ τ) (x ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * ψ σ x

/-- Squared `L²`-norm `∑_σ ∫ |ψ(σ, x)|² dx`. -/
def l2NormSq {N : ℕ} (ψ : Wavefunction N) : ℝ :=
  ∑ σ : SpinConfig N, ∫ x : Config N, ‖ψ σ x‖ ^ 2

/-- Unit vector along coordinate `α ∈ Fin 3` of electron `i ∈ Fin N` in `(ℝ³)^N`. -/
def coordBasis {N : ℕ} (i : Fin N) (α : Fin 3) : Config N :=
  Function.update 0 i (EuclideanSpace.single α (1 : ℝ))

/-- Kinetic energy quadratic form `∑_σ ∫ ∑_{i, α} |∂_{x_{i,α}} ψ(σ, x)|² dx`. -/
def kineticEnergy {N : ℕ} (ψ : Wavefunction N) : ℝ :=
  ∑ σ : SpinConfig N,
    ∫ x : Config N,
      ∑ i : Fin N, ∑ α : Fin 3,
        ‖fderiv ℝ (ψ σ) x (coordBasis i α)‖ ^ 2

/-- Coulomb potential `V_{N, Z}(x) = -∑_i Z / ‖x_i‖ + ∑_{i < j} 1 / ‖x_i - x_j‖`. -/
def coulombPotential (N Z : ℕ) (x : Config N) : ℝ :=
  -(∑ i : Fin N, (Z : ℝ) / ‖x i‖) +
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      1 / ‖x i - x j‖

/-- Potential energy expectation `∑_σ ∫ V_{N, Z}(x) |ψ(σ, x)|² dx`. -/
def potentialEnergy {N : ℕ} (Z : ℕ) (ψ : Wavefunction N) : ℝ :=
  ∑ σ : SpinConfig N, ∫ x : Config N, coulombPotential N Z x * ‖ψ σ x‖ ^ 2

/-- Total energy expectation `⟨ψ, H_{N, Z} ψ⟩`. -/
def totalEnergy {N : ℕ} (Z : ℕ) (ψ : Wavefunction N) : ℝ :=
  kineticEnergy ψ + potentialEnergy Z ψ

/-- Ground state energy `E(N, Z)` of `N` non-relativistic spin-1/2 electrons in the Coulomb field
of a fixed nucleus of charge `Z`, defined as `0` for `N = 0` and as the variational infimum over
normalized smooth compactly supported antisymmetric wavefunctions for `N ≥ 1`. -/
def groundStateEnergy (N Z : ℕ) : ℝ :=
  if N = 0 then 0
  else sInf { E : ℝ | ∃ ψ : Wavefunction N,
    IsSmoothCompact ψ ∧ IsAntisymmetric ψ ∧ l2NormSq ψ = 1 ∧ E = totalEnergy Z ψ }

/-- Ionization conjecture (`N_c(Z) = Z + O(1)`): there exists a universal constant `C : ℕ` such
that no nucleus of positive integer charge `Z` can bind more than `Z + C` non-relativistic
electrons, i.e., `¬ (E(N, Z) < E(N - 1, Z))` whenever `N > Z + C`. -/
theorem main :
    ∃ C : ℕ, ∀ Z : ℕ, 1 ≤ Z → ∀ N : ℕ, Z + C < N →
      ¬ (groundStateEnergy N Z < groundStateEnergy (N - 1) Z) := by
  sorry

end

end OMA.S_oeis_a180638

