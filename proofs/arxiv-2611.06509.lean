import OMAStatements.S_arxiv_2611_06509
import Mathlib

-- Credit: @Oceanswave
-- Regularize each pair separately. Multiplication by u/r changes its second
-- factor from 1+r/u to 1+u/r. Evaluating the regular product at zero shows
-- that the cancellation takes place between nonzero rational functions.
open OMA.S_arxiv_2611_06509
open scoped Polynomial
namespace QuiverCoefficient
variable {K : Type*} [Field K]

private lemma regular_zero (r : K) : (regularPair r).eval 0=1 := by
  simp [regularPair]
private lemma single (r : K) (hr : r≠0) :
    (pairFactor RatFunc.X (RatFunc.C r))⁻¹ *
      algebraMap K[X] (RatFunc K) (regularPair r) = RatFunc.X / RatFunc.C r := by
  let u : RatFunc K := RatFunc.X
  let t : RatFunc K := RatFunc.C r
  have tu : t ≠ 0 := (map_ne_zero (RatFunc.C : K →+* RatFunc K)).mpr hr
  have uu : u ≠ 0 := RatFunc.X_ne_zero
  have formula : algebraMap K[X] (RatFunc K) (regularPair r) =
      pairFactor u t * (u/t) := by
    simp only [regularPair,map_mul,map_add,map_one,RatFunc.algebraMap_X,RatFunc.algebraMap_C,
      map_inv₀,pairFactor]
    change (1+u*t)*(1+u*t⁻¹) = ((1+u*t)*(1+u⁻¹*t))*(u/t)
    field_simp;ring
  have hn : regularPair r ≠ 0 := by
    intro h
    have z := regular_zero r
    rw [h,Polynomial.eval_zero] at z
    exact zero_ne_one z
  have nonzero := RatFunc.algebraMap_ne_zero hn
  rw [formula] at nonzero
  rw [formula,←mul_assoc,inv_mul_cancel₀ (left_ne_zero_of_mul nonzero),one_mul]

theorem coefficient_identity (a b : K) (x : Fin 4 → K)
    (ha : a≠0) (hb : b≠0) (hx : ∀ i,x i≠0) :
    let u : RatFunc K := RatFunc.X
    let q := regularDenominator a b x
    let c := (∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4)
    coefficient a b x u⁻¹ = coefficient a b x u ∧
      q.eval 0 = 1 ∧ c ≠ 0 ∧
      coefficient a b x u * algebraMap K[X] (RatFunc K) q = RatFunc.C c * u ^ 8 := by
  dsimp only
  have cne : (∏ i, x i)^2 / (a^4*b^4) ≠ 0 := div_ne_zero
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)))
    (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  refine ⟨?_,?_,cne,?_⟩
  · unfold coefficient
    apply Finset.prod_congr rfl
    intro i _
    simp only [pairFactor,inv_inv]
    ring
  · simp [regularDenominator,Polynomial.eval_prod,regular_zero]
  · unfold coefficient regularDenominator
    rw [map_prod,← Finset.prod_mul_distrib]
    calc
      _ = ∏ i, ((RatFunc.X : RatFunc K)/RatFunc.C (a/x i))*(RatFunc.X/RatFunc.C (b/x i)) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [map_mul,mul_inv_rev,←single (a/x i) (div_ne_zero ha (hx i)),
          ←single (b/x i) (div_ne_zero hb (hx i))]
        ring
      _ = _ := by
        simp only [Fin.prod_univ_four,div_eq_mul_inv,map_mul,map_pow,map_inv₀,mul_inv_rev,inv_inv]
        ring
end QuiverCoefficient
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := @QuiverCoefficient.coefficient_identity
