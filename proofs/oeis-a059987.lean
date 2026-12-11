import OMAStatements.S_oeis_a059987
import Mathlib

/- Positional deletion follows M. F. Hasler (A059987) and Nova Spivack (A394450).
   M. C. Wunderlich, A general class of sieve generated sequences, §§1–2, develops
   the corresponding finite-stage count and product for an initial list of integers. -/
namespace OMA.S_oeis_a059987

noncomputable def pivotRank (first t : ℕ) := stream first t (t+first)
noncomputable def stepSize (first t : ℕ) := Nat.nth Nat.Prime (pivotRank first t)

theorem step_ge_two (f t : ℕ) : 2 ≤ stepSize f t :=
  (Nat.prime_nth_prime _).two_le

theorem stream_succ (f t j : ℕ) :
    stream f (t+1) j = stream f t (retainedIndex (stepSize f t) j) := rfl

theorem index_le_stream (f t j : ℕ) : j ≤ stream f t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [stream_succ]
    exact (Nat.le_add_right j _).trans (ih _)

theorem step_large (f t : ℕ) : t+f+2 ≤ stepSize f t :=
  (Nat.add_le_add_right (index_le_stream f t (t+f)) 2).trans
    (Nat.add_two_le_nth_prime _)

theorem stable {t j : ℕ} (f : ℕ) (hj : j ≤ t) :
    stream f t j = stream f j j := by
  induction t, hj using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [stream_succ,retainedIndex,Nat.div_eq_of_lt (by have := step_large f t; omega),Nat.add_zero,ih]

theorem stream_increasing (f t : ℕ) : StrictMono (stream f t) := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih =>
    intro i j hij
    exact ih (Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le))

theorem term_increasing (f : ℕ) : StrictMono (term f) := by
  intro i j hij
  change Nat.nth Nat.Prime (stream f i i) < Nat.nth Nat.Prime (stream f j j)
  rw [←stable f hij.le]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (stream_increasing f j hij)

theorem all_stages (f k : ℕ) : kept f k ↔ ∃ j, stream f j j = k := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := h k
    have hj := index_le_stream f k j
    exact ⟨j,(stable f (by omega : j ≤ k)).symm.trans e⟩
  · rintro ⟨j,rfl⟩ t
    by_cases hj : j ≤ t
    · exact ⟨j,stable f hj⟩
    · have descent (a b h : ℕ) (le : a ≤ b) :
          ∃ u, stream f a u = stream f b h := by
        induction b, le using Nat.le_induction generalizing h with
        | base => exact ⟨h,rfl⟩
        | succ b _ ih => exact ih _
      exact descent t j j (by omega)

private theorem retained_lt (s j c : ℕ) (hs : 2 ≤ s) :
    retainedIndex s j < c ↔ j < c - c/s := by
  obtain ⟨d,rfl⟩ : ∃ d, s=d+1 := ⟨s-1,by omega⟩
  have hd : 0 < d := by omega
  rw [retainedIndex,Nat.add_sub_cancel]
  let a := j/d
  let b := c/(d+1)
  let u := j%d
  let v := c%(d+1)
  have hu : u < d := Nat.mod_lt _ hd
  have hv : v < d+1 := Nat.mod_lt _ (by omega)
  have ej : u+d*a=j := Nat.mod_add_div j d
  have ec : v+(d+1)*b=c := Nat.mod_add_div c (d+1)
  change j+a < c ↔ j < c-b
  have ce : c-b=v+d*b := by nlinarith [Nat.sub_add_cancel (show b ≤ c from Nat.div_le_self ..)]
  rw [ce]
  rcases lt_trichotomy a b with hl|he|hg
  · have h₁ := Nat.mul_le_mul_left d (show a+1 ≤ b by omega)
    have h₂ := Nat.mul_le_mul_left (d+1) (show a+1 ≤ b by omega)
    constructor <;> intro <;> nlinarith
  · subst b; constructor <;> intro <;> nlinarith
  · have h₁ := Nat.mul_le_mul_left d (show b+1 ≤ a by omega)
    have h₂ := Nat.mul_le_mul_left (d+1) (show b+1 ≤ a by omega)
    constructor <;> intro <;> nlinarith

noncomputable def stageCount (f : ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | t+1 => fun x => let c := stageCount f t x; c-c/(stepSize f t)

theorem index_lt_count (f t j x : ℕ) :
    stream f t j < x ↔ j < stageCount f t x := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [stream_succ,ih]
    exact retained_lt _ _ _ (step_ge_two f t)

theorem count_rank (f t : ℕ) : stageCount f t (pivotRank f t) ≤ t+f := by
  by_contra! h
  exact (Nat.lt_irrefl _) ((index_lt_count f t _ _).2 h)

theorem survivors_le_stage (f t x : ℕ) : survivors f x ≤ stageCount f t x := by
  classical
  let s := (Finset.range x).filter (kept f)
  have exists_pre (k : s) : ∃ j : Fin (stageCount f t x), stream f t j = k := by
    obtain ⟨lt,all⟩ := Finset.mem_filter.mp k.2
    obtain ⟨j,e⟩ := all t
    exact ⟨⟨j,(index_lt_count f t j x).1 (e ▸ Finset.mem_range.mp lt)⟩,e⟩
  choose pre spec using exists_pre
  have inj : Function.Injective pre := by
    intro k l e
    apply Subtype.ext
    rw [←spec k,←spec l,e]
  have := Fintype.card_le_of_injective pre inj
  change s.card ≤ stageCount f t x
  simpa only [Fintype.card_coe,Fintype.card_fin] using this

theorem initial_hasler : [term 0 0,term 0 1,term 0 2]=[2,5,11] := by
  simp [term,stream,retainedIndex,Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_two_eq_five,Nat.nth_prime_four_eq_eleven]

theorem initial_spivack : [term 1 0,term 1 1,term 1 2]=[2,3,7] := by
  simp [term,stream,retainedIndex,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,
    Nat.nth_prime_three_eq_seven]

end OMA.S_oeis_a059987



namespace OMA.S_oeis_a059987
open Filter Finset
open scoped Topology

private theorem reciprocals_nth_prime :
    ¬Summable (fun n : ℕ => 1/(Nat.nth Nat.Prime n : ℝ)) := by
  intro h
  apply Nat.Primes.not_summable_one_div
  let e := @Nat.Subtype.orderIsoOfNat (Set.ofPred Nat.Prime) Nat.infinite_setOfPred_prime.to_subtype
  change Summable (fun p : Set.ofPred Nat.Prime => (1 : ℝ) / (p.val : ℝ))
  apply e.toEquiv.summable_iff.mp
  change Summable (fun n : ℕ => (1 : ℝ) / ((e n).val : ℝ))
  simpa only [Nat.nth_apply_eq_orderIsoOfNat Nat.infinite_setOfPred_prime] using h

private theorem grouped_summable {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ n, 0 ≤ f n)
    (k : ℕ) (hk : 0 < k) : Summable (fun n => f (n/k)) := by
  let : NeZero k := ⟨hk.ne'⟩
  have hp : Summable (fun x : ℕ × Fin k => f x.1) :=
    (summable_prod_of_nonneg (fun x => hn x.1)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, by simpa using hf.mul_left (k:ℝ)⟩
  exact (Nat.divModEquiv k).summable_iff.mpr hp

private theorem pivot_diverges (rank : ℕ → ℕ) (k : ℕ) (hk : 0 < k)
    (hr : ∀ n, rank n ≤ k*(n+1)) :
    ¬Summable (fun n => 1/(Nat.nth Nat.Prime (rank n) : ℝ)) := by
  intro h
  apply reciprocals_nth_prime
  apply (summable_nat_add_iff k).mp
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (grouped_summable h (fun _ => by positivity) k hk)
  intro n
  have hindex : rank (n/k) ≤ n+k := (hr _).trans (by
    rw [Nat.mul_succ,Nat.mul_comm k]; exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _)
  exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos)
    (by exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime hindex)

theorem density_product_zero (rank : ℕ → ℕ) (D : ℕ → ℝ) (h0 : D 0=1)
    (hs : ∀ n, D (n+1)=D n*(1-1/(Nat.nth Nat.Prime (rank n):ℝ)))
    (C : ℕ) (hb : ∀ n, D n*(rank n:ℝ) ≤ (n:ℝ)+C) :
    Tendsto D atTop (𝓝 0) := by
  let f := fun n => 1/(Nat.nth Nat.Prime (rank n):ℝ)
  have bounds (n : ℕ) : 0 ≤ f n ∧ f n ≤ 1 := by
    have h := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (rank n)).two_le
    have h' : 2 ≤ (Nat.nth Nat.Prime (rank n):ℝ) := by exact_mod_cast h
    exact ⟨by dsimp [f]; positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have nonneg (n : ℕ) : 0 ≤ D n := by
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih => rw [hs]; exact mul_nonneg ih (sub_nonneg.mpr (bounds n).2)
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by
    rw [hs]; change D n*(1-f n) ≤ D n; nlinarith [mul_nonneg (nonneg n) (bounds n).1]
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  suffices he : ∃ n, D n < ε by
    obtain ⟨n,hn⟩ := he
    exact ⟨n, fun m hm => by simpa [Real.dist_eq,abs_of_nonneg (nonneg m)] using (anti hm).trans_lt hn⟩
  by_contra! hd
  obtain ⟨K,hK⟩ := exists_nat_ge (((C:ℝ)+1)/ε)
  have hK' : (C:ℝ)+1 ≤ ε*(K+1:ℕ) := by
    have hh := (div_le_iff₀ hε).mp hK
    push_cast; nlinarith
  have hr (n : ℕ) : rank n ≤ (K+1)*(n+1) := by
    have t : ε*(rank n:ℝ) ≤ (n:ℝ)+C := (mul_le_mul_of_nonneg_right (hd n) (by positivity)).trans (hb n)
    have hh := mul_le_mul_of_nonneg_right hK' (show 0 ≤ (n:ℝ)+1 by positivity)
    have r : (rank n:ℝ) ≤ ((K+1)*(n+1):ℕ) := by
      push_cast at hh ⊢
      apply (le_of_mul_le_mul_left ?_ hε)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) C)]
    exact_mod_cast r
  apply pivot_diverges rank (K+1) (by omega) hr
  apply summable_of_sum_range_le (fun n => (bounds n).1) (c:=1/ε)
  intro n
  have telescope : ε * (∑ j ∈ range n, f j) ≤ 1-D n := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [sum_range_succ,hs]
      change ε * (_ + f n) ≤ 1 - D n * (1 - f n)
      nlinarith [mul_le_mul_of_nonneg_right (hd n) (bounds n).1]
  exact (le_div_iff₀ hε).mpr (by linarith [nonneg n, mul_comm ε (∑ j ∈ range n, f j)])
end OMA.S_oeis_a059987

namespace OMA.S_oeis_a059987

noncomputable def densityProduct (f : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => densityProduct f t * (1 - 1/(stepSize f t : ℝ))

private theorem round_bound (c s : ℕ) (hs : 2 ≤ s) :
    (c:ℝ)*(1-1/(s:ℝ)) ≤ (c-c/s:ℕ) ∧
      ((c-c/s:ℕ):ℝ) ≤ (c:ℝ)*(1-1/(s:ℝ))+1 := by
  have spos : (0:ℝ)<s := by exact_mod_cast (by omega : 0<s)
  have le : c/s ≤ c := Nat.div_le_self .. 
  rw [Nat.cast_sub le]
  have lo : ((c/s:ℕ):ℝ)*s ≤ c := by exact_mod_cast Nat.div_mul_le_self c s
  have hi : (c:ℝ) < ((c/s:ℕ)+1:ℝ)*s := by
    exact_mod_cast (by simpa only [Nat.mul_comm s _] using Nat.lt_mul_div_succ c (by omega : 0 < s) : c < (c/s+1)*s)
  constructor <;> field_simp <;> nlinarith

theorem stage_estimates (f t x : ℕ) :
    densityProduct f t * x ≤ (stageCount f t x : ℝ) ∧
     (stageCount f t x : ℝ) ≤ densityProduct f t * x + t := by
  induction t with
  | zero => simp [densityProduct,stageCount]
  | succ t ih =>
    let s := stepSize f t
    let w : ℝ := 1-1/(s:ℝ)
    have hs : 2 ≤ s := step_ge_two f t
    have spos : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    have sl : (1:ℝ) ≤ s := by linarith [show (2:ℝ) ≤ s by exact_mod_cast hs]
    have wn : 0 ≤ w := by dsimp [w]; have := (div_le_one spos).2 sl; linarith
    have wu : w ≤ 1 := sub_le_self _ (by positivity)
    have round := round_bound (stageCount f t x) s hs
    change (densityProduct f t * w) * x ≤ ((stageCount f t x - stageCount f t x/s : ℕ):ℝ) ∧
      ((stageCount f t x - stageCount f t x/s : ℕ):ℝ) ≤ (densityProduct f t*w)*x + (t+1:ℕ)
    change (stageCount f t x:ℝ)*w ≤ _ ∧ _ ≤ (stageCount f t x:ℝ)*w+1 at round
    have hlo := mul_le_mul_of_nonneg_right ih.1 wn
    have hhi := mul_le_mul_of_nonneg_right ih.2 wn
    have ht := mul_le_mul_of_nonneg_left wu (show (0:ℝ) ≤ t by positivity)
    push_cast; constructor <;> nlinarith [round.1, round.2]

open Filter Topology

theorem from_product (f : ℕ) (h : Tendsto (densityProduct f) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ => (survivors f x : ℝ)/x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t,ht⟩ := (Filter.eventually_atTop.mp (h.eventually_lt_const (by linarith : (0:ℝ) < ε/2)))
  have ht' := ht t le_rfl
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(t:ℝ)/ε)
  refine ⟨N+1,?_⟩
  intro x hx
  have px : (0:ℝ)<x := by exact_mod_cast (by omega : 0 < x)
  have Nx : (N:ℝ) ≤ x := by exact_mod_cast (by omega : N ≤ x)
  have tx : 2*(t:ℝ)<(x:ℝ)*ε := (div_lt_iff₀ hε).1 (hN.trans_le Nx)
  have s := (stage_estimates f t x).2
  have l : (survivors f x : ℝ) ≤ stageCount f t x := by exact_mod_cast survivors_le_stage f t x
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ px]
  have hmul := mul_lt_mul_of_pos_right ht' px
  nlinarith
end OMA.S_oeis_a059987



namespace OMA.S_oeis_a059987
open Filter Topology

theorem proved : type_of% @main := by
  refine ⟨?_,term_increasing,all_stages,initial_hasler,initial_spivack⟩
  intro f
  have hp := density_product_zero (pivotRank f) (densityProduct f) rfl (fun _ => rfl) f
    (fun t => ((stage_estimates f t (pivotRank f t)).1).trans
      (by exact_mod_cast count_rank f t))
  exact (from_product f hp).comp Nat.tendsto_primeCounting

end OMA.S_oeis_a059987

theorem OMA.solution : type_of% @OMA.S_oeis_a059987.main := OMA.S_oeis_a059987.proved

