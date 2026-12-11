import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Unitary perfect numbers: the sum `U n` of all unitary divisors is multiplicative on coprime
arguments, equals `2 n` for a unitary perfect `n`, and for distinct primes `p` exactly dividing `n`
the product of the `p + 1` divides `U n`.  Along an ascending chain `p (i+1) + 1 = 2^(h i) p i`
this bounds the total 2-adic exponent by `v₂(2 n)`. -/

namespace UPChain

/-- Sum of unitary divisors. -/
def U (n : ℕ) : ℕ := ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d

lemma U_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : U n = 2 * n := by
  obtain ⟨h1, hn⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert, Erdos1052.properUnitaryDivisors,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      by_cases hdn : d = n
      · exact Or.inl hdn
      · right
        have := Nat.le_of_dvd hn hd
        have hpos := Nat.pos_of_dvd_of_pos hd hn
        exact ⟨⟨hpos, by omega⟩, hd, hc⟩
    · rintro (rfl | ⟨⟨hpos, hlt⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  unfold U
  rw [hset, Finset.sum_insert hnot, h1]; ring

lemma U_prime {p : ℕ} (hp : p.Prime) : U p = p + 1 := by
  unfold U
  rw [Nat.Prime.divisors hp]
  have h1 : (1 : ℕ).Coprime (p / 1) := Nat.coprime_one_left _
  have h2 : p.Coprime (p / p) := by simp [Nat.div_self hp.pos]
  have hne : (1 : ℕ) ≠ p := hp.one_lt.ne
  rw [Finset.filter_insert, Finset.filter_singleton, if_pos h1, if_pos h2,
    Finset.sum_insert (by simpa using hne)]
  simp; ring

lemma U_mul {a b : ℕ} (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    U (a * b) = U a * U b := by
  unfold U
  set A := a.divisors.filter (fun d => d.Coprime (a / d))
  set B := b.divisors.filter (fun d => d.Coprime (b / d))
  have hset : (a * b).divisors.filter (fun d => d.Coprime (a * b / d)) =
      (A ×ˢ B).image (fun x => x.1 * x.2) := by
    ext d
    simp only [A, B, Finset.mem_filter, Nat.mem_divisors, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      have hdd : d = Nat.gcd d a * Nat.gcd d b := by
        rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left hd]
      have hq : a * b / d = (a / Nat.gcd d a) * (b / Nat.gcd d b) :=by
        conv_lhs => rw [hdd]
        exact (Nat.div_mul_div_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).symm
      rw [hq] at hc
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ⟨⟨⟨Nat.gcd_dvd_right _ _, ha.ne'⟩, ?_⟩,
        ⟨⟨Nat.gcd_dvd_right _ _, hb.ne'⟩, ?_⟩⟩, hdd.symm⟩
      · have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left _ _
        exact (hc.coprime_dvd_left h1).coprime_dvd_right (Dvd.intro _ rfl) 
      · have h1 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left _ _
        exact (hc.coprime_dvd_left h1).coprime_dvd_right (Dvd.intro_left _ rfl)
    · rintro ⟨⟨d1, d2⟩, ⟨⟨⟨hd1, -⟩, hc1⟩, ⟨⟨hd2, -⟩, hc2⟩⟩, rfl⟩
      simp only at hd1 hd2 hc1 hc2 ⊢
      refine ⟨⟨Nat.mul_dvd_mul hd1 hd2, (Nat.mul_pos ha hb).ne'⟩, ?_⟩
      rw [← Nat.div_mul_div_comm hd1 hd2]
      have x1 : d1.Coprime (b / d2) :=
        (hab.coprime_dvd_left hd1).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
      have x2 : d2.Coprime (a / d1) :=
        (hab.symm.coprime_dvd_left hd2).coprime_dvd_right (Nat.div_dvd_of_dvd hd1)
      exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc1 x1) (Nat.Coprime.mul_right x2 hc2)
  rw [hset, Finset.sum_image, Finset.sum_mul_sum, Finset.sum_product]
  rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy hxy
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, A, B, Finset.mem_filter,
    Nat.mem_divisors] at hx hy
  exact Prod.ext_iff.mpr (by
    have := hab.mul_injOn_divisors (x₁ := (x1, x2)) (x₂ := (y1, y2))
      (by simp [Nat.mem_divisors, hx.1.1.1, hx.2.1.1, ha.ne', hb.ne'])
      (by simp [Nat.mem_divisors, hy.1.1.1, hy.2.1.1, ha.ne', hb.ne']) hxy
    exact Prod.ext_iff.mp this)

lemma prod_dvd_U : ∀ (S : Finset ℕ) (n : ℕ), 0 < n →
    (∀ p ∈ S, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) → ∏ p ∈ S, (p + 1) ∣ U n := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro n hn _
    simp only [Finset.prod_empty]; exact one_dvd _
  | insert p S hpS ih =>
    intro n hn hS
    obtain ⟨hp, hpn, hp2⟩ := hS p (Finset.mem_insert_self _ _)
    obtain ⟨k, rfl⟩ := hpn
    have hk : 0 < k := Nat.pos_of_mul_pos_left hn
    have hpk : p.Coprime k := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      apply hp2
      obtain ⟨c, rfl⟩ := h
      exact ⟨c, by ring⟩
    rw [U_mul hpk hp.pos hk, U_prime hp, Finset.prod_insert hpS]
    refine Nat.mul_dvd_mul_left _ (ih k hk ?_)
    intro r hr
    obtain ⟨hrp, hrn, hr2⟩ := hS r (Finset.mem_insert_of_mem hr)
    have hrne : r ≠ p := fun h => hpS (h ▸ hr)
    have hrk : r ∣ k := by
      have hc : r.Coprime p := (Nat.coprime_primes hrp hp).2 hrne
      exact hc.dvd_of_dvd_mul_left hrn
    exact ⟨hrp, hrk, fun h => hr2 (h.trans (Dvd.intro_left _ rfl))⟩

end UPChain

open UPChain in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n a q H ha hgood hker hq hqn hqm m p h hdown hvalid
  have hn : 0 < n := hgood.2
  have hU := U_eq hgood
  -- single prime facts
  have hsingle : ∀ r : ℕ, r.Prime → r ∣ n → r % 3 = 1 → r + 1 ∣ 2 * n := by
    intro r hr hrn hr3
    have hr2 : ¬ r ^ 2 ∣ n := by
      intro h2
      have := (hker r).1 ⟨hr, by rintro rfl; omega, h2⟩
      omega
    have := prod_dvd_U {r} n hn (by simpa using ⟨hr, hrn, hr2⟩)
    simpa [hU] using this
  have hdesc : ∀ v, Relation.ReflTransGen
      (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q v →
      v.Prime ∧ v ∣ n ∧ v + 1 ∣ 2 * n := by
    intro v hv
    induction hv with
    | refl =>
      exact ⟨hq, hqn, hsingle q hq hqn hqm⟩
    | @tail u v' _ hedge ih =>
      obtain ⟨hu, hun, hu1⟩ := ih
      simp only [Finset.mem_filter, Nat.mem_primeFactors] at hedge
      obtain ⟨⟨hvp, hvd, -⟩, hv3⟩ := hedge
      have hv2 : v' ∣ 2 * n := hvd.trans hu1
      have hvn : v' ∣ n := by
        have : v'.Coprime 2 := (Nat.coprime_primes hvp Nat.prime_two).2 (by omega)
        exact this.dvd_of_dvd_mul_left hv2
      refine ⟨hvp, hvn, ?_⟩
      have hv2' : ¬ v' ^ 2 ∣ n := by
        intro h2
        have := (hker v').1 ⟨hvp, by omega, h2⟩
        omega
      have := prod_dvd_U {v'} n hn (by simpa using ⟨hvp, hvn, hv2'⟩)
      simpa [hU] using this
  have hdown' : ∀ d, d ≤ m → (p (m - d)).Prime ∧ p (m - d) ∣ n ∧ p (m - d) + 1 ∣ 2 * n := by
    intro d
    induction d with
    | zero => intro _; simpa using hdesc (p m) hdown
    | succ d ihd =>
      intro hd
      obtain ⟨hpr, -, hp1⟩ := ihd (by omega)
      have hi : m - (d + 1) < m := by omega
      have hidx : m - (d + 1) + 1 = m - d := by omega
      obtain ⟨hp0, hp1', hm3, -, hpos, -, -, heq⟩ := hvalid (m - (d + 1)) hi
      rw [hidx] at heq hp1'
      have hdvd : p (m - (d + 1)) ∣ 2 * n := by
        rw [heq] at hp1
        exact (Dvd.intro_left _ rfl).trans hp1
      have hodd : (p (m - (d + 1))).Coprime 2 :=
        (Nat.coprime_primes hp0 Nat.prime_two).2 (by omega)
      have hdn : p (m - (d + 1)) ∣ n := hodd.dvd_of_dvd_mul_left hdvd
      exact ⟨hp0, hdn, hsingle _ hp0 hdn hm3⟩
  have hall : ∀ i ≤ m, (p i).Prime ∧ p i ∣ n ∧ p i + 1 ∣ 2 * n := by
    intro i hi
    have := hdown' (m - i) (by omega)
    rwa [show m - (m - i) = i by omega] at this
  refine ⟨fun i hi => ⟨(hall i hi).2.1, (hall i hi).2.2⟩, ?_⟩
  -- monotonicity
  have hlt : ∀ i, i < m → p i < p (i + 1) := by
    intro i hi
    obtain ⟨hp0, -, -, -, hpos, -, -, heq⟩ := hvalid i hi
    have h2 : 2 ≤ 2 ^ h i := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h i := Nat.pow_le_pow_right (by norm_num) hpos
    have := hp0.two_le
    nlinarith
  have hmono : ∀ i j, i < j → j ≤ m → p i < p j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact hlt i (by omega)
    | succ j hij ih => exact (ih (by omega)).trans (hlt j (by omega))
  set S := (Finset.range m).image (fun i => p (i + 1)) with hS
  have hinj : Set.InjOn (fun i => p (i + 1)) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd hij (hmono (i + 1) (j + 1) (by omega) (by omega)).ne
    · exact absurd hij (hmono (j + 1) (i + 1) (by omega) (by omega)).ne'
  have hSd : ∏ x ∈ S, (x + 1) ∣ 2 * n := by
    have := prod_dvd_U S n hn (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hpr, hdn, -⟩ := hall (i + 1) (by omega)
      refine ⟨hpr, hdn, ?_⟩
      intro h2
      have h3 := (hker _).1 ⟨hpr, by have := (hvalid i hi').2.2.2.1; omega, h2⟩
      have := (hvalid i hi').2.2.2.1
      omega)
    rwa [hU] at this
  rw [hS, Finset.prod_image hinj] at hSd
  have hdiv : 2 ^ (∑ i ∈ Finset.range m, h i) ∣ ∏ i ∈ Finset.range m, (p (i + 1) + 1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    have := (hvalid i (Finset.mem_range.mp hi)).2.2.2.2.2.2.2
    rw [this]
    exact Dvd.intro _ rfl
  have h2n := hdiv.trans hSd
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (p := 2) (by omega : 2 * n ≠ 0)).mp h2n
  rw [padicValNat.mul (by norm_num) hn.ne', padicValNat.self (by norm_num)] at hle
  omega
