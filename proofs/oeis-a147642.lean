import OMAStatements.S_oeis_a147642
import Mathlib

namespace A147642

open OMA.S_oeis_a147642

/-- Product of the 99 primes below 529 (only used to produce a candidate divisor). -/
def bigM : ℕ := 8709668761379269784034173446876636639594408083936553641753483991897255703964943107588335040121154680170867105541177741204814011615930342030904704147856733048115934632145172739949220591246493529224396454328521288726490

/-- `(59!)^18`. -/
def bigF : ℕ := 360101377028711128016053303626723124385863599569578410495892198622353574272185078739446566395344998633493790997791364613514653458289953894672482952812727321546054819814590759300089003667819410946100840708440463497815229856367369923443875292880801816586914406002048145867355050559425311967176161869241735117538769738179605718443357676030042838802385190385815654626159755213439136303446986677745557157923255528171163679839952036268949345198177370821055632447075456598577444863001320240473192481467935489147394026926451075683389165459708153562454100692780609543979494494980493922185645983527343477591557417987527807944188809580116237565332538195622572779795550893527427354454827253811314764103720436157226589605378363193746039319520599240751993489802204255538342976494945736950085956922134494326410128819965145456508815113106767035191402070862407851347604151170861877285578800985558532925863497768756373642260259092861085273777790569756313637114768285700705887473417524049354437369598504833330713482567705971806586538070870112598189259437735524561275324052092199336000339760134619185980807022472428739907273554847765712088252484233729742200706166514564325389957299183166665015172969714595305004891206343716765696000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Trial squarefree test: no `e` with `2 ≤ e ≤ k+1` has `e*e ∣ d`. -/
def sqfB : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => Nat.ble 1 (d % ((k + 2) * (k + 2))) && sqfB k d

/-- Candidate for the radical of `n` (correctness is never used, only checked). -/
def cand (n : ℕ) : ℕ := Nat.gcd n bigM * (n / Nat.gcd n (bigM ^ 18))

/-- A verified lower bound for `rad n` when `0 < n < 529^2`. -/
def LB (n : ℕ) : ℕ := cond (Nat.ble (n % cand n) 0 && sqfB 527 (cand n)) (cand n) 1

/-- No `s` with `r ≤ s < r + f` has `A ∣ s^18`. -/
def nsr : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, r, A => Nat.ble 1 (r ^ 18 % A) && nsr f (r + 1) A

def chk (C T K A : ℕ) : Bool :=
  Nat.ble 1 (bigF % A) || nsr K 1 A || Nat.ble 2 (Nat.gcd A (C - A)) ||
    Nat.ble T (LB A * LB (C - A))

/-- `f` holds on `[lo, lo + 2^k)`. -/
def allR (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo => allR f k lo && allR f k (lo + 2 ^ k)

/-- The check for one value of `A`; values outside `0 < A < C` pass. -/
def gC (C T K A : ℕ) : Bool := Nat.ble A 0 || Nat.ble C A || chk C T K A

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos (fun _ hp => Nat.pos_of_mem_primeFactors hp)

lemma rad_mul {a b : ℕ} (h : Nat.Coprime a b) : rad (a * b) = rad a * rad b := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

lemma rad_23_pow {x : ℕ} (hx : 1 ≤ x) : rad (23 ^ x) = 23 := by
  unfold rad
  rw [Nat.primeFactors_prime_pow (by omega) (by norm_num : Nat.Prime 23)]
  simp

lemma rad_pair {A B x : ℕ} (hx : 1 ≤ x) (h : IsPair A B (23 ^ x)) :
    rad (A * B * (A + B)) = rad A * rad B * 23 := by
  obtain ⟨_, _, hAB, hcop⟩ := h
  have h1 : Nat.Coprime A (A + B) := Nat.coprime_self_add_right.2 hcop
  have h2 : Nat.Coprime B (A + B) := Nat.coprime_add_self_right.2 hcop.symm
  have h3 : Nat.Coprime (A * B) (A + B) := (Nat.Coprime.mul_right h1.symm h2.symm).symm
  rw [rad_mul h3, rad_mul hcop, hAB, rad_23_pow hx]

lemma two_le_rad {A B x : ℕ} (hx : 1 ≤ x) (h : IsPair A B (23 ^ x)) :
    2 ≤ rad (A * B * (A + B)) := by
  rw [rad_pair hx h]
  calc 2 ≤ 1 * 1 * 23 := by norm_num
    _ ≤ rad A * rad B * 23 := Nat.mul_le_mul_right 23 (Nat.mul_le_mul (rad_pos A) (rad_pos B))

/-- A squarefree divisor of `n` is at most `rad n`. -/
lemma le_rad_of_sqf_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hs : Squarefree d) : d ≤ rad n := by
  have h1 : rad d = d := Nat.prod_primeFactors_of_squarefree hs
  have h2 : rad d ∣ rad n :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn)
  rw [h1] at h2
  exact Nat.le_of_dvd (rad_pos n) h2

/-- If `n` divides a power of `r` then `rad n ≤ r`. -/
lemma rad_le_of_dvd_pow {n r k : ℕ} (hr : 0 < r) (hk : k ≠ 0) (h : n ∣ r ^ k) : rad n ≤ r := by
  have h1 : rad n ∣ rad (r ^ k) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h (pow_pos hr k).ne')
  have h2 : rad (r ^ k) = rad r := by
    unfold rad
    rw [Nat.primeFactors_pow r hk]
  have h3 : rad r ∣ r := Nat.prod_primeFactors_dvd r
  rw [h2] at h1
  exact Nat.le_of_dvd hr (dvd_trans h1 h3)

/-- `n < 2^19` divides the 18th power of its radical. -/
lemma dvd_rad_pow {n : ℕ} (hn : 0 < n) (hlt : n < 2 ^ 19) : n ∣ rad n ^ 18 := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  · have hpn : p ∣ n := dvd_trans (dvd_pow_self p hk.ne') hpk
    have hprad : p ∣ rad n :=
      Finset.dvd_prod_of_mem (fun q => q) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩)
    have hk18 : k ≤ 18 := by
      have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have h2 : p ^ k ≤ n := Nat.le_of_dvd hn hpk
      have h3 : 2 ^ k < 2 ^ 19 := lt_of_le_of_lt (le_trans h1 h2) hlt
      have h4 : k < 19 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).1 h3
      omega
    exact dvd_trans (pow_dvd_pow_of_dvd hprad k) (pow_dvd_pow _ hk18)

lemma sqfB_spec : ∀ k d : ℕ, sqfB k d = true → ∀ e : ℕ, 2 ≤ e → e ≤ k + 1 → ¬ e * e ∣ d
  | 0, _, _, e, h2, h1 => by omega
  | k + 1, d, h, e, h2, h1 => by
    simp only [sqfB, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    rcases Nat.lt_or_ge e (k + 2) with hlt | hge
    · exact sqfB_spec k d hb e h2 (by omega)
    · have he : e = k + 2 := by omega
      subst he
      intro hdvd
      have hz := Nat.mod_eq_zero_of_dvd hdvd
      have h3 := Nat.le_of_ble_eq_true ha
      rw [hz] at h3
      omega

lemma sqf_of_sqfB {k d : ℕ} (hd : 0 < d) (hlt : d < (k + 2) * (k + 2))
    (h : sqfB k d = true) : Squarefree d := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  have hle : x * x ≤ d := Nat.le_of_dvd hd hdvd
  have hxk : x ≤ k + 1 := by
    by_contra hc
    have h1 : k + 2 ≤ x := by omega
    exact absurd (lt_of_lt_of_le hlt (le_trans (Nat.mul_le_mul h1 h1) hle)) (lt_irrefl _)
  exact sqfB_spec k d h x hx.two_le hxk hdvd

lemma LB_le_rad {n : ℕ} (hn : 0 < n) (hlt : n < 529 * 529) : LB n ≤ rad n := by
  unfold LB
  cases h : (Nat.ble (n % cand n) 0 && sqfB 527 (cand n))
  · exact rad_pos n
  · rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hmod : n % cand n = 0 := Nat.le_zero.mp (Nat.le_of_ble_eq_true h1)
    have hdvd : cand n ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hpos : 0 < cand n := Nat.pos_of_dvd_of_pos hdvd hn
    have hle : cand n ≤ n := Nat.le_of_dvd hn hdvd
    have hlt2 : cand n < (527 + 2) * (527 + 2) := by omega
    exact le_rad_of_sqf_dvd hn.ne' hdvd (sqf_of_sqfB hpos hlt2 h2)

lemma nsr_spec : ∀ f r A : ℕ, nsr f r A = true → ∀ s : ℕ, r ≤ s → s < r + f → ¬ A ∣ s ^ 18
  | 0, _, _, _, s, h1, h2 => by omega
  | f + 1, r, A, h, s, h1, h2 => by
    simp only [nsr, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    rcases Nat.lt_or_ge r s with hlt | hge
    · exact nsr_spec f (r + 1) A hb s hlt (by omega)
    · have hs : s = r := by omega
      rw [hs]
      intro hdvd
      have h3 : 1 ≤ r ^ 18 % A := Nat.le_of_ble_eq_true ha
      rw [Nat.mod_eq_zero_of_dvd hdvd] at h3
      exact absurd h3 (by norm_num)

lemma allR_spec (f : ℕ → Bool) :
    ∀ k lo : ℕ, allR f k lo = true → ∀ i : ℕ, i < 2 ^ k → f (lo + i) = true
  | 0, lo, h, i, hi => by
    have h0 : (2 : ℕ) ^ 0 = 1 := pow_zero 2
    have hi0 : i = 0 := by omega
    subst hi0
    simpa [allR] using h
  | k + 1, lo, h, i, hi => by
    simp only [allR, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have hpow : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    rcases Nat.lt_or_ge i (2 ^ k) with hlt | hge
    · exact allR_spec f k lo ha i hlt
    · have h2 : i - 2 ^ k < 2 ^ k := by omega
      have h3 := allR_spec f k (lo + 2 ^ k) hb (i - 2 ^ k) h2
      have e : lo + 2 ^ k + (i - 2 ^ k) = lo + i := by omega
      rwa [e] at h3

theorem bigF_eq : bigF = Nat.factorial 59 ^ 18 := by decide +kernel

/-- Soundness of the Boolean check. -/
theorem core (C T K : ℕ) (hC : C ≤ 279841) (hK : K ≤ 59) (hT : T ≤ (K + 1) * (K + 1))
    (h : ∀ A : ℕ, A < C → gC C T K A = true) :
    ∀ A B : ℕ, 0 < A → 0 < B → A + B = C → Nat.Coprime A B → T ≤ rad A * rad B := by
  have h19 : (2 : ℕ) ^ 19 = 524288 := by norm_num
  have key : ∀ A B : ℕ, 0 < A → 0 < B → A + B = C → Nat.Coprime A B → rad A ≤ K →
      T ≤ rad A * rad B := by
    intro A B hA hB hAB hcop hrad
    have hAlt : A < 2 ^ 19 := by omega
    have h1 := h A (by omega)
    unfold gC at h1
    simp only [Bool.or_eq_true] at h1
    rcases h1 with (h1 | h1) | h1
    · have h2 := Nat.le_of_ble_eq_true h1
      omega
    · have h2 := Nat.le_of_ble_eq_true h1
      omega
    · unfold chk at h1
      simp only [Bool.or_eq_true] at h1
      have hB' : C - A = B := by omega
      rw [hB'] at h1
      have hdvd : A ∣ rad A ^ 18 := dvd_rad_pow hA hAlt
      rcases h1 with ((h1 | h1) | h1) | h1
      · have h2 := Nat.le_of_ble_eq_true h1
        have h3 : rad A ∣ Nat.factorial 59 :=
          Nat.dvd_factorial (rad_pos A) (le_trans hrad hK)
        have h4 : rad A ^ 18 ∣ bigF := by
          rw [bigF_eq]
          exact pow_dvd_pow_of_dvd h3 18
        rw [Nat.mod_eq_zero_of_dvd (dvd_trans hdvd h4)] at h2
        omega
      · exact absurd hdvd (nsr_spec K 1 A h1 (rad A) (rad_pos A) (by omega))
      · have h2 := Nat.le_of_ble_eq_true h1
        have h3 : Nat.gcd A B = 1 := hcop
        omega
      · have h2 := Nat.le_of_ble_eq_true h1
        have hAlt2 : A < 529 * 529 := by omega
        have hBlt2 : B < 529 * 529 := by omega
        exact le_trans h2 (Nat.mul_le_mul (LB_le_rad hA hAlt2) (LB_le_rad hB hBlt2))
  intro A B hA hB hAB hcop
  by_contra hlt
  rcases Nat.lt_or_ge K (rad A) with h1 | h1
  · rcases Nat.lt_or_ge K (rad B) with h2 | h2
    · have h3 : (K + 1) * (K + 1) ≤ rad A * rad B := Nat.mul_le_mul h1 h2
      exact hlt (le_trans hT h3)
    · have h3 := key B A hB hA (by omega) hcop.symm h2
      rw [Nat.mul_comm] at h3
      exact hlt h3
  · exact hlt (key A B hA hB hAB hcop h1)

/-- Lower bound for the radical of every admissible triple at one level. -/
lemma lvl (x C T K : ℕ) (hx : 1 ≤ x) (hCx : 23 ^ x = C) (hC : C ≤ 279841) (hK : K ≤ 59)
    (hT : T ≤ (K + 1) * (K + 1)) (h : ∀ A : ℕ, A < C → gC C T K A = true) :
    ∀ A B : ℕ, IsPair A B (23 ^ x) → T * 23 ≤ rad (A * B * (A + B)) := by
  intro A B hp
  rw [rad_pair hx hp]
  obtain ⟨hA, hB, hAB, hcop⟩ := hp
  exact Nat.mul_le_mul_right 23 (core C T K hC hK hT h A B hA hB (hAB.trans hCx) hcop)

/-- Extending a verified range by one block. -/
lemma step (f : ℕ → Bool) (k lo hi : ℕ) (hhi : hi = lo + 2 ^ k)
    (h1 : ∀ A : ℕ, A < lo → f A = true) (h2 : allR f k lo = true) :
    ∀ A : ℕ, A < hi → f A = true := by
  intro A hA
  rcases Nat.lt_or_ge A lo with h | h
  · exact h1 A h
  · have h3 := allR_spec f k lo h2 (A - lo) (by omega)
    have e : lo + (A - lo) = A := by omega
    rwa [e] at h3

lemma base (f : ℕ → Bool) : ∀ A : ℕ, A < 0 → f A = true :=
  fun A h => absurd h (Nat.not_lt_zero A)

set_option maxHeartbeats 0 in
/-- Level 1: the check holds for every `A < 4096` (kernel-evaluated blocks: 1). -/
theorem U1 : ∀ A : ℕ, A < 4096 → gC 23 14 3 A = true := by
  have u0 : ∀ A : ℕ, A < 0 → gC 23 14 3 A = true := base _
  have c1 : allR (gC 23 14 3) 12 0 = true := by decide +kernel
  have u1 : ∀ A : ℕ, A < 4096 → gC 23 14 3 A = true := step _ 12 0 4096 (by norm_num) u0 c1
  exact u1

set_option maxHeartbeats 0 in
/-- Level 2: the check holds for every `A < 4096` (kernel-evaluated blocks: 1). -/
theorem U2 : ∀ A : ℕ, A < 4096 → gC 529 14 3 A = true := by
  have u0 : ∀ A : ℕ, A < 0 → gC 529 14 3 A = true := base _
  have c1 : allR (gC 529 14 3) 12 0 = true := by decide +kernel
  have u1 : ∀ A : ℕ, A < 4096 → gC 529 14 3 A = true := step _ 12 0 4096 (by norm_num) u0 c1
  exact u1

set_option maxHeartbeats 0 in
/-- Level 3: the check holds for every `A < 12288` (kernel-evaluated blocks: 3). -/
theorem U3 : ∀ A : ℕ, A < 12288 → gC 12167 14 3 A = true := by
  have u0 : ∀ A : ℕ, A < 0 → gC 12167 14 3 A = true := base _
  have c1 : allR (gC 12167 14 3) 12 0 = true := by decide +kernel
  have u1 : ∀ A : ℕ, A < 4096 → gC 12167 14 3 A = true := step _ 12 0 4096 (by norm_num) u0 c1
  have c2 : allR (gC 12167 14 3) 12 4096 = true := by decide +kernel
  have u2 : ∀ A : ℕ, A < 8192 → gC 12167 14 3 A = true := step _ 12 4096 8192 (by norm_num) u1 c2
  have c3 : allR (gC 12167 14 3) 12 8192 = true := by decide +kernel
  have u3 : ∀ A : ℕ, A < 12288 → gC 12167 14 3 A = true := step _ 12 8192 12288 (by norm_num) u2 c3
  exact u3

set_option maxHeartbeats 0 in
/-- Level 4: the check holds for every `A < 281184` (kernel-evaluated blocks: 80). -/
theorem U4 : ∀ A : ℕ, A < 281184 → gC 279841 3550 59 A = true := by
  have u0 : ∀ A : ℕ, A < 0 → gC 279841 3550 59 A = true := base _
  have c1 : allR (gC 279841 3550 59) 5 0 = true := by decide +kernel
  have u1 : ∀ A : ℕ, A < 32 → gC 279841 3550 59 A = true := step _ 5 0 32 (by norm_num) u0 c1
  have c2 : allR (gC 279841 3550 59) 6 32 = true := by decide +kernel
  have u2 : ∀ A : ℕ, A < 96 → gC 279841 3550 59 A = true := step _ 6 32 96 (by norm_num) u1 c2
  have c3 : allR (gC 279841 3550 59) 7 96 = true := by decide +kernel
  have u3 : ∀ A : ℕ, A < 224 → gC 279841 3550 59 A = true := step _ 7 96 224 (by norm_num) u2 c3
  have c4 : allR (gC 279841 3550 59) 7 224 = true := by decide +kernel
  have u4 : ∀ A : ℕ, A < 352 → gC 279841 3550 59 A = true := step _ 7 224 352 (by norm_num) u3 c4
  have c5 : allR (gC 279841 3550 59) 8 352 = true := by decide +kernel
  have u5 : ∀ A : ℕ, A < 608 → gC 279841 3550 59 A = true := step _ 8 352 608 (by norm_num) u4 c5
  have c6 : allR (gC 279841 3550 59) 8 608 = true := by decide +kernel
  have u6 : ∀ A : ℕ, A < 864 → gC 279841 3550 59 A = true := step _ 8 608 864 (by norm_num) u5 c6
  have c7 : allR (gC 279841 3550 59) 8 864 = true := by decide +kernel
  have u7 : ∀ A : ℕ, A < 1120 → gC 279841 3550 59 A = true := step _ 8 864 1120 (by norm_num) u6 c7
  have c8 : allR (gC 279841 3550 59) 9 1120 = true := by decide +kernel
  have u8 : ∀ A : ℕ, A < 1632 → gC 279841 3550 59 A = true := step _ 9 1120 1632 (by norm_num) u7 c8
  have c9 : allR (gC 279841 3550 59) 10 1632 = true := by decide +kernel
  have u9 : ∀ A : ℕ, A < 2656 → gC 279841 3550 59 A = true := step _ 10 1632 2656 (by norm_num) u8 c9
  have c10 : allR (gC 279841 3550 59) 10 2656 = true := by decide +kernel
  have u10 : ∀ A : ℕ, A < 3680 → gC 279841 3550 59 A = true := step _ 10 2656 3680 (by norm_num) u9 c10
  have c11 : allR (gC 279841 3550 59) 10 3680 = true := by decide +kernel
  have u11 : ∀ A : ℕ, A < 4704 → gC 279841 3550 59 A = true := step _ 10 3680 4704 (by norm_num) u10 c11
  have c12 : allR (gC 279841 3550 59) 11 4704 = true := by decide +kernel
  have u12 : ∀ A : ℕ, A < 6752 → gC 279841 3550 59 A = true := step _ 11 4704 6752 (by norm_num) u11 c12
  have c13 : allR (gC 279841 3550 59) 11 6752 = true := by decide +kernel
  have u13 : ∀ A : ℕ, A < 8800 → gC 279841 3550 59 A = true := step _ 11 6752 8800 (by norm_num) u12 c13
  have c14 : allR (gC 279841 3550 59) 11 8800 = true := by decide +kernel
  have u14 : ∀ A : ℕ, A < 10848 → gC 279841 3550 59 A = true := step _ 11 8800 10848 (by norm_num) u13 c14
  have c15 : allR (gC 279841 3550 59) 12 10848 = true := by decide +kernel
  have u15 : ∀ A : ℕ, A < 14944 → gC 279841 3550 59 A = true := step _ 12 10848 14944 (by norm_num) u14 c15
  have c16 : allR (gC 279841 3550 59) 12 14944 = true := by decide +kernel
  have u16 : ∀ A : ℕ, A < 19040 → gC 279841 3550 59 A = true := step _ 12 14944 19040 (by norm_num) u15 c16
  have c17 : allR (gC 279841 3550 59) 12 19040 = true := by decide +kernel
  have u17 : ∀ A : ℕ, A < 23136 → gC 279841 3550 59 A = true := step _ 12 19040 23136 (by norm_num) u16 c17
  have c18 : allR (gC 279841 3550 59) 12 23136 = true := by decide +kernel
  have u18 : ∀ A : ℕ, A < 27232 → gC 279841 3550 59 A = true := step _ 12 23136 27232 (by norm_num) u17 c18
  have c19 : allR (gC 279841 3550 59) 12 27232 = true := by decide +kernel
  have u19 : ∀ A : ℕ, A < 31328 → gC 279841 3550 59 A = true := step _ 12 27232 31328 (by norm_num) u18 c19
  have c20 : allR (gC 279841 3550 59) 12 31328 = true := by decide +kernel
  have u20 : ∀ A : ℕ, A < 35424 → gC 279841 3550 59 A = true := step _ 12 31328 35424 (by norm_num) u19 c20
  have c21 : allR (gC 279841 3550 59) 12 35424 = true := by decide +kernel
  have u21 : ∀ A : ℕ, A < 39520 → gC 279841 3550 59 A = true := step _ 12 35424 39520 (by norm_num) u20 c21
  have c22 : allR (gC 279841 3550 59) 12 39520 = true := by decide +kernel
  have u22 : ∀ A : ℕ, A < 43616 → gC 279841 3550 59 A = true := step _ 12 39520 43616 (by norm_num) u21 c22
  have c23 : allR (gC 279841 3550 59) 12 43616 = true := by decide +kernel
  have u23 : ∀ A : ℕ, A < 47712 → gC 279841 3550 59 A = true := step _ 12 43616 47712 (by norm_num) u22 c23
  have c24 : allR (gC 279841 3550 59) 12 47712 = true := by decide +kernel
  have u24 : ∀ A : ℕ, A < 51808 → gC 279841 3550 59 A = true := step _ 12 47712 51808 (by norm_num) u23 c24
  have c25 : allR (gC 279841 3550 59) 12 51808 = true := by decide +kernel
  have u25 : ∀ A : ℕ, A < 55904 → gC 279841 3550 59 A = true := step _ 12 51808 55904 (by norm_num) u24 c25
  have c26 : allR (gC 279841 3550 59) 12 55904 = true := by decide +kernel
  have u26 : ∀ A : ℕ, A < 60000 → gC 279841 3550 59 A = true := step _ 12 55904 60000 (by norm_num) u25 c26
  have c27 : allR (gC 279841 3550 59) 12 60000 = true := by decide +kernel
  have u27 : ∀ A : ℕ, A < 64096 → gC 279841 3550 59 A = true := step _ 12 60000 64096 (by norm_num) u26 c27
  have c28 : allR (gC 279841 3550 59) 12 64096 = true := by decide +kernel
  have u28 : ∀ A : ℕ, A < 68192 → gC 279841 3550 59 A = true := step _ 12 64096 68192 (by norm_num) u27 c28
  have c29 : allR (gC 279841 3550 59) 12 68192 = true := by decide +kernel
  have u29 : ∀ A : ℕ, A < 72288 → gC 279841 3550 59 A = true := step _ 12 68192 72288 (by norm_num) u28 c29
  have c30 : allR (gC 279841 3550 59) 12 72288 = true := by decide +kernel
  have u30 : ∀ A : ℕ, A < 76384 → gC 279841 3550 59 A = true := step _ 12 72288 76384 (by norm_num) u29 c30
  have c31 : allR (gC 279841 3550 59) 12 76384 = true := by decide +kernel
  have u31 : ∀ A : ℕ, A < 80480 → gC 279841 3550 59 A = true := step _ 12 76384 80480 (by norm_num) u30 c31
  have c32 : allR (gC 279841 3550 59) 12 80480 = true := by decide +kernel
  have u32 : ∀ A : ℕ, A < 84576 → gC 279841 3550 59 A = true := step _ 12 80480 84576 (by norm_num) u31 c32
  have c33 : allR (gC 279841 3550 59) 12 84576 = true := by decide +kernel
  have u33 : ∀ A : ℕ, A < 88672 → gC 279841 3550 59 A = true := step _ 12 84576 88672 (by norm_num) u32 c33
  have c34 : allR (gC 279841 3550 59) 12 88672 = true := by decide +kernel
  have u34 : ∀ A : ℕ, A < 92768 → gC 279841 3550 59 A = true := step _ 12 88672 92768 (by norm_num) u33 c34
  have c35 : allR (gC 279841 3550 59) 12 92768 = true := by decide +kernel
  have u35 : ∀ A : ℕ, A < 96864 → gC 279841 3550 59 A = true := step _ 12 92768 96864 (by norm_num) u34 c35
  have c36 : allR (gC 279841 3550 59) 12 96864 = true := by decide +kernel
  have u36 : ∀ A : ℕ, A < 100960 → gC 279841 3550 59 A = true := step _ 12 96864 100960 (by norm_num) u35 c36
  have c37 : allR (gC 279841 3550 59) 12 100960 = true := by decide +kernel
  have u37 : ∀ A : ℕ, A < 105056 → gC 279841 3550 59 A = true := step _ 12 100960 105056 (by norm_num) u36 c37
  have c38 : allR (gC 279841 3550 59) 12 105056 = true := by decide +kernel
  have u38 : ∀ A : ℕ, A < 109152 → gC 279841 3550 59 A = true := step _ 12 105056 109152 (by norm_num) u37 c38
  have c39 : allR (gC 279841 3550 59) 12 109152 = true := by decide +kernel
  have u39 : ∀ A : ℕ, A < 113248 → gC 279841 3550 59 A = true := step _ 12 109152 113248 (by norm_num) u38 c39
  have c40 : allR (gC 279841 3550 59) 12 113248 = true := by decide +kernel
  have u40 : ∀ A : ℕ, A < 117344 → gC 279841 3550 59 A = true := step _ 12 113248 117344 (by norm_num) u39 c40
  have c41 : allR (gC 279841 3550 59) 12 117344 = true := by decide +kernel
  have u41 : ∀ A : ℕ, A < 121440 → gC 279841 3550 59 A = true := step _ 12 117344 121440 (by norm_num) u40 c41
  have c42 : allR (gC 279841 3550 59) 12 121440 = true := by decide +kernel
  have u42 : ∀ A : ℕ, A < 125536 → gC 279841 3550 59 A = true := step _ 12 121440 125536 (by norm_num) u41 c42
  have c43 : allR (gC 279841 3550 59) 12 125536 = true := by decide +kernel
  have u43 : ∀ A : ℕ, A < 129632 → gC 279841 3550 59 A = true := step _ 12 125536 129632 (by norm_num) u42 c43
  have c44 : allR (gC 279841 3550 59) 12 129632 = true := by decide +kernel
  have u44 : ∀ A : ℕ, A < 133728 → gC 279841 3550 59 A = true := step _ 12 129632 133728 (by norm_num) u43 c44
  have c45 : allR (gC 279841 3550 59) 12 133728 = true := by decide +kernel
  have u45 : ∀ A : ℕ, A < 137824 → gC 279841 3550 59 A = true := step _ 12 133728 137824 (by norm_num) u44 c45
  have c46 : allR (gC 279841 3550 59) 12 137824 = true := by decide +kernel
  have u46 : ∀ A : ℕ, A < 141920 → gC 279841 3550 59 A = true := step _ 12 137824 141920 (by norm_num) u45 c46
  have c47 : allR (gC 279841 3550 59) 12 141920 = true := by decide +kernel
  have u47 : ∀ A : ℕ, A < 146016 → gC 279841 3550 59 A = true := step _ 12 141920 146016 (by norm_num) u46 c47
  have c48 : allR (gC 279841 3550 59) 12 146016 = true := by decide +kernel
  have u48 : ∀ A : ℕ, A < 150112 → gC 279841 3550 59 A = true := step _ 12 146016 150112 (by norm_num) u47 c48
  have c49 : allR (gC 279841 3550 59) 12 150112 = true := by decide +kernel
  have u49 : ∀ A : ℕ, A < 154208 → gC 279841 3550 59 A = true := step _ 12 150112 154208 (by norm_num) u48 c49
  have c50 : allR (gC 279841 3550 59) 12 154208 = true := by decide +kernel
  have u50 : ∀ A : ℕ, A < 158304 → gC 279841 3550 59 A = true := step _ 12 154208 158304 (by norm_num) u49 c50
  have c51 : allR (gC 279841 3550 59) 12 158304 = true := by decide +kernel
  have u51 : ∀ A : ℕ, A < 162400 → gC 279841 3550 59 A = true := step _ 12 158304 162400 (by norm_num) u50 c51
  have c52 : allR (gC 279841 3550 59) 12 162400 = true := by decide +kernel
  have u52 : ∀ A : ℕ, A < 166496 → gC 279841 3550 59 A = true := step _ 12 162400 166496 (by norm_num) u51 c52
  have c53 : allR (gC 279841 3550 59) 12 166496 = true := by decide +kernel
  have u53 : ∀ A : ℕ, A < 170592 → gC 279841 3550 59 A = true := step _ 12 166496 170592 (by norm_num) u52 c53
  have c54 : allR (gC 279841 3550 59) 12 170592 = true := by decide +kernel
  have u54 : ∀ A : ℕ, A < 174688 → gC 279841 3550 59 A = true := step _ 12 170592 174688 (by norm_num) u53 c54
  have c55 : allR (gC 279841 3550 59) 12 174688 = true := by decide +kernel
  have u55 : ∀ A : ℕ, A < 178784 → gC 279841 3550 59 A = true := step _ 12 174688 178784 (by norm_num) u54 c55
  have c56 : allR (gC 279841 3550 59) 12 178784 = true := by decide +kernel
  have u56 : ∀ A : ℕ, A < 182880 → gC 279841 3550 59 A = true := step _ 12 178784 182880 (by norm_num) u55 c56
  have c57 : allR (gC 279841 3550 59) 12 182880 = true := by decide +kernel
  have u57 : ∀ A : ℕ, A < 186976 → gC 279841 3550 59 A = true := step _ 12 182880 186976 (by norm_num) u56 c57
  have c58 : allR (gC 279841 3550 59) 12 186976 = true := by decide +kernel
  have u58 : ∀ A : ℕ, A < 191072 → gC 279841 3550 59 A = true := step _ 12 186976 191072 (by norm_num) u57 c58
  have c59 : allR (gC 279841 3550 59) 12 191072 = true := by decide +kernel
  have u59 : ∀ A : ℕ, A < 195168 → gC 279841 3550 59 A = true := step _ 12 191072 195168 (by norm_num) u58 c59
  have c60 : allR (gC 279841 3550 59) 12 195168 = true := by decide +kernel
  have u60 : ∀ A : ℕ, A < 199264 → gC 279841 3550 59 A = true := step _ 12 195168 199264 (by norm_num) u59 c60
  have c61 : allR (gC 279841 3550 59) 12 199264 = true := by decide +kernel
  have u61 : ∀ A : ℕ, A < 203360 → gC 279841 3550 59 A = true := step _ 12 199264 203360 (by norm_num) u60 c61
  have c62 : allR (gC 279841 3550 59) 12 203360 = true := by decide +kernel
  have u62 : ∀ A : ℕ, A < 207456 → gC 279841 3550 59 A = true := step _ 12 203360 207456 (by norm_num) u61 c62
  have c63 : allR (gC 279841 3550 59) 12 207456 = true := by decide +kernel
  have u63 : ∀ A : ℕ, A < 211552 → gC 279841 3550 59 A = true := step _ 12 207456 211552 (by norm_num) u62 c63
  have c64 : allR (gC 279841 3550 59) 12 211552 = true := by decide +kernel
  have u64 : ∀ A : ℕ, A < 215648 → gC 279841 3550 59 A = true := step _ 12 211552 215648 (by norm_num) u63 c64
  have c65 : allR (gC 279841 3550 59) 12 215648 = true := by decide +kernel
  have u65 : ∀ A : ℕ, A < 219744 → gC 279841 3550 59 A = true := step _ 12 215648 219744 (by norm_num) u64 c65
  have c66 : allR (gC 279841 3550 59) 12 219744 = true := by decide +kernel
  have u66 : ∀ A : ℕ, A < 223840 → gC 279841 3550 59 A = true := step _ 12 219744 223840 (by norm_num) u65 c66
  have c67 : allR (gC 279841 3550 59) 12 223840 = true := by decide +kernel
  have u67 : ∀ A : ℕ, A < 227936 → gC 279841 3550 59 A = true := step _ 12 223840 227936 (by norm_num) u66 c67
  have c68 : allR (gC 279841 3550 59) 12 227936 = true := by decide +kernel
  have u68 : ∀ A : ℕ, A < 232032 → gC 279841 3550 59 A = true := step _ 12 227936 232032 (by norm_num) u67 c68
  have c69 : allR (gC 279841 3550 59) 12 232032 = true := by decide +kernel
  have u69 : ∀ A : ℕ, A < 236128 → gC 279841 3550 59 A = true := step _ 12 232032 236128 (by norm_num) u68 c69
  have c70 : allR (gC 279841 3550 59) 12 236128 = true := by decide +kernel
  have u70 : ∀ A : ℕ, A < 240224 → gC 279841 3550 59 A = true := step _ 12 236128 240224 (by norm_num) u69 c70
  have c71 : allR (gC 279841 3550 59) 12 240224 = true := by decide +kernel
  have u71 : ∀ A : ℕ, A < 244320 → gC 279841 3550 59 A = true := step _ 12 240224 244320 (by norm_num) u70 c71
  have c72 : allR (gC 279841 3550 59) 12 244320 = true := by decide +kernel
  have u72 : ∀ A : ℕ, A < 248416 → gC 279841 3550 59 A = true := step _ 12 244320 248416 (by norm_num) u71 c72
  have c73 : allR (gC 279841 3550 59) 12 248416 = true := by decide +kernel
  have u73 : ∀ A : ℕ, A < 252512 → gC 279841 3550 59 A = true := step _ 12 248416 252512 (by norm_num) u72 c73
  have c74 : allR (gC 279841 3550 59) 12 252512 = true := by decide +kernel
  have u74 : ∀ A : ℕ, A < 256608 → gC 279841 3550 59 A = true := step _ 12 252512 256608 (by norm_num) u73 c74
  have c75 : allR (gC 279841 3550 59) 12 256608 = true := by decide +kernel
  have u75 : ∀ A : ℕ, A < 260704 → gC 279841 3550 59 A = true := step _ 12 256608 260704 (by norm_num) u74 c75
  have c76 : allR (gC 279841 3550 59) 12 260704 = true := by decide +kernel
  have u76 : ∀ A : ℕ, A < 264800 → gC 279841 3550 59 A = true := step _ 12 260704 264800 (by norm_num) u75 c76
  have c77 : allR (gC 279841 3550 59) 12 264800 = true := by decide +kernel
  have u77 : ∀ A : ℕ, A < 268896 → gC 279841 3550 59 A = true := step _ 12 264800 268896 (by norm_num) u76 c77
  have c78 : allR (gC 279841 3550 59) 12 268896 = true := by decide +kernel
  have u78 : ∀ A : ℕ, A < 272992 → gC 279841 3550 59 A = true := step _ 12 268896 272992 (by norm_num) u77 c78
  have c79 : allR (gC 279841 3550 59) 12 272992 = true := by decide +kernel
  have u79 : ∀ A : ℕ, A < 277088 → gC 279841 3550 59 A = true := step _ 12 272992 277088 (by norm_num) u78 c79
  have c80 : allR (gC 279841 3550 59) 12 277088 = true := by decide +kernel
  have u80 : ∀ A : ℕ, A < 281184 → gC 279841 3550 59 A = true := step _ 12 277088 281184 (by norm_num) u79 c80
  exact u80

theorem L1 : ∀ A B : ℕ, IsPair A B (23 ^ 1) → 14 * 23 ≤ rad (A * B * (A + B)) :=
  lvl 1 23 14 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun A hA => U1 A (by omega))

theorem L2 : ∀ A B : ℕ, IsPair A B (23 ^ 2) → 14 * 23 ≤ rad (A * B * (A + B)) :=
  lvl 2 529 14 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun A hA => U2 A (by omega))

theorem L3 : ∀ A B : ℕ, IsPair A B (23 ^ 3) → 14 * 23 ≤ rad (A * B * (A + B)) :=
  lvl 3 12167 14 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun A hA => U3 A (by omega))

theorem L4 : ∀ A B : ℕ, IsPair A B (23 ^ 4) → 3550 * 23 ≤ rad (A * B * (A + B)) :=
  lvl 4 279841 3550 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun A hA => U4 A (by omega))

lemma merit_formula (A B x R : ℕ) (hAB : A + B = 23 ^ x) (hR : rad (A * B * (A + B)) = R) :
    merit A B = (x : ℝ) * Real.log 23 / Real.log (R : ℝ) := by
  unfold merit
  rw [hR, hAB]
  push_cast
  rw [Real.log_pow]

/-- Comparing two merits is an integer comparison. -/
lemma merit_lt_iff (A B A' B' x y R R' : ℕ) (hAB : A + B = 23 ^ x) (hAB' : A' + B' = 23 ^ y)
    (hR : rad (A * B * (A + B)) = R) (hR' : rad (A' * B' * (A' + B')) = R')
    (h2 : 2 ≤ R) (h2' : 2 ≤ R') :
    merit A' B' < merit A B ↔ R ^ y < R' ^ x := by
  rw [merit_formula A B x R hAB hR, merit_formula A' B' y R' hAB' hR']
  have hl : 0 < Real.log 23 := Real.log_pos (by norm_num)
  have hR1 : (1 : ℝ) < (R : ℝ) := by
    have : 1 < R := by omega
    exact_mod_cast this
  have hR1' : (1 : ℝ) < (R' : ℝ) := by
    have : 1 < R' := by omega
    exact_mod_cast this
  have hRp : (0 : ℝ) < (R : ℝ) := by linarith
  have hRp' : (0 : ℝ) < (R' : ℝ) := by linarith
  have hL : 0 < Real.log (R : ℝ) := Real.log_pos hR1
  have hL' : 0 < Real.log (R' : ℝ) := Real.log_pos hR1'
  rw [div_lt_div_iff₀ hL' hL]
  have e1 : (y : ℝ) * Real.log 23 * Real.log (R : ℝ) =
      Real.log 23 * Real.log ((R : ℝ) ^ y) := by
    rw [Real.log_pow]
    ring
  have e2 : (x : ℝ) * Real.log 23 * Real.log (R' : ℝ) =
      Real.log 23 * Real.log ((R' : ℝ) ^ x) := by
    rw [Real.log_pow]
    ring
  have key : Real.log ((R : ℝ) ^ y) < Real.log ((R' : ℝ) ^ x) ↔ R ^ y < R' ^ x := by
    rw [Real.log_lt_log_iff (pow_pos hRp y) (pow_pos hRp' x)]
    exact_mod_cast Iff.rfl
  rw [e1, e2, ← key]
  exact ⟨fun h => lt_of_mul_lt_mul_left h hl.le, fun h => mul_lt_mul_of_pos_left h hl⟩

/-- A pair whose radical is small enough against all lower levels gives a record. -/
lemma rec_of {x A B Rup : ℕ} (hx : 1 ≤ x) (hp : IsPair A B (23 ^ x))
    (hup : rad (A * B * (A + B)) ≤ Rup)
    (hlow : ∀ y : ℕ, 1 ≤ y → y < x → ∀ A' B' : ℕ, IsPair A' B' (23 ^ y) →
      Rup ^ y < rad (A' * B' * (A' + B')) ^ x) : IsRecord x := by
  unfold IsRecord
  refine ⟨hx, A, B, hp, ?_⟩
  intro y hy hyx A' B' hp'
  have hAB : A + B = 23 ^ x := by
    obtain ⟨_, _, h, _⟩ := hp
    exact h
  have hAB' : A' + B' = 23 ^ y := by
    obtain ⟨_, _, h, _⟩ := hp'
    exact h
  rw [merit_lt_iff A B A' B' x y _ _ hAB hAB' rfl rfl (two_le_rad hx hp) (two_le_rad hy hp')]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hup y) (hlow y hy hyx A' B' hp')

lemma pair1 : IsPair 1 22 (23 ^ 1) := by
  unfold IsPair
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma pair2 : IsPair 17 512 (23 ^ 2) := by
  unfold IsPair
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma pair3 : IsPair 162 12005 (23 ^ 3) := by
  unfold IsPair
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma pair5 : IsPair 2 6436341 (23 ^ 5) := by
  unfold IsPair
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

lemma up2 : rad (17 * 512 * (17 + 512)) ≤ 782 := by
  rw [rad_pair (by norm_num) pair2]
  have h1 : rad 17 ≤ 17 :=
    rad_le_of_dvd_pow (r := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 : rad 512 ≤ 2 :=
    rad_le_of_dvd_pow (r := 2) (k := 9) (by norm_num) (by norm_num) (by norm_num)
  calc rad 17 * rad 512 * 23 ≤ 17 * 2 * 23 := Nat.mul_le_mul_right 23 (Nat.mul_le_mul h1 h2)
    _ = 782 := by norm_num

lemma up3 : rad (162 * 12005 * (162 + 12005)) ≤ 4830 := by
  rw [rad_pair (by norm_num) pair3]
  have h1 : rad 162 ≤ 6 :=
    rad_le_of_dvd_pow (r := 6) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have h2 : rad 12005 ≤ 35 :=
    rad_le_of_dvd_pow (r := 35) (k := 4) (by norm_num) (by norm_num) (by norm_num)
  calc rad 162 * rad 12005 * 23 ≤ 6 * 35 * 23 := Nat.mul_le_mul_right 23 (Nat.mul_le_mul h1 h2)
    _ = 4830 := by norm_num

lemma up5 : rad (2 * 6436341 * (2 + 6436341)) ≤ 15042 := by
  rw [rad_pair (by norm_num) pair5]
  have h1 : rad 2 ≤ 2 :=
    rad_le_of_dvd_pow (r := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
  have h2 : rad 6436341 ≤ 327 :=
    rad_le_of_dvd_pow (r := 327) (k := 10) (by norm_num) (by norm_num) (by norm_num)
  calc rad 2 * rad 6436341 * 23 ≤ 2 * 327 * 23 := Nat.mul_le_mul_right 23 (Nat.mul_le_mul h1 h2)
    _ = 15042 := by norm_num

theorem rec1 : IsRecord 1 :=
  rec_of (Rup := 1 * 22 * (1 + 22)) le_rfl pair1
    (Nat.le_of_dvd (by norm_num) (Nat.prod_primeFactors_dvd _))
    (fun y hy hy1 => by omega)

theorem rec2 : IsRecord 2 := by
  refine rec_of (by norm_num) pair2 up2 ?_
  intro y hy hyx A' B' hp'
  have hy1 : y = 1 := by omega
  subst hy1
  calc 782 ^ 1 < (14 * 23) ^ 2 := by norm_num
    _ ≤ rad (A' * B' * (A' + B')) ^ 2 := Nat.pow_le_pow_left (L1 A' B' hp') 2

theorem rec3 : IsRecord 3 := by
  refine rec_of (by norm_num) pair3 up3 ?_
  intro y hy hyx A' B' hp'
  interval_cases y
  · calc 4830 ^ 1 < (14 * 23) ^ 3 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 3 := Nat.pow_le_pow_left (L1 A' B' hp') 3
  · calc 4830 ^ 2 < (14 * 23) ^ 3 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 3 := Nat.pow_le_pow_left (L2 A' B' hp') 3

theorem rec5 : IsRecord 5 := by
  refine rec_of (by norm_num) pair5 up5 ?_
  intro y hy hyx A' B' hp'
  interval_cases y
  · calc 15042 ^ 1 < (14 * 23) ^ 5 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 5 := Nat.pow_le_pow_left (L1 A' B' hp') 5
  · calc 15042 ^ 2 < (14 * 23) ^ 5 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 5 := Nat.pow_le_pow_left (L2 A' B' hp') 5
  · calc 15042 ^ 3 < (14 * 23) ^ 5 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 5 := Nat.pow_le_pow_left (L3 A' B' hp') 5
  · calc 15042 ^ 4 < (3550 * 23) ^ 5 := by norm_num
      _ ≤ rad (A' * B' * (A' + B')) ^ 5 := Nat.pow_le_pow_left (L4 A' B' hp') 5

theorem not_rec4 : ¬ IsRecord 4 := by
  unfold IsRecord
  rintro ⟨_, A, B, hp, hall⟩
  have h := hall 3 (by norm_num) (by norm_num) 162 12005 pair3
  have hAB : A + B = 23 ^ 4 := by
    obtain ⟨_, _, h, _⟩ := hp
    exact h
  have hAB3 : 162 + 12005 = 23 ^ 3 := by norm_num
  rw [merit_lt_iff A B 162 12005 4 3 _ _ hAB hAB3 rfl rfl (two_le_rad (by norm_num) hp)
    (two_le_rad (by norm_num) pair3)] at h
  have h1 : (3550 * 23) ^ 3 ≤ rad (A * B * (A + B)) ^ 3 := Nat.pow_le_pow_left (L4 A B hp) 3
  have h2 : rad (162 * 12005 * (162 + 12005)) ^ 4 ≤ 4830 ^ 4 := Nat.pow_le_pow_left up3 4
  have h3 : (4830 : ℕ) ^ 4 ≤ (3550 * 23) ^ 3 := by norm_num
  exact absurd h (not_lt.2 (le_trans h2 (le_trans h3 h1)))

end A147642

theorem OMA.solution : type_of% @OMA.S_oeis_a147642.main := by
  ext C
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨x, hrec, rfl⟩, hle⟩
    have hx1 : 1 ≤ x := by
      unfold OMA.S_oeis_a147642.IsRecord at hrec
      exact hrec.1
    have hx5 : x ≤ 5 := by
      by_contra hc
      have h6 : 23 ^ 6 ≤ 23 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h7 : (23 : ℕ) ^ 6 = 148035889 := by norm_num
      rw [h7] at h6
      exact absurd (le_trans h6 hle) (by norm_num)
    interval_cases x
    · norm_num
    · norm_num
    · norm_num
    · exact absurd hrec A147642.not_rec4
    · norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨1, A147642.rec1, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨2, A147642.rec2, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨3, A147642.rec3, by norm_num⟩, by norm_num⟩
    · exact ⟨⟨5, A147642.rec5, by norm_num⟩, by norm_num⟩
