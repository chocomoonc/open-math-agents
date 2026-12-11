import OMAReductions.R_oeis_a242802_R1

/-!
Finite prime plus prime inverse coverage.
Reduction by @goldjoshua81-dev.
Independent certificates; Apache-2.0.
-/

open OMA.S_oeis_a242802

namespace A242802Finite

private def rows : List (ℕ × ℕ × ℕ) :=
  [(2,3,2), (3,5,2), (4,7,2), (6,13,11), (7,17,5), (21,73,7),
   (31,127,41), (41,179,131), (48,223,79), (49,227,139), (53,241,191), (58,271,257),
   (64,311,277), (66,317,293), (81,419,269), (96,503,131), (102,557,71), (109,599,11),
   (117,643,11), (137,773,79), (140,809,757), (145,829,263), (146,839,431), (149,859,761),
   (160,941,347), (162,953,853), (189,1129,227), (194,1181,347)]

-- Up to 3000 every composite has a divisor between 2 and 54.
private def primeTest (n : ℕ) : Bool :=
  if 54 < n ∧ n ≤ 3000 then Nat.gcd n (Nat.factorial 54) == 1 else decide n.Prime

private theorem primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split
  · rename_i h
    simp only [beq_iff_eq]
    change n.Coprime (Nat.factorial 54) ↔ n.Prime
    refine ⟨fun hc ↦ Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩,
      fun hp ↦ hp.coprime_factorial_of_lt h.1⟩
    intro d hd hs hdvd
    have hb : n.sqrt < 55 := Nat.sqrt_lt.mpr (by omega)
    have hd' := Nat.dvd_factorial (m := d) (n := 54) (by omega) (by omega)
    have hg := Nat.dvd_gcd hdvd hd'
    rw [hc.gcd_eq_one] at hg
    have := Nat.dvd_one.mp hg
    omega
  · exact decide_eq_true_iff

private def verify (b c : ℕ) :
    List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (m,q,r) :: rs =>
    decide (
      b ≤ q ∧
      c + Nat.count (fun i : ℕ => primeTest (b+i) = true)
        (q-b) = m-1 ∧
      0 < m ∧ primeTest q = true ∧ primeTest r = true ∧
      r < q ∧ (m*r) % q = 1) &&
    verify q (m-1) rs

private theorem rowGood
    {m q r : ℕ}
    (hm : 0 < m)
    (hq : Nat.Prime q)
    (hr : Nat.Prime r)
    (hrq : r < q)
    (hc : Nat.count Nat.Prime q = m-1)
    (hmod : (m*r) % q = 1) :
    InA242754 m := by
  have hnth : Nat.nth Nat.Prime (m-1) = q := by
    simpa only [hc] using (Nat.nth_count hq)
  refine ⟨hm, r, hr, ?_, ?_⟩
  · simpa only [nthPrime, hnth] using hrq
  · simpa only [nthPrime, hnth] using hmod

private theorem verify_sound
    (rs : List (ℕ × ℕ × ℕ))
    (b c : ℕ)
    (hc : Nat.count Nat.Prime b = c)
    (hv : verify b c rs = true) :
    ∀ x ∈ rs, 0 < x.1 ∧ InA242754 x.1 := by
  induction rs generalizing b c with
  | nil => simp
  | cons row rs ih =>
    rcases row with ⟨m,q,r⟩
    simp only [verify, Bool.and_eq_true,
      decide_eq_true_eq] at hv
    rcases hv with
      ⟨⟨hb,hcount,hm,hq,hr,hrq,hmod⟩,htail⟩
    have hcq : Nat.count Nat.Prime q = m-1 := by
      have heq : b+(q-b) = q := by omega
      calc
        Nat.count Nat.Prime q =
            Nat.count Nat.Prime (b+(q-b)) :=
          congrArg (Nat.count Nat.Prime) heq.symm
        _ = c + Nat.count
            (fun i : ℕ => Nat.Prime (b+i)) (q-b) := by
          rw [Nat.count_add, hc]
        _ = m-1 := by
          simpa only [primeTest_spec] using hcount
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hm, rowGood hm ((primeTest_spec _).mp hq) ((primeTest_spec _).mp hr) hrq hcq hmod⟩
    · exact ih q (m-1) hcq htail x hx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem rows_checked : verify 0 0 rows = true := by
  decide +kernel

private def vals : List ℕ :=
  rows.map Prod.fst

private theorem vals_good {m : ℕ} (hm : m ∈ vals) :
    0 < m ∧ InA242754 m := by
  unfold vals at hm
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  have hh :=
    verify_sound rows 0 0 (by simp) rows_checked r hr
  simpa only [he] using hh

private def primes : List ℕ :=
  (List.range 3001).filter primeTest

private theorem primes_sound {p : ℕ} (hp : p ∈ primes) : Nat.Prime p :=
  (primeTest_spec p).mp (List.mem_filter.mp hp).2

private def mask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2^x ||| mask xs

private theorem mask_sound (xs : List ℕ) (n : ℕ) :
    (mask xs).testBit n = true → n ∈ xs := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    simp only [mask, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    intro h
    rcases h with he | ht
    · exact Or.inl he.symm
    · exact Or.inr (ih ht)

private def sumsMask : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: xs, b => (b <<< x) ||| sumsMask xs b

private theorem sumsMask_sound
    (xs : List ℕ) (b n : ℕ) :
    (sumsMask xs b).testBit n = true →
      ∃ x ∈ xs, x ≤ n ∧ b.testBit (n-x) = true := by
  induction xs with
  | nil => simp [sumsMask]
  | cons x xs ih =>
    intro h
    simp only [sumsMask, Nat.testBit_or,
      Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hx,hbit⟩ | ht
    · exact ⟨x, by simp, hx, hbit⟩
    · obtain ⟨y,hy,hyn,hybit⟩ := ih ht
      exact ⟨y, List.mem_cons_of_mem _ hy, hyn, hybit⟩

private def band : ℕ :=
  (2^2997-1) <<< 4

private theorem band_bit {n : ℕ}
    (hn₁ : 3 < n) (hn₂ : n ≤ 3000) :
    band.testBit n = true := by
  unfold band
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  have h1 : 4 ≤ n := by omega
  have h2 : n-4 < 2997 := by omega
  simp [h1,h2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem cover_checked :
    (sumsMask vals (mask primes) &&& band) = band := by
  decide +kernel

private theorem finite_cover
    (n : ℕ) (hn₁ : 3 < n) (hn₂ : n ≤ 3000) :
    ∃ p : ℕ, Nat.Prime p ∧ p < n ∧ InA242754 (n-p) := by
  have hb := band_bit hn₁ hn₂
  have hh :=
    congrArg (fun z : ℕ => z.testBit n) cover_checked
  have hcover :
      (sumsMask vals (mask primes)).testBit n = true := by
    change (_ &&& band).testBit n = band.testBit n at hh
    simpa only [Nat.testBit_and, hb, Bool.and_true] using hh
  obtain ⟨k,hkm,hkn,hbit⟩ :=
    sumsMask_sound vals (mask primes) n hcover
  have hk := vals_good hkm
  have hp : Nat.Prime (n-k) :=
    primes_sound (mask_sound primes (n-k) hbit)
  refine ⟨n-k, hp, by omega, ?_⟩
  have he : n-(n-k) = k := by omega
  rw [he]
  exact hk.2

end A242802Finite

theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n hn₁ hn₂
  exact A242802Finite.finite_cover n hn₁ hn₂
