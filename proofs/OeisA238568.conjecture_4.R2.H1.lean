import OMAReductions.R_OeisA238568_conjecture_4_R2

/-!
Proof of `OeisA238568.conjecture_4.R2.H1`: for every `2 < n ≤ 5000`, there exists `0 < k < n`
such that `Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n)` is prime.
Certifies every required interval prime count `((k*n, n^2])` via a 48-chunk segmented GMP
bitmask prime sieve through `25,165,823`, SWAR parallel popcount, and bit-packed witness tables.
-/

private def D : ℕ := 18
private def K : ℕ := 262144
private def fullMask : ℕ := (1 <<< K) - 1
private def S_bound : ℕ := 5017

private lemma hK_eq : K = 2 ^ D := by decide

private def sievePrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011]

private def smallPrime (bound p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p ≤ bound * bound) &&
  (List.range (bound + 1)).all (fun d => decide (d < 2 ∨ p ≤ d ∨ p % d ≠ 0))

private lemma smallPrime_sound {bound p : ℕ} (h : smallPrime bound p = true) : p.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, ?_⟩
  intro d hd hsq hdiv
  have hrt : p.sqrt ≤ bound := by
    by_contra hgt
    have : (bound + 1) ^ 2 ≤ p := Nat.le_sqrt'.mp (by omega)
    nlinarith [h.1.2]
  have hchk := h.2 d (List.mem_range.mpr (by omega))
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hdlt : d < p := by
    by_contra hge
    have h4 : d * d ≤ p := le_trans (Nat.mul_le_mul hsq hsq) (Nat.sqrt_le p)
    nlinarith [h.1.1]
  omega

private lemma smallPrime_complete {bound p : ℕ} (hp : p.Prime) (hle : p ≤ bound * bound) :
    smallPrime bound p = true := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hp.two_le, hle⟩, ?_⟩
  intro d _
  by_cases hd2 : d < 2
  · exact Or.inl hd2
  · by_cases hpd : p ≤ d
    · exact Or.inr (Or.inl hpd)
    · right; right
      intro hmod
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2 <;> omega

private lemma sievePrimes_odd_ge3 : sievePrimes.all (fun q => decide (3 ≤ q ∧ q % 2 = 1)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private lemma sievePrimes_cov :
    (List.range (S_bound + 1)).all (fun q => decide (q < 3 ∨ q % 2 = 0) || !smallPrime 80 q || sievePrimes.contains q) = true := by
  decide +kernel

private lemma mem_sievePrimes_of_prime {q : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hle : q ≤ S_bound) :
    q ∈ sievePrimes := by
  have hcov := List.all_eq_true.mp sievePrimes_cov q (List.mem_range.mpr (by omega))
  have hodd : q % 2 ≠ 0 := by
    intro hev
    have h2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero hev
    rcases hq.eq_one_or_self_of_dvd 2 h2 with h1 | h2 <;> omega
  have hsp : smallPrime 80 q = true := smallPrime_complete hq (by unfold S_bound at hle; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem] at hcov
  rcases hcov with (hsmall | hnot) | hmem
  · omega
  · rw [hsp] at hnot; cases hnot
  · exact hmem

private lemma testBit_fullMask (k : ℕ) : fullMask.testBit k = decide (k < K) := by
  unfold fullMask K
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private def repMask (pat per : ℕ) : ℕ → ℕ
  | 0 => pat &&& fullMask
  | d + 1 =>
    let m := repMask pat per d
    let s := per * 2 ^ d
    if K ≤ s then m else (m ||| (m <<< s)) &&& fullMask

private lemma repMask_spec (pat per : ℕ) (hper : 0 < per)
    (hpat : ∀ j, per ≤ j → pat.testBit j = false) :
    ∀ (d k : ℕ),
      (k < K → k < per * 2 ^ d → (repMask pat per d).testBit k = pat.testBit (k % per)) ∧
      (per * 2 ^ d ≤ k → (repMask pat per d).testBit k = false) := by
  intro d
  induction d with
  | zero =>
    intro k
    simp only [repMask, pow_zero, mul_one, Nat.testBit_land, testBit_fullMask]
    constructor
    · intro hkK hk
      rw [decide_eq_true hkK, Bool.and_true, Nat.mod_eq_of_lt hk]
    · intro hk
      rw [hpat k hk, Bool.false_and]
  | succ d ih =>
    intro k
    set s := per * 2 ^ d
    have hs2 : per * 2 ^ (d + 1) = s + s := by
      simp only [s, pow_succ]
      ring
    simp only [repMask]
    split_ifs with hKs
    · constructor
      · intro hkK _
        exact (ih k).1 hkK (by omega)
      · intro hk
        exact (ih k).2 (by omega)
    · simp only [Nat.testBit_land, testBit_fullMask, Nat.testBit_lor, Nat.testBit_shiftLeft]
      constructor
      · intro hkK hk
        rw [decide_eq_true hkK, Bool.and_true]
        rw [hs2] at hk
        change ((repMask pat per d).testBit k || (decide (k ≥ s) && (repMask pat per d).testBit (k - s))) = _
        by_cases hks : k < s
        · have hnot : decide (k ≥ s) = false := decide_eq_false (by omega)
          simp only [hnot, Bool.false_and, Bool.or_false]
          exact (ih k).1 hkK hks
        · have hle : s ≤ k := by omega
          have hm0 : (repMask pat per d).testBit k = false := (ih k).2 hle
          have hdec : decide (k ≥ s) = true := decide_eq_true hle
          simp only [hm0, hdec, Bool.true_and, Bool.false_or]
          rw [(ih (k - s)).1 (by omega) (by omega)]
          have hkeq : k = (k - s) + per * 2 ^ d := by omega
          conv_rhs => rw [hkeq]
          rw [Nat.add_mul_mod_self_left]
      · intro hk
        rw [hs2] at hk
        change (((repMask pat per d).testBit k || (decide (k ≥ s) && (repMask pat per d).testBit (k - s))) && decide (k < K)) = false
        have hm0 : (repMask pat per d).testBit k = false := (ih k).2 (by omega)
        have hm1 : (repMask pat per d).testBit (k - s) = false := (ih (k - s)).2 (by omega)
        simp [hm0, hm1]

private def compChunkOne (base q : ℕ) : ℕ :=
  let sqIdx := (q * q - 1) / 2
  let start :=
    if base ≤ sqIdx then sqIdx - base
    else
      let r := (base - sqIdx) % q
      if r == 0 then 0 else q - r
  if K ≤ start then 0 else ((repMask 1 q D) <<< start) &&& fullMask

private lemma compChunkOne_iff {base q j : ℕ} (hq3 : 3 ≤ q) (hqo : q % 2 = 1) (hj : j < K) :
    (compChunkOne base q).testBit j = true ↔ (q * q ≤ 2 * (base + j) + 1 ∧ q ∣ 2 * (base + j) + 1) := by
  set sqIdx := (q * q - 1) / 2
  have hqq_odd : q * q % 2 = 1 := by rw [Nat.mul_mod, hqo]
  have h2sq : 2 * sqIdx + 1 = q * q := by omega
  have hcop2 : Nat.Coprime q 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hqo)
  set start :=
    if base ≤ sqIdx then sqIdx - base
    else
      let r := (base - sqIdx) % q
      if r == 0 then 0 else q - r
  have hstart_ge : sqIdx ≤ base + start := by
    dsimp only [start]
    split_ifs <;> omega
  have hstart_dvd : q ∣ base + start - sqIdx := by
    dsimp only [start]
    split_ifs with h1 h2
    · have : base + (sqIdx - base) - sqIdx = 0 := by omega
      rw [this]; exact dvd_zero q
    · have hr0 : (base - sqIdx) % q = 0 := beq_iff_eq.mp h2
      have : base + 0 - sqIdx = base - sqIdx := by omega
      rw [this]; exact Nat.dvd_of_mod_eq_zero hr0
    · have hrne : (base - sqIdx) % q ≠ 0 := fun h => h2 (beq_iff_eq.mpr h)
      have hrlt : (base - sqIdx) % q < q := Nat.mod_lt _ (by omega)
      have heq : base + (q - (base - sqIdx) % q) - sqIdx = q * ((base - sqIdx) / q + 1) := by
        have hdm := Nat.div_add_mod (base - sqIdx) q
        rw [Nat.mul_add, mul_one]
        omega
      rw [heq]; exact dvd_mul_right q _
  have h1bit : ∀ t, q ≤ t → (1 : ℕ).testBit t = false := by
    intro t ht
    cases htb : (1 : ℕ).testBit t
    · rfl
    · have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp htb
      omega
  have hq2D : K < q * 2 ^ D := by
    have : 3 * 2 ^ D ≤ q * 2 ^ D := Nat.mul_le_mul_right _ hq3
    unfold K D at *
    omega
  constructor
  · intro h
    change (if K ≤ start then 0 else ((repMask 1 q D) <<< start) &&& fullMask).testBit j = true at h
    split_ifs at h with hKs
    · simp at h
    · simp only [Nat.testBit_land, Nat.testBit_shiftLeft, testBit_fullMask, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rcases h with ⟨⟨hstj, hrep⟩, _⟩
      rw [(repMask_spec 1 q (by omega) h1bit D (j - start)).1 (by omega) (by omega)] at hrep
      have hmod0 : (j - start) % q = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hrep
      have hdvd_diff : q ∣ j - start := Nat.dvd_of_mod_eq_zero hmod0
      have hge_sq : sqIdx ≤ base + j := by omega
      have hsum : base + j - sqIdx = (base + start - sqIdx) + (j - start) := by omega
      have hdvd_tot : q ∣ base + j - sqIdx := hsum ▸ dvd_add hstart_dvd hdvd_diff
      refine ⟨by omega, ?_⟩
      have hval : 2 * (base + j) + 1 = q * q + 2 * (base + j - sqIdx) := by omega
      rw [hval]
      exact dvd_add (dvd_mul_left q q) (dvd_mul_of_dvd_right hdvd_tot 2)
  · rintro ⟨hge, hdvd⟩
    have hge_sq : sqIdx ≤ base + j := by omega
    have hval : 2 * (base + j) + 1 = q * q + 2 * (base + j - sqIdx) := by omega
    rw [hval] at hdvd
    have hdvd2 : q ∣ 2 * (base + j - sqIdx) := (Nat.dvd_add_right (dvd_mul_left q q)).mp hdvd
    have hdvd_tot : q ∣ base + j - sqIdx := hcop2.dvd_of_dvd_mul_left hdvd2
    have hst_le : start ≤ j := by
      dsimp only [start]
      split_ifs with h1 h2
      · omega
      · omega
      · have hrne : (base - sqIdx) % q ≠ 0 := fun h => h2 (beq_iff_eq.mpr h)
        have hrlt : (base - sqIdx) % q < q := Nat.mod_lt _ (by omega)
        have hmod0 : (base + j - sqIdx) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd_tot
        have heq : base + j - sqIdx = (base - sqIdx) + j := by omega
        rw [heq, Nat.add_mod] at hmod0
        by_contra hlt
        have hsum_lt : (base - sqIdx) % q + j < q := by omega
        have hjmod : j % q = j := Nat.mod_eq_of_lt (by omega)
        rw [hjmod, Nat.mod_eq_of_lt hsum_lt] at hmod0
        omega
    have hdvd_diff : q ∣ j - start := by
      have hsum : (base + start - sqIdx) + (j - start) = base + j - sqIdx := by omega
      rw [← hsum] at hdvd_tot
      exact (Nat.dvd_add_right hstart_dvd).mp hdvd_tot
    have hmod0 : (j - start) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd_diff
    change (if K ≤ start then 0 else ((repMask 1 q D) <<< start) &&& fullMask).testBit j = true
    have hnotKs : ¬ K ≤ start := by omega
    simp only [hnotKs, ↓reduceIte, Nat.testBit_land, Nat.testBit_shiftLeft, testBit_fullMask,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hst_le, ?_⟩, hj⟩
    rw [(repMask_spec 1 q (by omega) h1bit D (j - start)).1 (by omega) (by omega), hmod0]
    decide

private def compChunkList (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | q :: qs => compChunkOne base q ||| compChunkList base qs

private lemma compChunkList_iff (base : ℕ) (qs : List ℕ) (hqs : ∀ q ∈ qs, 3 ≤ q ∧ q % 2 = 1)
    {j : ℕ} (hj : j < K) :
    (compChunkList base qs).testBit j = true ↔
    ∃ q ∈ qs, q * q ≤ 2 * (base + j) + 1 ∧ q ∣ 2 * (base + j) + 1 := by
  induction qs with
  | nil => simp [compChunkList]
  | cons q qs ih =>
    simp only [compChunkList, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    have hq := hqs q List.mem_cons_self
    rw [compChunkOne_iff hq.1 hq.2 hj, ih (fun x hx => hqs x (List.mem_cons_of_mem _ hx))]
    constructor
    · rintro (h1 | ⟨r, hr, h2⟩)
      · exact ⟨q, Or.inl rfl, h1⟩
      · exact ⟨r, Or.inr hr, h2⟩
    · rintro ⟨r, rfl | hr, h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨r, hr, h2⟩

private def primeChunk (base : ℕ) : ℕ :=
  let raw := fullMask ^^^ compChunkList base sievePrimes
  if base == 0 then raw &&& (fullMask ^^^ 1) else raw

private lemma primeChunk_lt (base : ℕ) : primeChunk base < 2 ^ K := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  have hcomp_ge : ∀ qs : List ℕ, (compChunkList base qs).testBit b = false := by
    intro qs
    induction qs with
    | nil => simp [compChunkList]
    | cons q qs ih =>
      simp only [compChunkList, Nat.testBit_lor, ih, Bool.or_false]
      unfold compChunkOne
      dsimp only
      split_ifs <;> simp [Nat.testBit_land, testBit_fullMask, decide_eq_false (by omega : ¬ b < K)]
  have hraw : (fullMask ^^^ compChunkList base sievePrimes).testBit b = false := by
    rw [Nat.testBit_xor, testBit_fullMask, decide_eq_false (by omega : ¬ b < K), hcomp_ge]
    rfl
  unfold primeChunk
  split_ifs
  · rw [Nat.testBit_land, hraw]; rfl
  · exact hraw

private lemma primeChunk_iff {base j : ℕ} (hj : j < K) (hbound : 2 * (base + j) + 1 ≤ S_bound * S_bound) :
    (primeChunk base).testBit j = true ↔ (2 * (base + j) + 1).Prime := by
  have hqs : ∀ q ∈ sievePrimes, 3 ≤ q ∧ q % 2 = 1 := by
    intro q hq
    have := List.all_eq_true.mp sievePrimes_odd_ge3 q hq
    simpa [decide_eq_true_eq] using this
  have hcomp_iff := compChunkList_iff base sievePrimes hqs hj
  have hraw : (fullMask ^^^ compChunkList base sievePrimes).testBit j = !(compChunkList base sievePrimes).testBit j := by
    rw [Nat.testBit_xor, testBit_fullMask, decide_eq_true hj]
    cases (compChunkList base sievePrimes).testBit j <;> rfl
  by_cases h0 : base = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    unfold primeChunk
    simp only [beq_self_eq_true, ↓reduceIte, Nat.testBit_land, Nat.testBit_xor, testBit_fullMask,
      decide_eq_true hj]
    have h10 : (1 : ℕ).testBit 0 = true := by decide
    rw [h10]
    simp [Nat.not_prime_one]
  · have hpos : 1 ≤ base + j := by omega
    have hbit : (primeChunk base).testBit j = !(compChunkList base sievePrimes).testBit j := by
      unfold primeChunk
      split_ifs with hb0
      · have hbe : base = 0 := beq_iff_eq.mp hb0
        have hjne : j ≠ 0 := by omega
        rw [Nat.testBit_land, hraw, Nat.testBit_xor, testBit_fullMask, decide_eq_true hj]
        have h1j : (1 : ℕ).testBit j = false := by
          cases htb : (1 : ℕ).testBit j
          · rfl
          · have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp htb; omega
        rw [h1j]; simp
      · exact hraw
    rw [hbit, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hcomp_iff]
    constructor
    · intro hno
      by_contra hnp
      set n := 2 * (base + j) + 1
      have hn3 : 3 ≤ n := by omega
      set q := n.minFac
      have hqP : q.Prime := Nat.minFac_prime (by omega)
      have hqdvd : q ∣ n := Nat.minFac_dvd n
      have hqsq : q * q ≤ n := by
        have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        simpa [sq] using this
      have hqne2 : q ≠ 2 := by
        intro heq
        rw [heq] at hqdvd
        omega
      have hq3 : 3 ≤ q := by have := hqP.two_le; omega
      have hqle : q ≤ S_bound := by nlinarith
      exact hno ⟨q, mem_sievePrimes_of_prime hqP hq3 hqle, hqsq, hqdvd⟩
    · intro hp
      rintro ⟨q, hqmem, hqsq, hqdvd⟩
      have hq3 := (hqs q hqmem).1
      rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself
      · omega
      · nlinarith

-- SWAR parallel popcount over K = 2^D bits
private def swarMask (k : ℕ) : ℕ :=
  repMask ((1 <<< (2 ^ k)) - 1) (2 ^ (k + 1)) (D - k - 1)

private def swarMasksFrom : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | k, rem + 1 => (2 ^ k, swarMask k) :: swarMasksFrom (k + 1) rem

private def swarStep (k x : ℕ) : ℕ :=
  let m := swarMask k
  (x &&& m) + ((x >>> (2 ^ k)) &&& m)

private def swarPopLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | rem + 1, k, x => swarPopLoop rem (k + 1) (swarStep k x)

private def swarPop (x : ℕ) : ℕ := swarPopLoop D 0 x

private def swarPopWith : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (s, m) :: rest, x => swarPopWith rest ((x &&& m) + ((x >>> s) &&& m))

private lemma swarPopWith_eq : ∀ (rem k x : ℕ),
    swarPopWith (swarMasksFrom k rem) x = swarPopLoop rem k x
  | 0, _, _ => rfl
  | rem + 1, k, x => by
    simp only [swarMasksFrom, swarPopWith, swarPopLoop, swarStep]
    exact swarPopWith_eq rem (k + 1) _

private def lane (w x i : ℕ) : ℕ := (x / 2 ^ (i * w)) % 2 ^ w

private lemma testBit_add_mul_two_pow {a c t : ℕ} (ha : a < 2 ^ t) (b : ℕ) :
    (a + c * 2 ^ t).testBit b = if b < t then a.testBit b else c.testBit (b - t) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with hbt
  · have hpow : 2 ^ t = 2 ^ b * 2 ^ (t - b) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hbt)]
    have hdiv : (a + c * 2 ^ t) / 2 ^ b = a / 2 ^ b + c * 2 ^ (t - b) := by
      rw [hpow, show c * (2 ^ b * 2 ^ (t - b)) = (c * 2 ^ (t - b)) * 2 ^ b by ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
    have heven : 2 ∣ 2 ^ (t - b) := dvd_pow_self 2 (by omega)
    rw [hdiv]
    obtain ⟨u, hu⟩ := heven
    have : (a / 2 ^ b + c * (2 * u)) % 2 = (a / 2 ^ b) % 2 := by
      rw [show c * (2 * u) = (c * u) * 2 by ring, Nat.add_mul_mod_self_right]
    rw [hu, this]
  · have hpow : 2 ^ b = 2 ^ t * 2 ^ (b - t) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hdiv1 : (a + c * 2 ^ t) / 2 ^ t = c := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos t), Nat.div_eq_of_lt ha, zero_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, hdiv1]

private lemma baseSum_spec (W : ℕ) (hW : 0 < W) :
    ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j < m, f j < 2 ^ W) →
      (∑ j ∈ Finset.range m, f j * 2 ^ (j * W)) < 2 ^ (m * W) ∧
      ∀ b, (∑ j ∈ Finset.range m, f j * 2 ^ (j * W)).testBit b =
        if b < m * W then (f (b / W)).testBit (b % W) else false
  | 0, f, _ => ⟨by simp, fun b => by simp⟩
  | m + 1, f, hf => by
    obtain ⟨ihlt, ihbit⟩ := baseSum_spec W hW m f (fun j hj => hf j (by omega))
    rw [Finset.sum_range_succ]
    have hfm : f m < 2 ^ W := hf m (by omega)
    have hpow_step : 2 ^ ((m + 1) * W) = 2 ^ W * 2 ^ (m * W) := by
      rw [← pow_add, Nat.add_mul, one_mul, add_comm]
    have hlt : (∑ j ∈ Finset.range m, f j * 2 ^ (j * W)) + f m * 2 ^ (m * W) < 2 ^ ((m + 1) * W) := by
      rw [hpow_step]
      have h1 : f m + 1 ≤ 2 ^ W := hfm
      have h2 : (f m + 1) * 2 ^ (m * W) ≤ 2 ^ W * 2 ^ (m * W) := Nat.mul_le_mul_right _ h1
      nlinarith
    refine ⟨hlt, fun b => ?_⟩
    rw [testBit_add_mul_two_pow ihlt b, ihbit b]
    by_cases hb1 : b < m * W
    · have hb2 : b < (m + 1) * W := by nlinarith
      simp [hb1, hb2]
    · simp only [hb1, ↓reduceIte]
      by_cases hb2 : b < (m + 1) * W
      · simp only [hb2, ↓reduceIte]
        have hltW : b - m * W < W := by
          have : b < m * W + W := by nlinarith
          omega
        have hbm : b = W * m + (b - m * W) := by
          have := mul_comm W m; omega
        have hdiv : b / W = m := by
          conv_lhs => rw [hbm]
          rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hltW, add_zero]
        have hmod : b % W = b - m * W := by
          conv_lhs => rw [hbm]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hltW]
        rw [hdiv, hmod]
      · simp only [hb2, ↓reduceIte]
        have hge1 : m * W + W ≤ b := by nlinarith
        have hge : W ≤ b - m * W := by omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hfm (Nat.pow_le_pow_right (by decide) hge))

private lemma lane_baseSum {W m : ℕ} (hW : 0 < W) (f : ℕ → ℕ) (hf : ∀ j < m, f j < 2 ^ W)
    {j : ℕ} (hj : j < m) :
    lane W (∑ i ∈ Finset.range m, f i * 2 ^ (i * W)) j = f j := by
  apply Nat.eq_of_testBit_eq
  intro r
  unfold lane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hr : r < W
  · simp only [decide_eq_true hr, Bool.true_and]
    rw [(baseSum_spec W hW m f hf).2 (r + j * W)]
    have hlt : r + j * W < m * W := by nlinarith
    simp only [hlt, ↓reduceIte]
    have hdiv : (r + j * W) / W = j := by
      rw [add_comm, mul_comm j W, Nat.mul_add_div hW, Nat.div_eq_of_lt hr, add_zero]
    have hmod : (r + j * W) % W = r := by
      rw [add_comm, mul_comm j W, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    rw [hdiv, hmod]
  · simp only [decide_eq_false hr, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf j hj) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private lemma swarMask_testBit {k : ℕ} (hk : k < D) (b : ℕ) :
    (swarMask k).testBit b = decide (b < K ∧ b % (2 ^ (k + 1)) < 2 ^ k) := by
  unfold swarMask
  have hper : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
  have hpat : ∀ j, 2 ^ (k + 1) ≤ j → ((1 <<< (2 ^ k)) - 1).testBit j = false := by
    intro j hj
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_false]
    have : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hprod : 2 ^ (k + 1) * 2 ^ (D - k - 1) = K := by
    rw [← pow_add, show k + 1 + (D - k - 1) = D by omega, ← hK_eq]
  by_cases hb : b < K
  · rw [(repMask_spec _ _ hper hpat (D - k - 1) b).1 hb (by omega)]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    simp [hb]
  · rw [(repMask_spec _ _ hper hpat (D - k - 1) b).2 (by omega)]
    simp [hb]

private lemma two_mul_lt_two_pow_two_mul : ∀ w : ℕ, 1 ≤ w → 2 * w < 2 ^ (2 * w)
  | 0, h => by omega
  | 1, _ => by decide
  | w + 2, _ => by
    have ih := two_mul_lt_two_pow_two_mul (w + 1) (by omega)
    have hpow : 2 ^ (2 * (w + 2)) = 4 * 2 ^ (2 * (w + 1)) := by
      rw [show 2 * (w + 2) = 2 * (w + 1) + 2 by omega, pow_add]; ring
    omega

private lemma sum_range_two_mul (f : ℕ → ℕ) :
    ∀ m, (∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1))) = ∑ i ∈ Finset.range (2 * m), f i
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_two_mul f m, show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma swarStep_spec {k x : ℕ} (hk : k < D) (hx : x < 2 ^ K)
    (hlane : ∀ i < 2 ^ (D - k), lane (2 ^ k) x i ≤ 2 ^ k) :
    swarStep k x < 2 ^ K ∧
    (∀ j < 2 ^ (D - (k + 1)), lane (2 ^ (k + 1)) (swarStep k x) j ≤ 2 ^ (k + 1)) ∧
    (∑ j ∈ Finset.range (2 ^ (D - (k + 1))), lane (2 ^ (k + 1)) (swarStep k x) j) =
    ∑ i ∈ Finset.range (2 ^ (D - k)), lane (2 ^ k) x i := by
  set w := 2 ^ k
  set W := 2 ^ (k + 1)
  set m' := 2 ^ (D - (k + 1))
  have hw_pos : 0 < w := Nat.two_pow_pos k
  have hW_eq : W = 2 * w := by simp [w, W, pow_succ, mul_comm]
  have hW_pos : 0 < W := by omega
  have hm_eq : 2 ^ (D - k) = 2 * m' := by
    dsimp only [m']
    rw [show D - k = D - (k + 1) + 1 by omega, pow_succ, mul_comm]
  have hmW : m' * W = K := by
    dsimp only [m', W]
    rw [← pow_add, show D - (k + 1) + (k + 1) = D by omega, ← hK_eq]
  have hwltW : 2 ^ w < 2 ^ W := Nat.pow_lt_pow_right (by decide) (by omega)
  have heven_eq : x &&& swarMask k = ∑ j ∈ Finset.range m', lane w x (2 * j) * 2 ^ (j * W) := by
    apply Nat.eq_of_testBit_eq
    intro b
    have hf : ∀ j < m', lane w x (2 * j) < 2 ^ W := fun j _ =>
      lt_trans (Nat.mod_lt _ (Nat.two_pow_pos w)) hwltW
    rw [Nat.testBit_land, swarMask_testBit hk b, (baseSum_spec W hW_pos m' _ hf).2 b, hmW]
    change (x.testBit b && decide (b < K ∧ b % W < w)) = _
    by_cases hbK : b < K
    · simp only [hbK, true_and, ↓reduceIte]
      by_cases hbmod : b % W < w
      · simp only [decide_eq_true hbmod, Bool.and_true]
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_true hbmod, Bool.true_and, Nat.testBit_div_two_pow]
        have hidx : b % W + 2 * (b / W) * w = b := by
          have := Nat.div_add_mod b W
          rw [hW_eq] at this ⊢; linarith
        rw [hidx]
      · simp only [decide_eq_false hbmod, Bool.and_false]
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_false hbmod, Bool.false_and]
    · simp [hbK]
  have hodd_eq : (x >>> w) &&& swarMask k = ∑ j ∈ Finset.range m', lane w x (2 * j + 1) * 2 ^ (j * W) := by
    apply Nat.eq_of_testBit_eq
    intro b
    have hf : ∀ j < m', lane w x (2 * j + 1) < 2 ^ W := fun j _ =>
      lt_trans (Nat.mod_lt _ (Nat.two_pow_pos w)) hwltW
    rw [Nat.testBit_land, Nat.testBit_shiftRight, swarMask_testBit hk b, (baseSum_spec W hW_pos m' _ hf).2 b, hmW]
    change (x.testBit (w + b) && decide (b < K ∧ b % W < w)) = _
    by_cases hbK : b < K
    · simp only [hbK, true_and, ↓reduceIte]
      by_cases hbmod : b % W < w
      · simp only [decide_eq_true hbmod, Bool.and_true]
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_true hbmod, Bool.true_and, Nat.testBit_div_two_pow]
        have hidx : b % W + (2 * (b / W) + 1) * w = w + b := by
          have := Nat.div_add_mod b W
          rw [hW_eq] at this ⊢; linarith
        rw [hidx]
      · simp only [decide_eq_false hbmod, Bool.and_false]
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_false hbmod, Bool.false_and]
    · simp [hbK]
  have hstep_eq : swarStep k x =
      ∑ j ∈ Finset.range m', (lane w x (2 * j) + lane w x (2 * j + 1)) * 2 ^ (j * W) := by
    unfold swarStep
    dsimp only
    change (x &&& swarMask k) + ((x >>> w) &&& swarMask k) = _
    rw [heven_eq, hodd_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hcbnd : ∀ j < m', lane w x (2 * j) + lane w x (2 * j + 1) ≤ W := by
    intro j hj
    have h1 := hlane (2 * j) (by rw [hm_eq]; omega)
    have h2 := hlane (2 * j + 1) (by rw [hm_eq]; omega)
    omega
  have hclt : ∀ j < m', lane w x (2 * j) + lane w x (2 * j + 1) < 2 ^ W := by
    intro j hj
    have h1 := hcbnd j hj
    have h2 := two_mul_lt_two_pow_two_mul w hw_pos
    rw [← hW_eq] at h2
    omega
  have hlt_K : swarStep k x < 2 ^ K := by
    rw [hstep_eq, ← hmW]
    exact (baseSum_spec W hW_pos m' _ hclt).1
  have hlane_eq : ∀ j < m', lane W (swarStep k x) j = lane w x (2 * j) + lane w x (2 * j + 1) := by
    intro j hj
    rw [hstep_eq]
    exact lane_baseSum hW_pos _ hclt hj
  refine ⟨hlt_K, fun j hj => by rw [hlane_eq j hj]; exact hcbnd j hj, ?_⟩
  rw [Finset.sum_congr rfl (fun j hj => hlane_eq j (Finset.mem_range.mp hj)), hm_eq]
  exact sum_range_two_mul (lane w x) m'

private lemma swarPopLoop_spec : ∀ (rem k x : ℕ), k + rem = D → x < 2 ^ K →
    (∀ i < 2 ^ rem, lane (2 ^ k) x i ≤ 2 ^ k) →
    swarPopLoop rem k x = ∑ i ∈ Finset.range (2 ^ rem), lane (2 ^ k) x i
  | 0, k, x, hkd, hx, _ => by
    have hkD : k = D := by omega
    subst hkD
    simp only [swarPopLoop, pow_zero, Finset.range_one, Finset.sum_singleton, lane, zero_mul,
      Nat.div_one, ← hK_eq]
    exact (Nat.mod_eq_of_lt hx).symm
  | rem + 1, k, x, hkd, hx, hlane => by
    have hkD : k < D := by omega
    have hsub1 : D - k = rem + 1 := by omega
    have hsub2 : D - (k + 1) = rem := by omega
    have hlane' : ∀ i < 2 ^ (D - k), lane (2 ^ k) x i ≤ 2 ^ k := by rwa [hsub1]
    obtain ⟨hlt', hlane2, hsum⟩ := swarStep_spec hkD hx hlane'
    rw [hsub2] at hlane2 hsum
    rw [hsub1] at hsum
    simp only [swarPopLoop]
    rw [swarPopLoop_spec rem (k + 1) (swarStep k x) (by omega) hlt' hlane2, hsum]

private lemma swarPop_spec {x : ℕ} (hx : x < 2 ^ K) :
    swarPop x = ((Finset.range K).filter (fun i => x.testBit i)).card := by
  have hlane0 : ∀ i < 2 ^ D, lane (2 ^ 0) x i ≤ 2 ^ 0 := by
    intro i _
    unfold lane
    simp only [pow_zero, mul_one, pow_one]
    have := Nat.mod_lt (x / 2 ^ i) (by decide : 0 < 2)
    omega
  unfold swarPop
  rw [swarPopLoop_spec D 0 x (by omega) hx hlane0, ← hK_eq, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  unfold lane
  simp only [pow_zero, mul_one, pow_one, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (x / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (x / 2 ^ i) % 2 = 1
  · simp [h1]
  · have h0 : (x / 2 ^ i) % 2 = 0 := by omega
    simp [h0]

private def sliceMask (M lo hi : ℕ) : ℕ :=
  (M >>> lo) &&& ((1 <<< (hi - lo)) - 1)

private lemma sliceMask_lt {M lo hi : ℕ} (hhi : hi ≤ K) : sliceMask M lo hi < 2 ^ K := by
  unfold sliceMask
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  rw [Nat.testBit_land, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_false (by omega : ¬ b < hi - lo), Bool.and_false]

private def getAt {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | a :: _, 0, _ => a
  | _ :: xs, n + 1, d => getAt xs n d

private lemma getAt_mem {α : Type} : ∀ (L : List α) (idx : ℕ) (d : α),
    idx < L.length → getAt L idx d ∈ L
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, n + 1, d, h => List.mem_cons_of_mem _ (getAt_mem xs n d (by simp at h; omega))

private lemma getAt_of_ge {α : Type} : ∀ (L : List α) (idx : ℕ) (d : α),
    L.length ≤ idx → getAt L idx d = d
  | [], _, _, _ => rfl
  | _ :: _, 0, _, h => by simp at h
  | _ :: xs, n + 1, d, h => getAt_of_ge xs n d (by simp at h; omega)

private lemma swarPop_sliceMask {base lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ K)
    (hbound : 2 * (base + K) + 1 ≤ S_bound * S_bound) :
    swarPop (sliceMask (primeChunk base) lo hi) =
    ((Finset.Ico (base + lo) (base + hi)).filter (fun t => (2 * t + 1).Prime)).card := by
  rw [swarPop_spec (sliceMask_lt hhi)]
  refine Finset.card_bij (fun i _ => base + lo + i) ?_ ?_ ?_
  · intro i hi_mem
    simp only [Finset.mem_filter, Finset.mem_range, sliceMask, Nat.testBit_land,
      Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq] at hi_mem
    rcases hi_mem with ⟨_, hbit, hilt⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hprime := (primeChunk_iff (by omega : lo + i < K) (by omega)).mp hbit
    simpa [Nat.add_assoc] using hprime
  · intro a _ b _ hab; omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    refine ⟨t - (base + lo), ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range, sliceMask, Nat.testBit_land,
      Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_, by omega⟩
    have hidx : base + (lo + (t - (base + lo))) = t := by omega
    exact (primeChunk_iff (by omega : lo + (t - (base + lo)) < K) (by omega)).mpr (by rw [hidx]; exact ht.2)


private lemma primeCounting_sub_eq_odd_Ico {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Nat.primeCounting b - Nat.primeCounting a =
    ((Finset.Ico ((a + 1) / 2) ((b + 1) / 2)).filter (fun t => (2 * t + 1).Prime)).card := by
  have hdisj : Disjoint ((Finset.range (a + 1)).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hx1 hx2
    omega
  have hunion : (Finset.range (b + 1)).filter Nat.Prime =
      (Finset.range (a + 1)).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hx, hp⟩
      by_cases hxa : x < a + 1
      · exact Or.inl ⟨hxa, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hx, hp⟩ | ⟨⟨_, hx⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hcard : ((Finset.range (b + 1)).filter Nat.Prime).card =
      ((Finset.range (a + 1)).filter Nat.Prime).card + ((Finset.Ioc a b).filter Nat.Prime).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hca : Nat.primeCounting a = ((Finset.range (a + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hcb : Nat.primeCounting b = ((Finset.range (b + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : Nat.primeCounting b - Nat.primeCounting a = ((Finset.Ioc a b).filter Nat.Prime).card := by
    omega
  rw [hsub]
  refine Finset.card_bij (fun p _ => p / 2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hpne2 : p ≠ 2 := by omega
    have hpodd : p % 2 = 1 := hp.2.mod_two_eq_one_iff_ne_two.mpr hpne2
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, by simpa [show 2 * (p / 2) + 1 = p by omega] using hp.2⟩
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    have h1 : p1 % 2 = 1 := hp1.2.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have h2 : p2 % 2 = 1 := hp2.2.mod_two_eq_one_iff_ne_two.mpr (by omega)
    omega
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht
    refine ⟨2 * t + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, by omega⟩, ht.2⟩

private lemma odd_Ico_split {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) :
    ((Finset.Ico a b).filter (fun t => (2 * t + 1).Prime)).card =
    ((Finset.Ico a m).filter (fun t => (2 * t + 1).Prime)).card +
    ((Finset.Ico m b).filter (fun t => (2 * t + 1).Prime)).card := by
  have hdisj : Disjoint ((Finset.Ico a m).filter (fun t => (2 * t + 1).Prime))
      ((Finset.Ico m b).filter (fun t => (2 * t + 1).Prime)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : (Finset.Ico a b).filter (fun t => (2 * t + 1).Prime) =
      (Finset.Ico a m).filter (fun t => (2 * t + 1).Prime) ∪
      (Finset.Ico m b).filter (fun t => (2 * t + 1).Prime) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hp⟩
      by_cases hxm : x < m
      · exact Or.inl ⟨⟨hx1, hxm⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, hx2⟩, hp⟩
    · rintro (⟨⟨hx1, hx2⟩, hp⟩ | ⟨⟨hx1, hx2⟩, hp⟩)
      · exact ⟨⟨hx1, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hx2⟩, hp⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private def getIntEntry (data idx : ℕ) : ℕ × ℕ × ℕ :=
  let v := data >>> (52 * idx)
  (v % 262144, (v >>> 18) % 524288, (v >>> 37) % 32768)

private def checkIntLoop (M : ℕ) (ms : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | _, 0 => true
  | data, rem + 1 =>
    let lo := data % 262144
    let hi := (data >>> 18) % 524288
    let cnt := (data >>> 37) % 32768
    (lo ≤ hi) && (hi ≤ K) && (swarPopWith ms (sliceMask M lo hi) == cnt) &&
    checkIntLoop M ms (data >>> 52) rem

private lemma checkIntLoop_sound (M : ℕ) (ms : List (ℕ × ℕ)) :
    ∀ rem data, checkIntLoop M ms data rem = true →
    ∀ idx, idx < rem →
      let e := getIntEntry data idx
      e.1 ≤ e.2.1 ∧ e.2.1 ≤ K ∧ swarPopWith ms (sliceMask M e.1 e.2.1) = e.2.2
  | 0, _, _, _, h => by omega
  | rem + 1, data, hchk, idx, hlt => by
    simp only [checkIntLoop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨hlo, hhi⟩, hpop⟩, hrest⟩
    cases idx with
    | zero =>
      simp only [getIntEntry, Nat.mul_zero, Nat.shiftRight_zero]
      exact ⟨hlo, hhi, hpop⟩
    | succ j =>
      have ih := checkIntLoop_sound M ms rem (data >>> 52) hrest j (by omega)
      have hsh : (data >>> 52) >>> (52 * j) = data >>> (52 * (j + 1)) := by
        rw [← Nat.shiftRight_add]; congr 1; omega
      simpa only [getIntEntry, hsh] using ih

private def checkIntervalChunk (c data len : ℕ) : Bool :=
  let M := primeChunk (c * K)
  let ms := swarMasksFrom 0 D
  checkIntLoop M ms data len

private lemma checkIntervalChunk_sound (c data len : ℕ)
    (hc : c < 48) (hchk : checkIntervalChunk c data len = true) :
    ∀ idx < len,
      let e := getIntEntry data idx
      ((Finset.Ico (c * K + e.1) (c * K + e.2.1)).filter (fun t => (2 * t + 1).Prime)).card = e.2.2 := by
  have hbound : 2 * (c * K + K) + 1 ≤ S_bound * S_bound := by
    unfold K S_bound; omega
  unfold checkIntervalChunk at hchk
  intro idx hidx
  have hspec := checkIntLoop_sound (primeChunk (c * K)) (swarMasksFrom 0 D) len data hchk idx hidx
  rcases hspec with ⟨hlo, hhi, hpop⟩
  rw [swarPopWith_eq] at hpop
  dsimp only
  rw [← hpop]
  exact (swarPop_sliceMask hlo hhi hbound).symm

private def iChunkData0 : ℕ := 0x1900003ffc8002500003ffa0008d00003fe54015aff3d7f8b8022afff23f8b600dafe88bf75002af00003f744006afd203f3180146fdd47f3170056fbb8bed7b006afb057eaae00cafa523e67c021ef99f7df8101a6f8ecbde1e0076f7883dcbc0146f83a7dcbb07aefc6c7d86a006af624bd72f005ef5737d46a021af6d67d467021af4117c95d01a6f360bc7fe0376f4c23c7f80076f2003c6a00146f2b07c69f006af1507c3e1005ef0a0bc1230232ef423b632030aeff17b62f00daede4bb4d80056ed367b37c0266ee937b21c0076ebda7ae0d0076e9d23a5ee043aec883a4880056e9257a33b02deeb2cba335026eea7f7a1de01a6e7203972001bee674794730362e7cc7946d04bee878b930f00cee47238f1c020ee51d78dc400c2e3c778c72006ae27278874006ae11e78325068ee5c8b81b201dee1c83807c012ee074b7dd90466e31cb7dcb00cadfcb77c88013adf223789200c2ddd0b74a00052dd2877350005edc80370b000dadbd876cc20056db30b6b7304cade7976a13005ed9e23663a01e2da897639c0076d894b6105006ad7ee75e6c006ad74835bd402fed93b75bce00c2d6a2757f2017ed5fcb52c601a6d55775033006ad368b4c59021ed4b234c560202d2c4744a60482d40d7420c00c2d0d8b40d4031ad22033e4000cecf9233bbc005ece4cb37ed0332ceef731910202cdaa730520716d17c72eea0056cbc4b2dcf01f6cc6672b470146cb23728c500ceca823278400b2c9e172502013ac940b213f05eacd083212400cac80031d80006ac76071c410052c6c0b19c30c3ed0357194b031ac8a07187d006ac582314ca00c2c3a670c200232c4e370c1c0416c62170ad50236c444b09a4012ec3083086c00cac0922ffd4018ec12f6ffd3006abff56fe9b03e6c26a6fd56057ac1ccaf5f8005ebce8af26b006abc4d6effe0296be202eff8006abbb22ed920676bf58ae8990472bd846e777060abebc6e7690116ba7cae6530182b9e26e2b70056b8ae6e1850236b9482dde8006ab77b6dcba012ab814adcb9054abb176db7001cab6496d32d0166b5b0ad1fe0382b6e22cf94015ab4802cd4000ceb350acae4005eb2b96c9b6045ab5186c61b006ab18b6c4ff03beb3e86c3c601deb2222c2a2004ab05e6c04c02eab0f4aba6a00feae9cab6f1021eaf326b5c400cead722b37403a6afc82b368017eacdd6aecf017eac48aac7e0116abb46ab570052aa8c6a9090112ab202a9080526ae076a7ca017ea9f8aa3460116a9656a2210112a8d229fd6005ea7aca9d8d0112a83f69d8c015aa68829590006aa564a946f005ea4d36922a0332a71a692200056a44228fe60166a320a87fe02dea3b1685b90112a200284a00056a0e0a8263027aa2906825d00529fc227dea005e9f3367baf01caa05167bac00a69e1667620005e9d8827504005e9cfa672cd04ae9ea4a6c1900b29b5226b1409c2a1706676e0f92a5f6666e203a69c6ca66a401069a38a6597011699ac6636704b29bdf66124020e992025df0043a9ac565de3005696f225ab202b6989465995004a96676588701a6977d6588400b295dca5548035e9808a553c005e955265434005e943e64fe50056932b64b9a020293b4a486003ce94c82474401a69190a40ed015a910863fdf034692a223fd400568ff863ed102f6921963ec700568ee963a9600568e622387a02ea908023870006a8d54a344503a68f70a321d008e8cce6312000528c4823014039a8ddb62bd8015a8bc262adb00528ab7629d201128b3ca29d100528a32227be005288a46218800a6882021e70009e879c61c62039e8928a193f01668718a1846014e86956163b004a858f61537012e86122143000b2850ca12280052848a611240056840820f1c07f689ad60dd100a6838660c1200a682836080801668304a08060056820220706009e81816040200568100a0301004a80806010000527f805fd01018a80001fb0000527e815f906014e7f009f806004a7e021f70a00567d049f31500e27d835f314005e7c081ef2400527b0c9eb37014e7b8a5ea3b008e7a8f5e848036e7c865e73f005e789c5e17801f679955e07c02967a121e078005277a45dd99009e77289dab4037679189d9af038278201d5d8009e75b75d4f201de76ad5d4ee0052753c9d3fd005274481d02c037676321ce36005672db5ca7a012e73549c98601ca73ce5c98402fe74c25c97c004a72621c896009271e95c5c2009271709c3e0014670f85c01f00526f909bd53004a6ea21b99a02de70801b99001826f195b7bc036270085b5d600e26db49b40b01de6e2b5b31c008e6cc81b14800526c525b05d021a6d3e5ae81009e6af21a9f4018e6b675a908004a69945a568003a69201a398009268ac5a0e202de6a7d5a0d602966a0899ff105566bdc99eec0052666c998cd018e6752198ca026667c5597e102f66838997dc018e66df5970101ca6588190c801c6651658f0400da643358e25011663c218b8000e262e0988df00ce62705871f0296635158557012e61209810601be619058104024a620018100060a64a497ff3008e5fd357d920116604217d90020260b157caf003a5ef657afc01665f6497941008e5e1a576b200e25dac974210bf665fa5735002de5e881718800e25cd2170ba016a5d3f570b8003e5bf896f09003e5b2016ba8012e5b8c56acf00e25ab45684a003e59dd5669e03a65c65566890092590756272003e589c9619d01de597215fee03465a4895f0e005257c815e4c012e583255d77007a56f495a2c0116575e55a2b003e568b5595a00525622157b6007655b955542008e5550953a0008e548015060011254e85505f003a53b094df300ce541854df2008652e2149ec003e527b5491f015a53495491c004a51ae545ec00ca5214945eb003e514814454003e507c94127004a501753f92021a50e253d2d00764f4d53ba2014e4fb213ad6014e4e845362601064e2013560004a4cf55330e03224ee89323601824d58930b802024dbc530b500864c2f52f3200fe4c9212f30004a4b6a52ce4014e4bcc92b5900d64a44926c901de4aa65254000ca4982123c2014e49e3523c00092492152302007a48605200000c2480011dc0008647a051d02020248c091cfa003a46e151ac600fe474091a060076462351712007645c4915980086456651420022a46821135a00864508112a809524b0811090003a444c91077007a43ef50e48003e439210d8e01f644aa50ccd0146433550935003e4220107c800b241c4504ea003e410d5037e00b241689037d02c242d89036f007640b21015c02ea427c5014b007640574fff2007a3ffc8fe8800863f480fbb8003a3eee4fb05003a3e3b4f83a003a3de20f6d603223fa24f55e007a3d894f4c2021a3e948f407007a3d308f360012e3cd84efee003e3bd08ee93016a3c800ede0012a3c284ed33007a3b794ec88003a3acb4ea7f021a3b220e66a007a39c80e5c8003a391c8e3c703323a1e4df0a003e37c88de7903e63a748de5501d238c74ddc9020238720dbce009e37200da880202381d4da7f007636cc4d9e2003e36254d7ee003a357f4d55705ae39724d50900e235d20d4b001ca36788d4aa03a637744d349003e34da4d2c4002634880d17c0146352c8d0d400b233934cc65011633e48cc6301ca34364cbbd00da32f14c93f014e33420c93c009232a08c89f009e32504c75f003e31b04c62100d631114c1cb023232000c1c0007630734c092003a30248bff5021e31608bf4c017e30c20beb600d62fd64bce7013a2f880ba7800e22eec8b946017e2f3a4b8a8017e2e520b512015a2db88b34c01122d6c4b2b602ce2e9f4b2a400d62d200b220021e2e054b216013a2cd44afc400e22c3d4ae9b00a62bf20ae06017e2c888ae01002e2b5c8acdd00ce2b124a9f7002e2a7e4a96500ca2ac80a8d0003e2a348a83f003a29a20a5f600ce29eb4a563006a29594a442002e29108a3b103ce2ba74a384002e28800a17000a6283849f3201d228c849e0c007627a949d88013a27f089c68006a271b49b52002e26d489ac5015a2762099a60092268e49893003a26024977d009226480977c002e24a88921901be253208fee018e24ed48f69008e23dc48dda02de257748dbf017e246448d4d036e25bc88d2c006a235548c48002e22cf48ab7015a239888ab1021a242008aa8005e228c88928012a231208924005222080871800e2224a48692002e21848858f014621c648380002e208088181008e20c148180017e2143480f9002e204048080005e200007f00020e210207e7200521fc047e02007a1f8087c85002e1ec347a8f00261e848799500da1f020799200261e464789c021a1f414771700261d8c875b700521d4f47448002e1d12073ce01821e08073c401661dca4734d00861c98870f700da1cd5470f5005e1c5c4708000261c200700801461be446c4c00521b3206bdc00521af746af200221a8246994020e1ba88690e01e21b6d4689d00521a4806838005219d48666c002e196206516007a199b4651502b61abc863a20086192946350002618b846270002e18800619000521848460420056181085f640056176b45cd200ca17a205c6202ce18f085c41002e16c805ab40026165c85907012e16fe45895018217348589000e21692457c4067a1a0e456a0007a15bd455b800ce15f2055b6013a16274554903ce17d945509008e1554453af018a15888520800261452050e200a614854507b01a614ec44fa6020e152004f38001a13ba44e8400b213ec84db9012a141f44d51004a135644c92004a12f344b08012e138804b0000da132484a40008612c204980002e12608492100921291448bf004a12304480004be14b884669009211d0445c300e21200045c0002610e48433500b2114204332016a11a0842cc003e10b64422000d611134421c01d21171440f80092105a43ffb00e2108803ff8001a0fa543e3b006a0fd203e3a0146102c83d7f006a0f7883cd700260f2003c2801a60fff43bbf01160f4c43a6d009e0ec88396f00220e47438c700e20e9d4381700260df24377401120e720371800ce0e1c83674020e0ef44365900220d748357f00a60dc80357c003a0d4b4348800220cd0832f101a60d9e4323b00c20cf9431fc012a0d22031a6003e0c58430c2007a0c80030c000da0ca84306d00160be202f3a00860c3082f3700220b9482e05006a0bbb42e0401120c0942d62005e0b6e42cd300220b2242c3d001a0afc82ba7009e0b4802ba400a60ad7429e8005e0a8d42958001a0a2002838008e0a6882835012a0ab2027e4002209fc427a900920a44427a6002209d88271b0022099202602007609b5425bb001a094c824ed007a096f42461002e092a42420003e08e642312007a090802310006a08c48220600220882021c60016080001fc000b2086141fba015a08a341f2c003a07e041f02001607c081ec300b2082041ebd001607a141e460022078201dca015a084081db5002e076341d12003a072641c200016070801be4001606ea41b6d00e2074481aed003a06cc81abc002e06af41a48005e0692019600016063c418b8007a0675418b500b20658817d3007a062001768002e05cd416c8005e05e8816c6002605b20165c00160597416270112060441577003e0562414eb006a057c814e90052054801450001605148141f002e04fb41388001604c9412f3008604e20125c0016049841230005604b0811fe016a052e411810016046841171002e0450810e400860480010e000160439410b60016040b40fff003e042200ffe004a03f480f1e001603c800ef4003a03de40ef3001a03b240e9d000e039c80e470022038740dc80026035d40d220016034880cf9000e033440ca8002e032000c3000d6037200bfa000e02d200b22003a02e540b21005602f880b1f0092030c40af5000e02bf40ad7002202ac80a68000e0288009fc003e029a409d7000a02648096f000e02534092a000e0242008e6000a022080861003e02314083f00ca02764082f000a021040820000e0200007e0002201f040782001a01e080744000e01b3406af002e01c2006ae005e01d14068e002201a480658000a01964063c000a018800604001a017a405b2000a016c80597000e015f40562000a0145404fb003e0152004c60026013880497000e012000468003a012c4044f0006011440439000e01088040b000e00fd403de000a00f2003b2001600dc80348000a00c80030c002e00d2402f7000400ab4029a001600b480299000a00a200276004a00be40270000a00994025300ce00e74021a000a0080001f000260088401df00220078401a3000a006940196002200708018600760090801760006005b4015f000a004e4012c002200548011e00060042400fd00520062000fc001a0048000f00006003c800e7000e0037400c800060032000be000a0028800900016002d4008f000600244008800040020000780004001c40069000400188005b000600154004e0004001200042000a000f400320006000c800280004000a40024000400080001c0004000640015000400048000c000600034000800040002000040004000140002
private def iChunkLen0 : ℕ := 726
set_option maxRecDepth 20000 in
private lemma ichunk0_ok : checkIntervalChunk 0 iChunkData0 iChunkLen0 = true := by decide +kernel
private def iChunkData1 : ℕ := 0x500003fffc0086ff007fa01012afe00bf404037100003f3ec04a300003f0000086fc023ee0a05b500003ebf400fef8083dc28009ef70a7da2d0526fb037da2301bef60cbd24105baf9067d03c06e2fa04bd0360092f3157ca5b009ef218bc6690d42fd017c6270376f4123c46c05c6f50f7c074012af0203bc9005baf11c7b0bc04b2ef247acd501d2ec323aae60382ed2d7a8ee0496ee28ba8ea008eea3cba6fd0376eb377a11c0116e84839d38012ee74e799520376e9427994e009ee46238f9601a6e55b78f9502cee654b8f930092e36978bb30236e270b81fe0092e080380100236e17877e1f008edf8877c31007ade90b7853008edca23709a0236dd9976eab01a6dbab768e40092d9be7650c0116d7d275b7202c2d8c835984018ad3fd74a3803ced5e774a33058ad6dcb48440a16dab4b48280086d120342980236d214740af060ad4f233eba0466d308b3cda008ecf38b3afb008ecd5233362022ace457317b008ecb6cb2bcd060ad02c72bbe0086ca7a7280402c2cc5f72801008ec9883243c008ec7a4b1caf0112c6b3717080112c5c2313440086c4d17116301bec3e0b09df008ec200306200092c020afea30236c1106fcc3066ec2f06f53b018abe422f36e01a6bd536efb4057abf316ea1402eabc64ae84102cebb766e48a007ab8acae0d70332ba882def81462c8966dc77030ab99a6db44008eb6d22d96e0296b7bf6d5b80116b5e56d3e2008eb4f8ad209008eb2346c6f90092ae876b84702a2b05d6b844066eb3202b660008ead9cab49d02b6af722b49a0676b148aaf0e0b5ab40c6a96e04beacb26a2500446abc82a08001a6a90b69eb503a6aade69eb003d6a822293ca021ea650a91fe009ea4802903003d6a7396902a02baa56868c8e0106a39868ac2008ea2b0a88f30076a0e2281ba0202a1c967feb03329ffb6751c00769d4827354031a9f14a718400929b7ca6c271346a9f4a6626008e99b2264fe03be9c62664f8018e98cd65dd803929a9765dd3017e97e8a5a4700929620256b801129458a4dd40c829e2e64d8d0556970464a3c01169292246bc011291af64332054a953c6432604d6937563dda00fe8e2663512007a8d44a334f04a290cca334501128c6362e0801f68b822270007a28fea62525008688e0621c001a689c0a21bf07ca8f08221a403fa8aa161c79020e8640a1206018a848220cce04be872060cc5018e83a36095401128108200a80076802a5feed00867f4c9fb770aee88001fb4008c685615f7de00fe7e6f5f648051a81e65f63c01067cb55ef6201067bd89ebf0031a7d921ebec094682c49ebc8007a79445e35901827a201e3580086778d5dc7e018e78689dc7d010676b21d75c009275d75d5a707ae7afc5d221011274225cd20008e73481cb6c041274fc9c64a007671949c49f011670bb5bf8802fe726e5bf8401066e309b56002fe6f095b1fc02ce6d585ab3e01666ba85a99206526fe21a97e02ce6c801a7e0007a69f95a636009269221a2da027a6ad09a2d7018e6774998cb00fe669e597200382684b5956e018264f258ec603fa65c8189c0007662721881e0272641c9881b02fe63475831e0182619d5817800fe5ff457c80020e60c897c7e007a5f2017ad800765e4c57789007a5ca5570ee01065aff568b202025bd2168b004665d7896703017e5a2c963c30182595a5607b017e57b6559ee016656e4956a9045a58881535c016a554215022007a53a094ce103ce561354b39010652d0548000466547154317007a506093fe30272513053ca3035e520013ca000864df35362f02724f915362c00924c5652fbc01824d2492fbb03e64ec212e1800924b8812c8400764aba5294d007a49ec92617007a491f522e2026648521194601de4785517af016a45ec512e700fe45201115001e2445450af3008642bd5095e05ba46b8907b6007a41f210632043a43888ffd301e241274fe4703be405c8f4ca007a3ba20ecf602663d348ecf304463ec80ecec008e3ad94e9d306aa3f924e82a01d23a108e1fe052a3c6b4e06100d638800dee000e237b84dbc2041639484d70c01e236294d26b036236f08d0d901d2349b4cc37014e33d48caab0df63dfe4c8b0015a330e4c793048235620c5fc02ba30bc8b9b001c62f320b6a0056632480b69000862da88b51903322ff74b513050e31824b50a01e22ce44ad6f052a2e6d4a8cc01ca2b5c4a753007629120a2c204a22c200a130006a284f49fb703322a9889fb101de278c8981e01d226ca495170076254649395060a29d549380015a230208782034623c34847b00d6200007d0000861f4047b81023220c047b7e031a218087b7b099a26080784c00e21dc147408099a24848725302ba1e808710800761c4346f8f007a1ac64699c02321b84866a101d21a080623000da188c85f3c0db2224145bd80322194a45ac800761598854e9034617cf454e3006a14dc451f8031a1712051f20076142004f08005e136444c19006a113204352023212a88434f0ef21d02042ca014e107743d7c00ca0fbc83c08015a0f02437ab006a0cd4831df071e11ed4304d00d60b6202aa404660e4802a9800da0aa9427c205ae0d8e4235b01be09f0821fe10d216554214c0296093841c3e014607c841ad2067a0c1b41ab701c6071081686006a05a20151a007604eb4123f01be043480b1e014e0212404060376037e40295098208800026007be065940000036202c80000001b8015c8000000ca00a740000
private def iChunkLen1 : ℕ := 303
set_option maxRecDepth 20000 in
private lemma ichunk1_ok : checkIntervalChunk 1 iChunkData1 iChunkLen1 = true := by decide +kernel
private def iChunkData2 : ℕ := 0x3500003ff5200ed00003fcdc01f6fe9b7f31502cefd623ebc00146faf0be6e0035efc297e46d021af8803dab00c5effd4bd33c0166f4d97ce8802baf610bce86020ef3a23c73e06b2f7487c4c60296f26b7bff70b02f9b87bfd902c2f134bbb1e0166eec83b64803eeed927a7c407faeffe7a2e30362eb277a08800a6e788b9bb907e2ec5cb946e00b2e520392180566e8bd78fa900a6e2b8b887b08aae9f2388660556e6547860d00b2e185783ae014ee05237c7c00cedf1f77a17099ae3ec76e0802badb8836490020ed924b5d690376da5675d670832ddecb5af60146d59175182016ad330748000376d460b459d0166cfa0b39c40a06d6c23374a03e6d0d0735040c2ed7f3734e0068ed200330400166cc1372b9203e6ce7172b8e0346cd423293214dedcba728bd015acae4b26d8015ac9b6722200146c88831d6800a6c75a71b0d014ec4ff70f4800a6c3d230cee0146c178b0130089ec62cafa1302a2c04c6f7cf05f2c2a56f56f057abf202e9c004bebcc8ae2c10166b9476e07200b2b81cade1d035eba722de1a057abb9d6dbc10836bdf46dbb70332b6f26d0220322b5c82cb7c00b2b24b6c6da00b2b1222c2360476b49e6c23001e2aff96b8f0013aaed0ab6a0066ab374ab69401deada86afaf00b2ab586ab11016aaa30aa424015aa90969f8806beac8029ae0009ea594a94050482a7e228f660146a46e68d20008ea34828ad405cea6bb6863300c2a0fca81a700a69fd767d120362a22267d0f03e69eb226d0c008e9b4466ac800b29a202663804969d8d66632066a9c68a5ac80322959224aea052a96b5648a10502946f63f9100b28ec4a38cf03ee910823688034a8fe663447071e922a62fb7084a934ca2fb1013a8c8222d8403228da362b4001468b61629020f6a97d8a28ba10be98fc628ae00a689206224000b2880021dc003be8a40a1b7c00c285c0a14c303ce84a16050e027a826360097009e7f081f9e4099e86e05f9c8065283821f79c00a67dea5f56d083281449e7f903ce7ccc9e5d003ce7baf5e15e012e78589dcf00aae80265da94009e76201d6480272773c5d40f015a75045cfa208327a921cd5601e273e89c8fd009e70975c02701de71b21c02600a66f7c9bbbd046672cd5bbb70c9279755b95701de6e625b2eb009e6b149aa1f06526c2e59ab607ae6d4819ab0047269fb5988b009e648018fd001de659858fcf00b262509871301de63685871206ee67c958704083268e2186fe065266b0984d8009e6139582b6013a5df49737800865bc816cf401d25cde56cf301ca5ab25644607ea602216432087e5f0b55db001d2588755b9d031a599c95b9b013a5772159740092565d5574b009e5548952f9027a54345482f0092520c54609009e50f8941bb01e24fe55392102de4ed21308a0892532012e50009e4a88127fc03824cac925d405564dbf523ab013a497652192039a4b9a5218e008e486491f6f013a442090c40026e453150c3f00a6431050a20059e4642105d607664753503af01de4200101a0014e40f04ff82030a3ed14f0ac01c63cb34ec74013a3a964e62004d23dc20e618008e39880e404008e365f4d76201d2376c8d7610bb63fe08d73500a635520d32e06e2387a4caba0b1e3ba48c8880272322c4c04f03a633388c04c04ca34454c04902ea31200ba08012e2f088b7f4008e2be74ad8703762dfd4ab6e066a30144a94e03822cf20a744013a29d24a320026e2adc8a31e00a628c80a10c009e26b4898bf01de27be498be01c623994883002ea229087fed024a218847ddf066e24a207bc207a225ab47bbc02721f78475a302fe1e7086f77057a208006f70026e1c62069500092184805f1401be194e45f1302ea1a5485f1104161b5b45f0e07ca1d6945ae8007a143204ebe04d2174244cad0092132d44aab04ca163c8489a012a1124440800092102003e7802de122883e7507a2153743a5400860e188365b00a60d154324e02f60f1c4324b008e0c1202e42012a0a0c8242803820b0f4201c0076070641a15008e06048160f03fa090a41609012a05034100806da0808007f0048a040200000036a0301400000242020080000012a010040000
private def iChunkLen2 : ℕ := 232
set_option maxRecDepth 20000 in
private lemma ichunk2_ok : checkIntervalChunk 2 iChunkData2 iChunkLen2 = true := by decide +kernel
private def iChunkData3 : ℕ := 0xcefe5e7f6a5028100003f6a203beffc83f0fc040500003f0f5018efcf4bee2c05af00003eb450182f5e87d200030af750bd1fe0182f4803cc60060af8b97cc5900cef3187c99100c2f1b0bc3f30eaafb8b7b88d0332f0497b5eb00caed7b7b31f0eaafa223b2f203e6eee23ad82017ee94839f8802f6eaae79f870476ec14b9f8400c2e7e279cbd054ae67cb86650182e24d783a206e2e51777b3e0566df8476a950886e0e8b64ff00cad89235f820556dcbc75f7c03eed9f5759f4087ede20359e80a2edb58b494704bed5ccb469406eed72f743cb00cecee3738ca04bed044b3080087ed1a6728320a12d3083282c1cbae3b232796017ecac0b258000c2c960722c00626cd8231ff800cac6a0717c103d6c800312400232c3e1707490d76cc216feea045ac2822f99400cabe666f6dc080ec540af6cd192ad46a6f654054ac1236f15e017ebbaa6e9320482bd082e3b8024aba4cae101022ab8ef6db8d018eb7922d8d4031ab6356cdef03ceb4d8ac5c50236b2202c0580232b0c46baea00c2ae0d6b57e024aaf68ab57d06beb37c6b574018eacb22ad5c00caa8a269fd41b46bfc4a9c7e03bea9fca9a6906b6ab57694fb018ea5ee6925200c2a494a8f9f0556a74828a3400b2a1e2284d6022aa33b684d500b2a08967f7303be9f30a6f4d01829c8026ca000c299d0a649305429dd86648d05429b28659d4018a97222572c047695cb6471c0766987964714018e907263c720466931e63c6e05ea9474a3c6a00b28dc763472030a8f1ca31c600b28b1d629cb00c28720219d8048289c8a172c00ca8478a0f3b060a887460c8d00b28325609ee047685cc6074402ea807f5f76710428c721f72c050281d21f4be01827dda5f22001827c881ecd800ca7b365ea351ba691c81e444015a78935dd08038279e49da63039a77421cfde0c827f2c9cfbd018274a09cd4000c26f609bae3052a72001b5a002326e115b069017e6cc21adcc077270b05a8860df675f15a5c80c7a73505a09800b2678819b84022a68d659b8300b2663a5964d07426b73593a6023664ec98be108aa6a24989360232610557c48050e62521771203a65fb8971e501f65d2016cb8036e5e6c56cb602b65bd4564f300b2593d5625e00ca555c952dd10a2639f5529b080e5a8894da5060257f214b18020e54125488b00ca517e54365022a52c814364021e4eeb533f505ae503492c3a0cfe56a752c1a03824c595248d02ce4b10921fe02b649c851cdf02c245f090d860b324da210d6805ae473850865039a4362100c200c23f8e4fbac0382421b4fba9039240d48f691017e3e480f40801663bbc8e9dc06563d024dd21016635644d08016ae48800d000023234200c8e809263a774c8d4017e32dc4c66200b231988c3db021a30554b9c1018e2f120b73c0d8a39320b48a00b22c8c8afad0c0e36a88af891be644a94aeef0ef237ed4aa6d04ca2dcf4a59602ea28c64990b022a27848968902ce264348f030be62b4a4825c041623c147ffc02c2200007600058a2140470fd00a61c4146e86021e1d8086e8503921ec046e830a5e250206e6a02361b020648e020219c345f940166188485d1800b2174645a9c021a1608050ac19f62a0804b0c02b614ca4493b03a61112037e602fe0fd54356f009e0d5c432f8021a0e98832f70652124f432ee188222808325f09c2138c82b7803620c2002428017e086d41cc8016605f7412f2034607320107a020e04bc80b9308ba09a8806970a2a0ae44069002b6038240437028a0248000000126010e40000
private def iChunkLen3 : ℕ := 197
set_option maxRecDepth 20000 in
private lemma ichunk3_ok : checkIntervalChunk 3 iChunkData3 iChunkLen3 = true := by decide +kernel
private def iChunkData4 : ℕ := 0xf100003fc41027affdd7f5f8029b00003f5f606e6fe48bdfda08a500003dfca00d6f7f8bdcbb027af98c7dcba00cef6657d66e0c1500003d2b800d6f4d23d022085afb203ccf00a2afcb47cceb00caf1acbc38d00cef01a7bd44043af33f7bd41039aecf67a74b02b6eb64ba42901c6e84239ac4035ee6b178e3f00e2e39078b200d06ee8838b040362e520b87fe00cae07077ea10362dd51768cb0946e200365a000cad7167593c05cedbc23593605bada33752fe04eed8a4b4fe401d2d3fa749b2036ed588349b000ced26cb46970e4edee0b467301a6cf523371400cecdc5733fb00dacc38b2dc9264ee9d371a3c05f2caac7150501bec608b11f4050ec920311f000cec2f2308b200c2bfdcafc5d05bac47d6fc571532d0df6f5e601bebe526f3200506c1676f31c0caac7946eff0027abcc82e9e404eebb3e6da8405c6b82b6cb2b00dab2086c51005ceb6a22c50a00dab0802bef00446b390abeed06b6b5196bbd900daabe96ac96043aaef86ac9300e2aa622a67a050ead70aa3681426b9b4a9d0a0182a754a973800d6a5ce6942c00caa44828e1405baa8db68e0e00c2a2c2687fd00da9e32275be05069fb766c9e06aaa13ca6c9a00d699a46638804469cad663850346969c64e5304d2982024e50027a9518a4b4d018292122423c00ca908f63f3701c68f0ca362806b29395636210fb69b28a32f700d68c0822d1c027a8a866210e05ce8d8a62109018a86022120408328904a05f4050284815fffc083687835fff400e280001fd0002667d009eb0503e67b815df0c099a7e805d607058a7a021d3160e9e81805cff8026e74081c72c041275865c72a075278835c723075277049c12d01be710c9be3c04ca728a5b84400ca6e121b54e00ce6b189a96902666c955a968017e66a4594a204ca699c5949e00ce6528991ab2306830098ad701a66232182dc13466f8f576c10d0668201710002725dc256e2b04125f3c96e29018a5c4816b3800ce566215696034a57db553a305ba5954950ad00e251f8544f001be4f0853642152660b7535ee00da4d90933530f925ace533260aca54e952d611e2e63ad5211400ce47b491be504ca4aa2118f40b4e5080118e00e965370918d000ca463e5160c0a4e4c1950a4807fa492b50766081243524f016063a3ef20e478098241dc8e46e030a3a944deaf07163c088d5f110d244c80d5c400d634c54d02e059e39200d028034a36388cd460c923d7d4c75d017e31df4c1b202fe33520c1b007fa37ac4c1a602662efa4b33b04a22c1649f0400ce27c209c2607162d8809c1c0b1e306c8992c03ee29334966008ba2aa488ad120a2406748a0e030a23704823f00ce209047f6103ce2200079a00886265147994027a1f20873e500ca1c4206e2a027a1db146e290a5224e086e1500ce1964862b5024a1ad3462b400ce168805744027217f645743018a151a44eb2018a123f44348018e10d203d94058a13ac83ab5024a0df882f57018e0c8c42c80017e0b20026d000ce084881e4b00ca06dd4189e071e09b440d3d0d5a0f6540d23058a0572001ee047c04074000002ea029c80000014e013240000
private def iChunkLen4 : ℕ := 175
set_option maxRecDepth 20000 in
private lemma ichunk4_ok : checkIntervalChunk 4 iChunkData4 iChunkLen4 = true := by decide +kernel
private def iChunkData5 : ℕ := 0x20f00003f83d020f00003f82f02c2feed7f15103e900003f14c01d2fd323eddc01e2f9bcbe00800daf6483d5ac066efb777d5a603a6f8027d2370106f2d4bc7df02b6f11b7ba1501deeda97afc202b6ebf0ba56f067aef623a56a0de2f48e79e7402dee6c8790d20202e510b8d640742ea3878d5d00dae1a23831a03a6e35977fab0952e88037fa001d2dfeb778d2066edc7e75a0103a6d5a7748f300d6d23d7458b080ed91274581039ed3f234220107ede34b3b2809fed75cb37d90496d088b3115113edac832a1c0742ced47200d063acd2031ca80652c9b8b0f110656c805708470392c49f704e700d6c13a7018402a2c2ecb018302c2bf882f3f41046cb6c6f06a00dabc24aed2f039abdd66e9cb01d2b7116d582058aba736d57e04a2b8c22d21e01c6b560acec000e2b3b06cb6001e2b0506ba8203ceb2002ba801a7ac6522b6ba02a2acf16a9a9039eab4229f90072eaea0a9f8a04aea993695790566a7e4a8b6401c6a2da684b20376a488284b001e2a12ca7dfc00ce9f7f67aa20aa2a6366708303769dd2269e002c29c256668800d698cc65fd802c29a78a5fd700e293c8a4bcb03829574648730902972023b1002a29072237c60652921d6311700e28b7262a7401be89c82207800fe881e61d25066a8d1ca1d1f00da84cb60fda03828674a0c8600e28322209360d5a8ec76091a00ce7c801eeb003767e285eb5f054a7fd09eb5c00ca79309e17304667ad85dad300e275e21d43a02ba77895d4390e2681795d0cd01d272949c3b801be70ee5bd2008d2743b5afe604726f481aca4063a6da259f7804ae6a57598e802b663c45853702c2622017ea80626656897ea307fa670d57e9f01ca607c57b6202c25ed89718d0f6a68b216ade01de59ef56132039e5b9216130058a5d355612e02c2584c95763037651c493a060b5656aa5302e23de6bfc92c3a0b5a5508129ac08ba502351ff40c2e536651fe800e2480011cc0099a4e821163202b6466050fc207fa49a05093c0aa24b40905f6036243214ff8b0ef24ce14fc2b01be3fe34f91208ba44c08f28c08ba41820e59c03823b080df3005423ca64df2e00ce37cc8dbf70272396a4dbf6089e3e448d8b001c6362f4d24800ce34920cf0e00ca31588c22900fe2fbc4bbb800e22e200b54802a22c844a86a01ca2ae88a53401ca294d49ec80c3e32f549eb000e226174952701c6247c88b8802a222e2481eb01ca1fae4785201d21ae20652400d61949461f3099e2148061e400ca17b085b9100d6161845530159e27b204e8200e212e844871027a1480048700e961e14841ef01d2115083ee40e9e1c7b43b9200da0af4828a503920c8b4257706260e220224601a607c8018c807ae095e408e80362049c805c611220fb94000006da063240000034203074000001a0017200000
private def iChunkLen5 : ℕ := 157
set_option maxRecDepth 20000 in
private lemma ichunk5_ok : checkIntervalChunk 5 iChunkData5 iChunkLen5 = true := by decide +kernel
private def iChunkData6 : ℕ := 0xfefea37f6cf047f00003ef52087500003e05501c6f72a7d53205cefae67d52e02eaf36f7c28d04d2f54cbc28b0c92fcc4bc2790982f9083bec802feedd8bac3706eeefb57a4c20412ea20399a002fee844795ea0feef19238aa80526e2b23783a0f3eebfc77821030adefcb70d3060ae0d776d1c03eedd22765b700fed96e762050106d794b5a9f06e2db483533402ead5bb74bd502ced20973d10050ed030b2e4d01f6caa8723420106c8d0b1f930cb6d3e231f7e07face5871bdd06dacc803183024bee48d708d403e6c522305d002dec34b7022407a2c6f96fe712a7ae668af9e501f6bf9e6f72003cec174af71e0496bbf26dd6f04a2ba1cad61b03beb8476d27304d2b6722c7760c7abdc82c7640116af202b8d805ceb2c8ab52c07a2b0f46a68d0202a9a569f4801dea7d2297fc05ceab78a97f81246b49d68ce001c6a25a682200106a08827e7c04b2a42ca7e7901e29ce4a6c4c0b3ea5ff66c3b15b2ad4c6612401de994225dc400e293d064ba003d695a0a47fe02029200240c001168e60a35e30f6a9b136322501f68c9162b0804d68ac2218f20aba9030618e603d688f3615571b0e9eb6614f7010681ba6034d06be8724a034703fa83881ffb01b4697715f81b02ea7fec9f4e102ea7e1f5edad0baa85565ea0300da78b89df4903d67a855dbaf06b67c521d81203e676ec5cd4f07a275201b7c003ce6fbd5b09b07ae73545b09500d66a5c9a5dd02f66c275a5dc09c271889a23c097a6df2193ec047268925906204a264fe5821701e2616b57e8802025fa21776405c66334977600c3e66c816c9c01e25a4856200010656b85575103d65880153c001de54f094ca402de5329541f900fe4dd4933c502ea4f9b533c400d64c0e52cac11f25c1092c7f00fe4a481259401f646bc913dc01e244f750cc802c243321022a0b5a48824f77f04b23de44e5e626d25dd94e51701d23a5c4e262020238988db5407a23c200d44001d235120cd3c04a236d54c9b40e263fa88c99b01e2334f4c63212ee416d4bef701be2fca4b82001f62e080b11801062c464ad9502de2a8489f890b4e318c89bf601e2270209504335251620859402de23808837f04b225414837d01de21c0480000b5a28c3478ef04d61e404678301de174345612104e20000448001d212080412803be13c6441270b4e190203a200d461ac143a1a0d4615848253c14fe1c808251801d2095541e620962104a41e5604b20b1201ae6010605dc413f80b2a0e8c8106e00fe042000d080a4e0ccf40cf90828079880000029202644000000ac00a880000
private def iChunkLen6 : ℕ := 144
set_option maxRecDepth 20000 in
private lemma ichunk6_ok : checkIntervalChunk 6 iChunkData6 iChunkLen6 = true := by decide +kernel
private def iChunkData7 : ℕ := 0x10700003fbf1067500003e7fd0322fa017dc09066afc00bd8080106f6037d40f030af8023d40e099afe007d4050bab00003d400021ef0083b828057af2067b42a022aee0a7b0320abaf404ba8300116e81239c4e0322ea0f79c4d0542ec0cb9c4b031ae61578c6802f6e418b84770116de24774990112da2d764be0332d63774cfc0556d83234cfa0e6ee020348f000fed2427451402fed43cb4513021ed048339380e6edc28b39200106ca5b7257a0332cc54b25790116c86231d96085ace4e7199d1cfae21c71943022ac669711c20106c278705f0051ac470afe0d031ac0802f6300412be886ea6300feba996e67602febc90ae6750332b6ab6cee40116b2be6c70c0542b0c82af84098eb4b4aaf7d0202aae76a3c810e2b8a22a3a80116a8f229fde0116a6fd6980b0a5eaed2694160506a314678c6071ea508a78c3021e9f2c674e201f69d38a6d14147aacdca6516060a9b45655ae113ea120242180412937a63e570626956ca3e5401068bb362aea0d3a975f62ad503ee8da4a270605de8f96627041246995221f1c020e87d161782021e85e0a0fc0075289c220bda113e9188203fc01127e209f4a3062682001f0c0083283f05f0bd054280105ece3020e7c315e908021e74765ca20063a78535ca1c02de72881be8c0b267a421be7e080e76649baaa00fe6eac9b6d7084e709a5a38d051a6ad21980608326cbf59429041266f898c7e03ee650c584cf05f263201757002fe5f489719d030a5d5d569f102fe5b72162460112579c95a9d05025987552f10e26613454f08052655b2543a2060a53c81382801f64e0b5308801064c2212cb601124a39525130d4251de515bb0c564ff4911ee050646685068e2bae68e54fe0c052a42984f7530b5648508f747021e3ec94f388050240b08efb70a1244800ebe002f63afb4e084072e39148c9b70ee63ce20ba7602022f974b6c803fa317c8b6c606e233624b2f802ba2db20ab6a020229e88a0100fee35480986015ce372e4892602fe225887e0d06e6243c4767c021e1e92072bc021e1caf46b320cfe26200675802021acc863a81136280445fc015322bcd45fad020e18ea45c2001f61708054980202116343e0800fe0f8203a4606ee152643a400602134483680185e20754273905ea0bc08187c04d209e0414be03e608000110009fa0da1410f6030a062040d42031a0440805c5028e0261400000088008200000
private def iChunkLen7 : ℕ := 135
set_option maxRecDepth 20000 in
private lemma ichunk7_ok : checkIntervalChunk 7 iChunkData7 iChunkLen7 = true := by decide +kernel
private def iChunkData8 : ℕ := 0x2dd00003f5380362ff823f14e034af9267d7e30796fd637d7de0a5f00003d7d50236f4ea7cb32057af7083c6f4012aee923b60e0fa6fb44bb1bc0232ec757a96206e2f0af7a95e0236ea58ba0f00c5ef2ccb9ca90362e83c794470472e620387a00322e4047836a012eddb2372920346dfcd77291045adb9775d87012ad548350ec067ad97cb4cb4115ae1e8b4432068ed32e73384036ecce2326f207aed114b26ed0116c8b0b1e91068ecac9711fc0332c69870dcf0bf6cefb70dc115e6d7627096f036ec480305700236be396f08807aec2686ec540236bc222e82c068ec050ae828021aba0b6dfd2021ab3c82c6c80466b5de6c6c7022ab1b26be720b1eb7f4ab610021ead876adc8021eab722a57408baaf9ca9d1a021ea53468c80066ea95d68c7c022aa32028430066aa748a842c021ea10c67be2020e9ce566b4801129ad226722011698bf65ed7055696aca45f9126a9ef8a354b09d6949a62d2006aa907662904058a8e64a24e302368a42220c405668c5361ca00106841060c2001067ff05fba1045a82001f78001127de09f363021e7bd15e708108286209da93024a77b35d692049679c21d690010675a49d27514c288315d24820d292881cde8011673965ca3c011271881c204012e6f7a5b9cd057a6d6c9a12b0202695219d1401166745598fb05666b5f598f801166538990c900fe5f14578390766632c570050aca612015b90023656e75537208ba5d089536a067658f214b44089e5afd54b41020e50c813af8065652d2532ce03224ebe52ebe00fe4aab5269a0c8e54dc92276010648a211e76022a469951242011240800fdf0034642884fdef098e44908eda9020e3c708e9a415264cb48e156075a3e784dd74034a365b4cd4407a23a694cd3f023234548c9380106324e4c52c087e38620c11802fe2e424ace602022c3c8a8dc01162a374a4d20952304809cb4021a262d490a2063a28320888c043a2020070600aa224288684805561e1c4644b043a1c18860460bb6222445c330346181205436021e140c84828084e1a1544821050e160f4442101160e064341506521008028080b7e120a41bf7022a06014100209820c0480bf7022a040080800066a0802007fc0a8c0a03400000212020040000
private def iChunkLen8 : ℕ := 126
set_option maxRecDepth 20000 in
private lemma ichunk8_ok : checkIntervalChunk 8 iChunkData8 iChunkLen8 = true := by decide +kernel
private def iChunkData9 : ℕ := 0x2f100003f4e9052d00003ec050496fc203dea00382f7a8bd13d0b96fe5c7ccbc012af3323c8520382f56d7c8510e6f00003c8360272eebcbb20805def0f77ad911186f9e47a49004b2ec827a0370116e80e79bc50112e5d4b92df0362e39b781150b4eea4837c980482e162373c0012edcf0b6f510382df2976f50012ed88035d900116d1d9742f605aed410b3a1707e2d64873a140376cd6b728640266cb34b23f80272c6c83124806e6c8fe7096e0362c25cafc311cbadab86fbe40106bdf22f35e0232bbbd6e62206bec0276e61e1822cfa22e182012eb0b8abe7b04a2b2ec6ba1306e6b5202ba10012eae856b5ae0b7eb7546b13c0dbeb988ab136093aac5228e18012aa388289bc0392a5ba689bb080eaa1f689b625a2c4926806d012a9f24a782f0476a156673cb0ec2a7eca6691024a98916598207f69cf36551b012e943064c6004969660a47fe09269ac2247f802368fd063682012e8da0a322307ca920022960024a8b7162508039284e4a067b05c6871360679036e82b65fdc3038280881f50c0ca689421f4fe06da7e5a5df4404be79ff5d69307f67c2c9d235049677d21cde0036e73789c0d703766f201af780a2a75a55af6f02366ac89a27404766cf45a273024a689d599c8035e667218cc6037664475841c0466621c9771e03465ff2572cb024a5dc816e7818b6714c565960272597495d2c05ae5b9e558d70376574b550350376552214792011650d093ef1036252f953ef001124c8012db001164a5852511057a4ea85250e06aa4830906e807be43e20f1660a0646094f162045a3f948ed1e07ca41bb4e8ce06da3d6e4dbee011236fc8d7a7036239224d7a6020e34d74cac80472308d4b10f06be32b20b10c06be2e6889fec156a3b4809b7c06da2a2008ed009022c4448ecd045a25d88864607be27fc481fc022a219207dbc044623b547dbb07ae1f6f45fd607a21b2a44ec907ae16e643dc007ae14c48353d057a108202cbe07a212a342cbb058a0c4081bbd07be0e6141bba026608000178004a20a204177f010605e041341012a03c080ac31dda1d4c801eb19fa19080000001bc01a140000
private def iChunkLen9 : ℕ := 120
set_option maxRecDepth 20000 in
private lemma ichunk9_ok : checkIntervalChunk 9 iChunkData9 iChunkLen9 = true := by decide +kernel
private def iChunkData10 : ℕ := 0x146fa287e3f1072900003e3880266f3223c32c0c0efc803c320099ef7d0bb9ca11df00003b9b2012aee74bb5251462fed87aba8012ae9c83a27404d2ec1e79dc70d46f0cb78fb81346f57978afd0376e51cb86710602e7727866f014edbc8b6a79012ad974761280892de1d757d2012ad4cc74e890fdae07234526026ed278b4094026ecdd232dfc04b2d02572dfb0d06d720329480382cb7f7200c0266c92cb1b68012ac6da716c40116c23670435036ec488304340272bd936ed0828d6e2c76ec78012eb6a0ad5e104a2b8f16d13f012eb2002c3600aaebb422c35611d2bfe4aba050266afb06b582072eb4506b57e0266ad60aac44012aa6736952f05eaa8c228bf2026ea1d667e2001169d3a6704d039a9f882704c013a9aeca6717130aab116625d012a989f65de20cfea424a5dd3013a9652254ae04ee91b8a347e0dfa9405618e3011683f220b3206e68888a0698084a863d5f8d711b68f6c5f8c104d281a75f4470dfa8ad45f437013a7ac81e68c13ea8d201e668012a787e5dd65097a7f5c9d8ca08367d125d4390ba276349ab1403926d109a68f096271a21a1f8012a688019d70014e6638594510bce6f5958fb6085a6ac858b2d011661a95821601465f62178fa0f3e63f09547f20f273eb54fa7084a5ad494b7704ae5648146f00aa2588e5394803624f775303d081e5402530380a5251bc91e0f17725d1b5195f06ee4aed5107c05f248a890bf502664420107700bb64d3210764039e41dc4f9da085a46644f9d504a2344a4bf17081e368c8ba8f0dfa3b120b60010523d554b5fa05ea2fc64a88704be2d848a406012e290209f861be63f98891ba037626c148d8009522b43488f90946248086dfa080e22404697d03821b808608503a6194145789245638cf457120bce200005300022a14c344a120b9e1dc044a0620a23208049b0036e128483c9b0a5e17020339a04b20e0802630022a074f414480b7e10464143c04ca0512002600b9e0bca402560a02098c80000031802d54000000be009880000
private def iChunkLen10 : ℕ := 114
set_option maxRecDepth 20000 in
private lemma ichunk10_ok : checkIntervalChunk 10 iChunkData10 iChunkLen10 = true := by decide +kernel
private def iChunkData11 : ℕ := 0x32f00003f37b013afa6cbe4cd066aff523e4ca015af3167c7750146f0a4bbdaf013aebc23aa261312fcdf7aa0a050eee337a543027ae95179b82012ee6e0b96a11052f5883968c0502e47077e3f0296df9077482063ae20036fa01cd6f7fa76f61013ad5d37526f0c56dd20b43cc026ed0f673a200b4ed8423353a04d2ce88326b004d2cc1a71cfb0c5ed364b1cf0026ec73f71348014ec4d230e6e063ac9acb0e6b1a06dab1704840656bff8ae7a5050ebd8c6e2cf0a06c2656e2c90266b8b46d92208babb202ca980626b3dd6b744012eac9caad9d039aaf076ad9c013aaa326a3f4014ea7c829a4c13deb648a8bb2026ea08b678881526b17227392012e9950a607108869bb964d2a0272948024860012e8fb0a39f31772a55e639c604ca92186352301468d4963056113e96e86183a087e8ae2209e6052681481f1f009c286149f1ea225a9e221f19008c67ee25d9f8013a754d5d06b08aa7c7c9d0653026a2f49cfad011670845bd48039e72e89bd471d62887b5aea919c683ae5a9f202a26bbc5a56205066e201a5600ee677b21a55004d6695899246024a6492188bc04be66f5588bb013a622f583f7013a5fcc97a6d013a56449544f013a53e354aca014e518214146012a4f21537c3125e5d6a52e2503be4cc0924bf100a58a6524ab014e480011b40027a45a050d02078e4a6050cfe012e4340908431da25b080f9c004ee3e820e710075240e14e70e43f67a174e0db051a3c234dd9703d639c48d8db026632aa4c13204d635080c1300146304c8bc77099e37664b7b503922def4a98d0266247c48880088a2935483c203a6222007a580d722b9207a4a0f9e26d885dfd0aca1d6884b3302660f48033b8088a13fc82eff0d5a18b202ef615ca1fc442a2a03a60cee4259e012e083b41c3a04be0a94817861336165740e050146038940973039205e20097210be11a2404aa1baa1b0d40000012c013080000
private def iChunkLen11 : ℕ := 108
set_option maxRecDepth 20000 in
private lemma ichunk11_ok : checkIntervalChunk 11 iChunkData11 iChunkLen11 = true := by decide +kernel
private def iChunkData12 : ℕ := 0x7500003fdfb007500003fdfa034700003f37b03fafe38be9970146f9203df68086b00003df59012ef6947d53903bef408bc0dd0b96fbac7c0d4066af17d7ac8403cee9dcb98330796ec677931c016ae4c838e0c0b92eef238e020542e752788f7066edd2b75b500b9edaa233ce6054ad308737df0bb6d819732c70166cb70b28b307e2d080323a00e6ed590b1e870296c8e9719881caee23e7194c1caedfb4b0f300166c3db70a5f0542c662305500296bece6f1200506c154af11e135acdf86ebf803cebc482e1fc0526b9c26d2db014eb4b76cdd208c6b73cab9a50272afad6b4a20796b2322aa8c014ea59c691690a36ad28a8c5a0a16a820278400caaaaa46783c07bea318a6e3805429e122643003e6990ca552307ae9b8f6501c0cfea09565014050e940823c10054a8f04a280601468a022230603ee8500a04ff06768781604fd15e6968a604dc0cca8c835fff4051a80001ec00067a7d805dd030b7e82805dcfc1c4e91865d7cc027a71049ba18065273835b51908fe76021b51603e66e865ab23012e698a5a12d06766c0819734184a7b0098d150526670c98846014e62121834e050e5f9556a6f225a788155b2d02725820156900a125d1894c9a0a065a9c542ad051a5328938c603d64bb751ffc090250ad51ff71d36648f51fbb027a493c91b08013a46c25161408d24e321160e02963f548f36c02663cdb4e988014e37e94dab303d635708c6ef0a2e3a620c1f811ba41ce4c1e8014e30800bd10286655a44b7a1077232f84ae3e192244480ae100146291949f76012e26a20959a0b1e2e0848bb50d9a2b90877fd02721f3e47320050221b48731e01461a524645d05061cc805f70027a17dc8559c012a1567450b2014e12f2046de1556242b43ce7052a107d42e4f012e092001f9804d20b9441aaf07720e0881aac03ee04388022d068e06ac4022b01d801c540000
private def iChunkLen12 : ℕ := 106
set_option maxRecDepth 20000 in
private lemma ichunk12_ok : checkIntervalChunk 12 iChunkData12 iChunkLen12 = true := by decide +kernel
private def iChunkData13 : ℕ := 0xa500003fd50034300003f2c608a100003dd4e015af768bd85906aafcb23d8560812fa0d7c87c0e0100003c844134f00003b2f20946f4c47ae1502a2ecd8ba8d407eaf2203a8d01966ff57798d502bae792393bc080eea357892e0556e4ef77ea706b2e24cb6ed906b2dd08359cc054ada667548b03eed7c4b4f49014ed282344c6101edfaa73f7302bacfe173502081ed523734fe2446ef7c72f6602b6c80031580014ec2c0b05c3014ec0216fb460fd6cd40af5f6015abae36e64f0416bd822e64e0ea2c5606dbc602bab844ad6980146b5a66d15c17d2caa06cbf802c2adccaacbc03eea8922929a068eab2f692980fd6b30828d5006569e2025e680bb6a358a5e6118dab06a65e3e014693b22499214dea5f56443d03e69117634bc0d0698e8a2f7c0f9a9b8462f7701668be262a5406be8e7ca1fe91e52a0bc60add03ee8414a00b9093a8948200b4096286ae5f6501bfa964d5ebbc03ce7c495e190027279b09dc600a5e817b5dc5902b671e85bd4206aa74801b81011067ee21b7fe02ba6cb95a88808326f5099e280146678b598ff117e7718598ea02965fc8174c807ca625e56a6e02965a9c9601c052a5d325601b0166580755af217d26a2214b4c013a504893bf9051a52dd536cf07f64db4517de06764b20112b8150255721032802a23e3f4eeb2081e43654eeae014e3bac8e98d0be640d20d4f213d6488c4d4e0014633f64cab5335264f48c9f7013a31648c06f067636880c06c014e2ed34b62a18b6391a482b3261a45f88827702ba220007dc0014e1f70478a102a21a5145f080e8a2490459db11362720859d513c629b1459ce16522c42059c60146101643b3c07e215334361c068e12a483101014e0afa426cd113617c201c8203fa086c812610bb60d88008241db01ce080000060405df40000037203520000000c600c540000
private def iChunkLen13 : ℕ := 104
set_option maxRecDepth 20000 in
private lemma ichunk13_ok : checkIntervalChunk 13 iChunkData13 iChunkLen13 = true := by decide +kernel
private def iChunkData14 : ℕ := 0x10300003fc460166ff123f6ce052f00003ebd802c2fc557e662097b00003daf1017ef4203cb080466f6dc7cb0709d6f998bc01311df00003ba660146eea8bb52b0556f1647afb302b6ebed7a4c8018ae3bcb897d085ae6777791c02bade4836e380df6e93236e2c0412d8d4b52f9098edb8e7481002bad362342a4057ad61b742a302cecb38722000836d0a9721fc0166c88031c900982cdf0b11ab014ec310b06d30812c5c86f6842356e1026f634016abaeb6e63f0416bda22e63e0da6c0596cb14098eb57e6b0010c56b834aaffd0166aaa76a5320b02b2c829fc00166a7f229a5e11f2b012679d31336ad5ca69980c46a53d6643f016697b8a597b084e9d202541006e29a6c64eab07f69505633ae017e8ceca2e4d098e92522237e19e29fd46188f1caea288a1885052a8a3a613570c2e8f9f60deb01667f735f86a059e82249f3060b3284d65e83d11ea87881d80c015a74b05cd60080e77609bd3c02b669f159d0801666742197aa0aca6f50592450d8a72001924019ca7cc218cc219ca7a1158208014e5c8816cc407f65f3655cae0d76649355ca602de572c951fc068e547f5373802ba4f25531e20eae59da52c7a07f651d21272c03ce4c78921d7196661e4921ab015a47201172802de4474507222b766ca0906a2054241c88f1c603d63f1d4ec7107f63c720d1c406b639c74cc711c4249cc4b6ee083234724b1ce0c56371c8ac7502b62c748a72c097a31c80a1d4015a27220973604162479481f0015a1f2847750054221d0871fe101e29cb4674f03ee1c8006210012e173085773196a2f1e45746083611e2027b4041609ee417d302b6074801288016a04a240d3d1a1e19d84000014e81489400000f6e0f3b400000cb60c948000001e801fc80000
private def iChunkLen14 : ℕ := 99
set_option maxRecDepth 20000 in
private lemma ichunk14_ok : checkIntervalChunk 14 iChunkData14 iChunkLen14 = true := by decide +kernel
private def iChunkData15 : ℕ := 0x3b900003f12f03c300003f0f4052d00003eb65071efc4c7d4eb06eef978bc99f06eef6a57be5402c2f0ff7b8b202feee2cbad6813deff203ad50016ae88839c7c02bae5b678b9202dee013775080446dd423642202ead7a0b5340015ad4d074da00886da71747fc02decc60b2644016ac991720a61af2e2e4b20790b56d20031b000f92cf306fee63722f3d22f2fe06e6c124ae88102cebb882e2e80deec3f36d7a60446b8ba6d216373aeb5a6d1590416b0522b07a0cb6b5ecaa53f072ead8569a1502eaa7ec69480072eaab8a8ee50166a254683b91256b31f683a4261ac6c22835e01669f88a788b017e99f22623204769cbd66231016a9192640b40446945ca40b30b4e972762ff11af2a52022a38071e8ec821f3c0412866b608f502a283a220364017e80d95fdd30b2a89349f83a0df68bfe5f83601667e109f2b1058a78801cbc002ba72f09c0a4014e70295bb16098275b85aff4014e6a9b5a4df099a6d6218ea65b8abe5658c9c057a67d49891e05ba5f82567db0cb6650e56248044659f75573d07165cbc9573b27027b48551530566546d53b8f150a6248135ec06e251a892af51082573211a50099a4c20109c80c824ee4509c4058a469890446083243d54ee2e043a3e4f4e8ac085a41120e324071e3b8c8d299057a36080c210016630848bc8f057a33464b70b1bce495c4b6db015a2dc34b18a02b62b020a10414ce38ca4906506ee258087a7d06e21d4045983099e200005980120a284145971017e150204e8a07161a8084e87058a0f848281e099e12434229e10a217c141d17043a074a40cb6087e0a0800738230022c0400000cf00cc6400000488048c8000001ac01cf40000
private def iChunkLen15 : ℕ := 95
set_option maxRecDepth 20000 in
private lemma ichunk15_ok : checkIntervalChunk 15 iChunkData15 iChunkLen15 = true := by decide +kernel
private def iChunkData16 : ℕ := 0x2e100003f4f105a900003e94905ad00003e93708aafbc83cc280476f0223af120d3af8de7af091472feb27a92a015aea50ba37105ceed3979d9f043ae76878c2f02fee19877ac208bae48036f200446deb0b695502c2dbc97638802ded8e2357ec2146f5f4b51dd015ad314b468526f6f30b72ef90166ca62723bd08aad02e71dee0892cd4831258014ec49770c921426d5fb706b005f2c1b22efa00166b9046de481492c77caccd80a4ebbe8ac72312d6becd6aff902eaad756aa480886b33c6aa440166aa922a4820a06b058a98f105dea7af687a7017ea1ea681e40772a4cca7659045a9c2665f4e1e8eb62025f1808c69f082598808c69944a4280017e90a163cc3074293822313e0a2a96636313b02c28800214800182852060ec1017e8240a03430a368ae06033d016a7f615f7c6016a7c821ec4a016673e65c9dc089e79a35c41c1e168dc09be2d087e76c49b8a402fe6e2a5ad32016a6b4c9a7770d0671081908405ba686f58ad3018e5cfc56e3808c662b55687c02fe5a2015d100fee65921574a0baa5fd89519a0166546894beb017e518d5407e014e4eb2135120b4e574452f55018a43481076c0a2e4bd7507660cfe46224e53002ce37e20d4240a163d948ce6d159e48fc8ce570a123abb4c30b08c635094b1fc0ba2323089b3a07162c80095901e2e406e489ff02ea23f94848809fe29a847ed40b4e26d086dca16ca2f584625906e61e4b45cc90b2a21220571802de15c804bc809c2189e43ac102fe0d47429c8072e101c8241b014e079d418cb02ce04c8807d009d60a72002221b3c1b748000012ea12f240000020201f440000
private def iChunkLen16 : ℕ := 92
set_option maxRecDepth 20000 in
private lemma ichunk16_ok : checkIntervalChunk 16 iChunkData16 iChunkLen16 = true := by decide +kernel
private def iChunkData17 : ℕ := 0x18b00003fa00018b00003f9fd02f6f7017d008018af1037be0f05f2ee04ba01e030ae808394281652fa00b8e11193afd0078e091f4d0000380d805c6e50a77c3b0476e20cb76410d46eb067763802f6df0f77048193af40236a2a0602dc12358600d8ad91572e8f0182ca28b22ab05eacd2471cb30a5ed020316b80d46d31c716b411ead618b10b6018ac43230ad205eac72d704db0322be3caed080752bb426cf420edac1376c946104eb54e693c21336b848293bc0ee6b254a8dd4015aa378687f00a4eac62287ea0d5aaf5b687e60602a670a81fe08fea969681fc0476a08027030045a91ab634e404828bbe61d3302fe88c821748105294a22114e048285d2605860d5a8eb4a057d17f697995ff7d01827fe75f9b220e69d885f38c225a9a909e1c905de7cf21dc200d4282dc9d62f018e71201be98075277089be9505f274145b8af017e684559b2e04666b3899b2d133679fd59b1901665f6c977cd043a625f577cc0a4e655216bfe02f65c7a56620018259881603c060a5696542cb017e4dc213126046650b35312521e66e2c530e402ea47e0913c0102a53a490dd102b644f05080008864ad1507fc049642000f66004663f104eaa2044639314d329016a33534c76f047636420c76e0a2e3c208c769018a279a4988d072e2d764988a05f22a88092b0017e21bf48122060a24ac87b461462306486f7c05c61ed2063e0016618f885e0902de160c44c80088a1be544c7c016a0a5d4239e08ba103441dc401820772017f211b61320006600d8a0d4880000049204874000001aa019c80000
private def iChunkLen17 : ℕ := 89
set_option maxRecDepth 20000 in
private lemma ichunk17_ok : checkIntervalChunk 17 iChunkData17 iChunkLen17 = true := by decide +kernel
private def iChunkData18 : ℕ := 0x8500003fdc60182ff723f79e020b00003f78f050b00003eb48098f00003d8b8030af6347cc800abafc5d7c6520c3ef948bb3da0472f00c7adba07aef3203adb8078eecf8b951f018ae3bf788d70796e6d237c8a10b2e9e5763ed093ae0acb5dd4078edd9a757b2060ada88351900aa2d776732e00aa2d464b269d04a2c2002f5a00edacb316ef760aa2c5106e95d0d8ac820ae959138ece422e94e1b46d1536d6e00dbebef06c4a50322b2b36be92031aac966a620124ab8d1699d70182a67a693cd0476a988293cc0f16afa4a817002fea05f6754805f2a36ca7546018e9d5226f2e2182bbe0a68d802fe9a4565ce2018e9738a56c9017e942c64a9822deb5c224a56018e8e146323904668b08a19dd077284f21f55a02f67edc9ef48151691201ef30018e7bd25e9340d7287fd5e92a0a4e81e75dd06048278c81d0e402f675be5cad2049672b49b899030a6fab5b288017e6ca21ac760322669098e200472608016fd0031a5d78569c210b26999563a404965a709579502fe54621456c060257695456b018a4e54933450472515b53344197663885270806524b4e5150704964542502e6031a3c320e4b405ea3f374e4b3018a392d4deab018e36288d29902fe33244c080016a2d1c4ae69168e423c8ae4d1ce248480ae3c02ea271549048016a1e0c8722d0926241206c24017e1b0a46624150a2a18854000ef2210f44806049612048360902ea0f0343008090215064300401820c0202a0602ea090141802018a030040600165a1808005e42fea302000000060c060080000
private def iChunkLen18 : ℕ := 88
set_option maxRecDepth 20000 in
private lemma ichunk18_ok : checkIntervalChunk 18 iChunkData18 iChunkLen18 = true := by decide +kernel
private def iChunkData19 : ℕ := 0x53b00003eacb06cb00003e47c0a0b00003d7d8018af5f97d19304caf9223d19201a6ec803abb0147afc4b79efc0946efa8798be1922ff74b98a204aee958792720182e309785d6018adfe23793a031ad994b59b81c42f2d0b599029730000359570c9adcbb7408107e2d34832da404b2c9d77147d12d6d66e70e232d7ae630ae1cf0f86c6b22dbe4017eb6fc6d5a90dfac068ac911098eba202c2d004b2b3d8abc8d0dfabd446bc8404cab0b56b00120d2ccfcaafcb04aeaa6f696ec02f6a74ca90a8018aa42a68a6420a2c38d68a2d34d2d02266a82017e97a36584a0c82a1082520003229161639020652948223900031a8e40a2c8004828b20619bf1a7a9de660d1d19129ac4a06e22b6aad92206a0066e84e05fa8301827ea15f4460c8288001ee000aba81c09db49018275449ced50c227b821bc1801826f081b5e40aa278635b5de04b26bea59cf60aa2722659cf1031a68cc996bc018e62921840e017e5f755779b079665af57798030a5c58964f0030a562014c1009465304526c4018e49b21209212d6593c51a4b060a469750187018240624fb54017e3d480eeec0796437c8eee917364fe88e26902fe37148cfec1bb64ccd4c360018a30e20bd56018a2dc94b0f30f8633fb491f4031a2480085a0017e216847f7103321e5086ce40f9a2ab086cd80dee2798466ac07ae1b3944dfc08fe150b42f1c313a3a2e42249018a08b241c9d0d8a11f48103d16ae1822003d60e780ede400000b980bc800000057e059c80000028c028740000
private def iChunkLen19 : ℕ := 86
set_option maxRecDepth 20000 in
private lemma ichunk19_ok : checkIntervalChunk 19 iChunkData19 iChunkLen19 = true := by decide +kernel
private def iChunkData20 : ℕ := 0x6d00003fe32006d00003fe26031aff8cbf13c06c300003e4160a0500003d7230b7100003d0c601a6f298bc3e904aeef5c7aa07165afc4f7968a117af5d57901c07fae8e47833b067ae5a8b7cc6018adf32376520e8aec20376481ce2f91236fb40346d8bcb5608018ad248342ac135ae26d73c2707e2d582735c20e3edbf7735bb035ecbd4b226c0656c89b708a3063ac5622fbc007fabef0adb8d0b02c2296db8a0332b8802d5200676bbb86d51f0652b5486bb630832b210aa817034aaba22a1ac031aa86b694d209c2aed9694ce018ea534a8e65066a9ec82617004ae985ca4e310fdaa1fe647bc0ca69b9263aed07ca8ebd61ae5478acf0e619eb031a8854614800f86952761474018a852020e180f9291f2207a4033281ec5fae20f9a8b889ee080c7a7eb89c7aa098278521bae40c9a7b855bae103326eba5ae20098e751f5ae1c04a2685658e2e01be5b91567e311ba6b88167d409c261f35617e0182586095b210e6e652495b1707fa520012820018a487151b6604ae4ba091b65018a4213501ef0e4e4ed0501e5162a55304fb7a03223ee48eed827be5ec20db763c9a71ec8d4b40c823bb64bbf5160645420bbe40946322c8a290018e257888f890322224c47c800c8e2bd207c781922388807c6001be1f2007628018e1bf4469791e0e355a45c9e016a159d4501e162a28a5449b01c4e2eff449a00aca18c8836c106520f47423c70f9e127200a6c0c200c1c8000008f808f24000005d005c80000002b8029e40000
private def iChunkLen20 : ℕ := 85
set_option maxRecDepth 20000 in
private lemma ichunk20_ok : checkIntervalChunk 20 iChunkData20 iChunkLen20 = true := by decide +kernel
private def iChunkData21 : ℕ := 0x41100003efc005cd00003e91906beff423e280077b00003e23a068efbf17d53f04caf5507c15f0346eb60ba044031ae811793080cfef200393000b3eeeb078c641e0d00003859b0832e4c2371f20376dad675e20018ed788357840d42e173750e123def8a0b50ac035ed43a743b2018ed0ecb3d170edade24b3d0d018acd9f72fe20836ca52308460812c7056fb1504b2b9d46d38a081ebd202d3880346b33d6bfc811c2c06c6b9230332aff22b29c018aaca76ac070b32b688aac011b6ec3b8a9eb904eea95ca91b3080ea61267762035e9c34a63ac0b569f7e64ff004d695a2242d211b6a2c8242c409c298eb63c3e018a8f10a35b1099a9259621fc017e7ea95f416097a85385ed840cb688801ed80081281f09e6f701a674d49ccc50d067b621b9181ece8bc85b2670eaa781b5a5730b3e718e59861034a67bc991dc066a6b02591db099a6e48191d807f664775712804d25ded56418017e5764557080e6e6132149ee0e9e5aa892fd1068e50dc5295304d24a55515c10332471210f3c0eae4d988fba3201e54200cde0066e36c64c10b1492408c8ad71067a30434a70304ee2d020a08213363a08099f00eaa33848937704b226808867f034a234048000269e43cf472b903321cc04660211c229c145f7426863d4a458bd0e9e200004580034a130203f0c018e0c8482b9501a60608011a4194419808000015f61641400000f6a0fc340000090209464000002ae02ca40000
private def iChunkLen21 : ℕ := 82
set_option maxRecDepth 20000 in
private lemma ichunk21_ok : checkIntervalChunk 21 iChunkData21 iChunkLen21 = true := by decide +kernel
private def iChunkData22 : ℕ := 0x71500003e3900502fabc7d69a0a06fe203cfd00346f3f57c24806aaf758bc246127100003b46801a6ed2f7adf7068ee9ccb8c1e1e1300003852f0346e30837e9801a6dfa6777d5050edc44b5cc918bef09235cae1082e66a755fc04d6d8e374f450832d5823343e0362cb60720000be6d2217193a0392c140af784084ac4a06f0c301a6ba822e34a10b2c8002dc800836bde16d5cc0346b7236cf12035eb3c4ac19824a6cec0aa66c06bead08299300be6a9aa6778805029f9226a1a065298d8a487e099a9c356487c1da2b0666485804d6957c641c701a68ec46345903628b68a203401be84b220c1201c681575fea725faa64c9fe6525faa2ef5f0fb18ee92201e3b8039e7aa25dd2013ee880d5cfa70d467dfc9c24a07f677481bb9c067670949a786050669e219372104673ee58cb601a65c8016b500b92633095deb0b665fd85508d01c652795433620f66d3b52efb0d3a55d0921ca107e5928521c61f46668951af803224874914780eae4f221006a067a451e4f9c7018234720cb1e084e3b1c8cb1b11d23e724b06a16ca41c80a9b8105237c749c740376272008f302e124bcb47433159e311d46dd9176e2dc8859e4050219d20535604ee167f4460c1df22a74431f801a60c8802b7c0836132c82b7908360fda41e321d8623cc4176a1bfa1d2540386200c207880000094e093640000060605e4800000296029340000
private def iChunkLen22 : ℕ := 79
set_option maxRecDepth 20000 in
private lemma ichunk22_ok : checkIntervalChunk 22 iChunkData22 iChunkLen22 = true := by decide +kernel
private def iChunkData23 : ℕ := 0xcd00003fcac044700003eeca050eff2b7e7e40ae700003d3080baafbb4bbe570362f1527b77206b6f4c83b770137900003b00f050eeddcba2b1031aea6779bc813eef83e78de30542e008b6b671106e6f2356a40182d5ac74fc9129ae37d741ec01a6cec57342e1256dc947265304eecb523189601c6c46cb0acd06aac7df703e7035ec0fa6f62001bebd882ef3c1c6ad9202ef18050eb3336b825052aafc22aa6201bea8e0a9ca1129eb6a4a8ed12db6d238a8e85050ea5706811f0332a20027a4003769e9066c82036e90d3635920f9e9b20a2eab034a8d64a27d804ee89f661343018e831a6058d084e86881f7d4193a94421ea0601ca78d21dc6e05667c3f5dc6d036e71f89ba30113e7fac9ba240a1275655ac7c04ee6e8c5a5a75182ba1659db1051a6b20197f8317297b15979001a6644898a4b03465d721681c01ca5332545f4087e5a07545f1176e67b453f08088a569c93849125660dd5383d5f02ac5152ff103824c5e523d20d724fc81088001ca3eb94f413050642220f4120ba248f48f40d0b92458b4e66b035e37e84d20001c62a494a256051a2db08a25512463b508a247036e26e208dec0f1a31184871501a620148798501a61cae46bec0b9e237b45e4e034a15e2449f203460f1742ec801a60bb2027fe01be084d41a6b018e04e880cd9104e127c80604335634800000018961948000000194018440000
private def iChunkLen23 : ℕ := 79
set_option maxRecDepth 20000 in
private lemma ichunk23_ok : checkIntervalChunk 23 iChunkData23 iChunkLen23 = true := by decide +kernel
private def iChunkData24 : ℕ := 0x1c6fea23f376032d00003f370032d00003f36c04e700003ec6004f500003ec2806b6fb197d01f0b9d00003d0010506f790bc90f0362f4087c20001caf0803baf001cadedb7745f08bae5e97745c0346db54b5f381292e970b581d01a6d0c273bfd08aad7ce73bfa1492e262334e01eb2ecf8734ca31370000334820392c9b7718c804eec632303aa06b6c2ad6ee8f01c6bba46e7880382b49c6c4621b7acd3cac4420da6b8202a840147abf28aa836052aad956a141050eaa12293360f3ab118a852331b2d448284c40a36a68f6701c01c6988665b1505069c0825b140a069504a2a00196a9f8a614e50f6a9183606f606ee87009fffe0dee8e021fff823aea30c9f8c906e683805f1ff050e80001eb0013128a815dcf406ee79009c8060a2e75815ac0e0a366b04982240d9a6e8358221110672021821c087e678657b2a0376608a5743208925d0c9514b036e561214a54164664081355406da529552e6f0f76598f5276e06e24b9c5128f0506482010b9811864f188f6a8034a3dad4e8c841727c804e814089241288e1cf0f8644a44d3dd06da3a320ccf001a6333c8c5fd050236b74c5fc0c0e2fc248e59034a25548876c084e28ce480770baa2c4808074035e1ae945dc20a361e6204fdc01a613f8448f0052a1770848ef035e1080034200362061940a88215a21db400000cec0d0840000096c09908000002a202a200000
private def iChunkLen24 : ℕ := 79
set_option maxRecDepth 20000 in
private lemma ichunk24_ok : checkIntervalChunk 24 iChunkData24 iChunkLen24 = true := by decide +kernel
private def iChunkData25 : ℕ := 0x23500003f78803dd00003f020057500003e924057700003e91d052afc177dabc01c6ea14ba11f0716edae799eb11d2f87cb99e00c5ef148392b41a9effb23929e01bedf49775f308c6e2e23678e01bed48034ad00542d0e872e12054acd50b1fb50392c9b97188816a2dbb0b1145213ae67b7112d1a02d8186f489018ebb5e6e64c40faf4e26c8f2036eb4326c27214dec6222c2600fc2bef4abb3d035eb09cab41c050ea9722904a1492b7c8289100c0ead07681f3089ea5dd673a5071ea248a6c7e054a9eb46655703769b2025e302d2ec28b64f8e050e978c648ba089e93f8a2c1f036e893f616b20c228cd22013e036e821a5fa2001c67e881f2fc134690655f2ed01d27af65e4b50fd685ac9d665036e77649cf4c03466cb15a48206e270421a4800a5273d35a47e0556692098f1f01be6200180e0050e5ae09562514f66590540bb08c65751539ac0f9e5e70539a5050e4ca491d3b0f9e53c210efa03824588107e806e24916507e7036e41fa4f9b214ae50334eb6b052a3e6c8e461052633c54b9c8038230388b2b00dee37520a47814f63adf4963f0c462920072d8117a2cac46bbc036e1af205d9c0a2a1e7d44f6e1136259444f660a4e17674331c114a13dc808a0211a2208800000ff61052400000c720cc80000008ee093e40000056805b4800000220022b40000
private def iChunkLen25 : ℕ := 76
set_option maxRecDepth 20000 in
private lemma ichunk25_ok : checkIntervalChunk 25 iChunkData25 iChunkLen25 = true := by decide +kernel
private def iChunkData26 : ℕ := 0x18300003f9e00382f7203cdd00aa2fe78bcdcc01e2f3747c6790556efc8ba91d120efacc7a1bc01c6e87239a720382e4c7784720caaec1d77d1701e2dd7276e7401bed9c835fcc0caae11cb511f0716d274b2c8601d2cb22325360902c7796f94d01deb8d86dc11171acecb6dbfc0aa2bc802c620135ac0286b02b18dac3d0aa8d401bea694a930508baade22930214f6b530a7d0e03629f4826e8806e2a2ee66e87115aaa3b65fe61a1eb1896588b01e28d0d62ceb0e2697fca259a03928968a17104d92d61e6161f17129ba260fb311de945760874039282201f9f001c67e7c5f2a901ca7ad89e41b0caa85c45e41501a673921c702204a90b21bf9401ca6fef5b87703a66c4c9a2a8102a773559b5a01c6616657e5506e26508177100aa268aa5770e01be5dc496fcf01c65682152c601d24f40935c1100a5a2352736038244605030201c640c08fbc301e23d214ed460fda4ba04ed3c0dfa48000e6001aaa52e14deae01be32448c1d50dfa39820ac18054a2ea64a4e305562b080966c01c6202f4798208c6276a4797f038218f545562039a1558846f00aba1c92046ec2dee35e341b4e038206e880d340fee11bc405f4231a23cc800000dea0e20000000a400a84400000346034d40000
private def iChunkLen26 : ℕ := 71
set_option maxRecDepth 20000 in
private lemma ichunk26_ok : checkIntervalChunk 26 iChunkData26 iChunkLen26 = true := by decide +kernel
private def iChunkData27 : ℕ := 0x1af00003f927055300003ea2a0c9500003cc40071ef6cf7bd530556f3123b5da0c9afa8cbb5d50566ef557a6e8039aeb98b9f700542e7dc7890701ded8ed75c3e01d2d53234d520cb6dca8b3e6101d2cdbcb2f7d15cae064727f701d2c28e702c53d82fe4a6fac2120aca026dd7c2d26e4202d5c801d2b3a96c7330392ac386a200120abb1b6a1f40542a88028bb00feeaff0a7cc930ced17767c780916a4c866df3039e9d596668801d29234a4165091695eb632890c8e99a223286039e8e7e62b202b36b76222ad83442bed4a234b1b16a110a14c13f22c64821444039e871260d7208fe8ac82060401ca7bf21e85e057a783d5cab801e26d201ad18059e70d45ad17071e696c588131cea7fa7587f5058a65b8980ad2272835c9808105ba6205571e1039e5a9f55bb2056656ec94583035e533a53e2001f64f88136bc265a748893685039e4bd652092058a40c20ece20c9248248ecdd0ca644734de1b037639608d6c007423d114d6bf2b365e520c7b8039a32000b94001c62342085aa159e35b047e3b01e21f93476ef039e1be4860d8120e2aa0860cc038218364522018e626f14349a01c6097f41ea205420d2c81ea1256a2e5041e6b0c4610da40fe801ca02254013b135214880012c059c05d200000
private def iChunkLen27 : ℕ := 72
set_option maxRecDepth 20000 in
private lemma ichunk27_ok : checkIntervalChunk 27 iChunkData27 iChunkLen27 = true := by decide +kernel
private def iChunkData28 : ℕ := 0x49b00003ec6a039efb24bdd5809ff00003d5b20bbb00003ce180d9900003c668071ef7567bee70946ebecb89ab0392e452382140ccae81f76b43075ae085763af1f6af38834cc42a22fef374ca61daaefba745311082dcb8b2e810eaad8ec726ed01dec5f231032124ad520308900946c9bd70104125ecd88aea3c0b02be5cacbf401cab2fe6c46517d2c2276a605126aba9269e7c01d2a7a2296f60eaeaf34a803a01be9c48669903526d1546692701ca94b864b511b8eab6b63c1715daa3d9634932876b6c8234680e8a988022580018e896221dfa051a8d2961df90c7a90f0a0ed91d0ea010a073201c67e0e5f0ac095281d49e19101d272bc9c367090276825b44f01d2676d5962b075a6b3218ea0120e6ef7570741eb27a48168d407425c201526012465fe45343c05ba50d552cc10cca585c52cbc09164d1210eaa41c6859b5068717ba54988f0870aca41ca4da0e02022f020b486389663a88a50b0b1e32c349dfe093a2b414877d2686494f487491f463e080785c039a200007100091623c04697e2a0a458c8693f039e1c404620222de3a4645a5621223684852dc039e14c14440801de110203c8a01e20d4342d8f1b7a278082d730eaa18808260a093809848000005b805c640000022e020800000
private def iChunkLen28 : ℕ := 72
set_option maxRecDepth 20000 in
private lemma ichunk28_ok : checkIntervalChunk 28 iChunkData28 iChunkLen28 = true := by decide +kernel
private def iChunkData29 : ℕ := 0x18d00003f93d01c6fc617e9c6052d00003e9c3107b00003bb4b0772f4a37b3970b3ef8823b3940766f0c4ba41e05bae52a77d7605c6e14cb6e01184aece674f060b2add6f7475e0946d99233fa603d6d1d8b37f0039acdfc728802572e90830970147ad5b5701dc039ec268afa3401debe8d6f27e14aeca202d39801deb2fcac43d1492c6446c42e0ef2bab22ad1801e2a76e696050b4eaf2268e4e03d6a394a7eec01c69fbb6773a0d0aab48277341a42b6d766f7003d69809650c207969be2250c005ba9430a39af0946905861aee039e88a8613420b268c80203e001ca7d221ecda01e275749ce250cfe80f95ce1f129e84d09c66c01c6719e5becc03926dc81a7c80e8a794b5a7c103a6661c9891c01e26247581720eae69f256a6d01ca4f20134d812465a9d51dd6128652f44ff3c17d256c88f78d20e65e720efd403d6382c8d168039a345a4c2201bca4b4c4ba6019e247788b2c001d22cb64ab3510a63bff4ab2b1b9a43a549bd3213a3fd20759c05ae214206e2201de19a085ee10ef225134573905ba120003120238a3088030f41df228e482962039a0a6081a4410d215d04129c1cc41d71400000dd60e3040000066806914000002b402c200000
private def iChunkLen29 : ℕ := 69
set_option maxRecDepth 20000 in
private lemma ichunk29_ok : checkIntervalChunk 29 iChunkData29 iChunkLen29 = true := by decide +kernel
private def iChunkData30 : ℕ := 0x3eefa20bd8c401def6317d0e60f1300003c11505baf2423b16e14eb00003a94a03d6e67678a201eb10000381cc03cee28837a68229b00003716103bede9a76ab201c6daacb62d71312ea64b5af003bed6bf74b4801c6d2d23436e3305000032b8003eecaf8b1c303526fe1071bcf2d86ee536fc8905babf346e54a01e2b75d6d59e1c5ecee56c5d60b32bb48abe1814c2c3202b6381a3ec70c6ae5a01f6a7b2696f407e2ab9ca8f1e0b92af8768f1c01dea3c82874c01be9fde677a501c6980b6585a1df2b3722506803d69039631420f1a9bf4a313a0d469422219ca01f6848020a300b2a8c50a025c03ce80985f2c201de7cb09eaf301de78c95db5601d270fb5bc1f1fde886859cc8059e692e58d5314ae74e217dae058a5d7c95e91168e65481379001e24de892fd9075251cd5280f01f64a045204801e24620110b8186259975011403d6423c4f96221fa61624f93a311e6d148e98005ea3e588e20d03ce36920cabc01e232af4c2f727f255b20b33609622ecc8945901d22326484d51a5a3a7547cfa03921f4486d8c01e21b63465ca039e178204e841646270803ef0095213a1427bd21762aea41fd80b3e0fc08107c078e0800001000b7a0be04000003fa0420400000038004080000
private def iChunkLen30 : ℕ := 71
set_option maxRecDepth 20000 in
private lemma ichunk30_ok : checkIntervalChunk 30 iChunkData30 iChunkLen30 = true := by decide +kernel
private def iChunkData31 : ℕ := 0x1f700003f80001f900003f7f107c500003dfc609a900003d7f407aef800bc0060d76fc007b8040f9af0023801801f6e0083782405cee406778230b96e804b70241732f401770171336ec0376026078edc0a7503b0202cc157285b09aad40f7285807aed012320600f6ad80cb205a0d8ac818ae89301cab828ad8ab0d5ac0202c8b80d5abc246b8cc152ec41c6b8c30bb6b42d6a0ee07e2a83ca811e0fa6b032281180796a04826150135aac376614605ae9c4e6595e05ba9854a49790b4e945b621be01d28870a19d102028478609f0098e8c69609ed222aa442601d814ae90621ea22098280801da5005ea78909ca7501e270a21ba9a0d8a7c885ba9409c274995aabc03d66cab5a2d201de5cd256b5d150268b494ba307e254e7533f305ae50f212c0a18b664be52bf605ae4cfd51c3801e2451450c6805ba490890c67190658dc8fc8303d639388d51403a635454c5482dc260c80c5001c42412008de8093a296c87e39039e21880765801f611c203f261c3a2d5f43f0a201e315203f0201ca0dd142f63098215b342f601a56257a4276a05ce05f04001f3aa03d2c400001cb61d964000018ec19a48000009b009e08000001f6020000000
private def iChunkLen31 : ℕ := 68
set_option maxRecDepth 20000 in
private lemma ichunk31_ok : checkIntervalChunk 31 iChunkData31 iChunkLen31 = true := by decide +kernel
private def iChunkData32 : ℕ := 0x41100003efa00de500003c6f00202f1c23beea05eaf5d17bee90de2fdf07bee401dee9a4b9e75251ef9e0b4d350baadd7a7454405bad15232cfa0d72d96cb2cf5156ae18832cec2306edb3724ba0d5ad55f71cc301dec52c70c980f3ecd456f4490d3ac938aec33078ec1202e4202a7ae5966e3e60202b908adc0b05cebd146dc0a461d00002dadf0202b4fd6cbde099eace768b31115ab0f227b0203cea0c8272f80d8aa8dca6adf0ba2a4d2662ce05ba98b4a4a9905de94ab63a750da69cbe63a7005ea90a222a5205ba84885f9ef0d768c995f9ea03ce80801f1e001f678709d9b3172688909c17603fa6c5b5a1520f9a74695913103fa644e5812007be68549811e0f9a7062181181b6e7c78581080202604817914020e583c958e705f25c42558e60d8a5437518930b9250321108c03fa40200f0700b9648288f06c03e63c1c4e06203be34154c048153244244b8331cea4c2d4b8260d4238188a83101de280c8982d0b9e301209024097a2c0f4882105c620080681401de18048580f0b921c0644004021e0800818010baa100200ffc22b6240a4000013821403400000bc20c014000003d6040040000
private def iChunkLen32 : ℕ := 66
set_option maxRecDepth 20000 in
private lemma ichunk32_ok : checkIntervalChunk 32 iChunkData32 iChunkLen32 = true := by decide +kernel
private def iChunkData33 : ℕ := 0x3d00003fefe024b00003f68103eeffc0bee8401e2fba17e64601d2f3637c54f0a12f7823b4d2161f00003a42f084aef44b9c1e01f6e2ea7836d09faeb267836a0bb6e70836ab8098edeccb520b09d6d275720b50db2d692320b203beca3c71880156adaaf7103903fac6203081013c6ce58ae7280da6bde8abe21115ab9cd69d4a1b46c204695080bf6a9626744e5f0500002727211baad7ca6c1503ee9d14a63ec1972b19765ba51d6eb5b225b9e0b9e98fb632be138ea12e632b6099e94e222a8e23a2a5482017807e284801f140159e90c95e90415ca88985c84b19c68cb09c84507e278395c02b11ba80685b7f50d8a7422197460b92700b58f1c07f667de57ec71ba67c5097eb003ee5b9c95e1c0c1a63c815e18062657875459d101e5fb253d6d1be66bf493d5c01e24f5d5354b05de43200f4080f9a4b488ebda03d63af88db940f9e47344db8d1f6653720cb2801f62ebf4b2d70c1a36e54aaae03e62aac89a6819ca3f0c4922f03fa269a48a2001f62288081fc1b6e32d20593405c61653440e50d721e76440e005c61242030a2021e0a208206101f606104102019b21a64800000e160e314000001fa020000000
private def iChunkLen33 : ℕ := 67
set_option maxRecDepth 20000 in
private lemma ichunk33_ok : checkIntervalChunk 33 iChunkData33 iChunkLen33 = true := by decide +kernel
private def iChunkData34 : ℕ := 0xbf00003fcaa049d00003ebec049d00003ebe903fafd137e39203eef8e4bd2d80adf00003d1a00836f0883a0b0081eec5a78ffb081ee3ff76e930dfae82cb6635080edba574d2f03eecf2032bd0285ef4b672b9f022acaf4723790e6ed34c712c5129ad778b12c11a9edfd2312b60416c6c8b0a7405eaba476d01c05eab61cabf730fb6be722b71807beb1f26a67705c6a574a7cd909c2a99e67cd72192c29d67cb604129d22263e407eaa14b663e3020298f965b9319d6adc824adc080e8c80210c005ce84309f7d503fa7be21deec0f8680095bdb117ba88585bda7020e6f6e5b56c256a90a85a4a72b6a94d099c4c05f26b481943c03fa672258bf209c262fc9627b03d65ab215a341d867394951cf01f65268941590fb65ed753909273a77bb538df0a124a200ff180e264e444ff151a56568d4ee7904163db54e648020e39920de0203e6356f4c5320412314c8b4a803d629080939805f224e647ace27da41d8861d609d620c4859c303fa1882051843c0245fc41f9003d6080000f800fd6146140f79020203e0407412af42d2a400001b561ca3400000f401040800000b660c2040000
private def iChunkLen34 : ℕ := 65
set_option maxRecDepth 20000 in
private lemma ichunk34_ok : checkIntervalChunk 34 iChunkData34 iChunkLen34 = true := by decide +kernel
private def iChunkData35 : ℕ := 0x40b00003efa1081900003de9e0a2ef14f79ad80a2eed12389e61c770000389bc03e6e498b8170185ef9ca7815f0a16e8d5778f5060ae05c76807246efe0835f68060adc2035718225af58cb46072e77000033d350a36d7e47353b0a12d3a8b244f0836cf6d71bdb0836cb3230af00e6ec6f76e0a601e2b60e6cfc50202b1d4abedf0c3eba482b668107ebe826b6651862c2bcaa576020ea96229d1603eea0f0a72e007a2a529672df0f9ead9b672d9020e9cb866a7006269880248b008129010a1e86143e8bd95db140a127f349d2b1021a72925c1dd063a6e5c9a0311a7e836b5a01d207e87a2197a816527afe58f4f146276c8186e80a066a2757e88080e65f21762003ee5520143b008125954543af430a944853ac101f64885519ae1dde61bd508c603fa44521007c05f23bec8d683041637ba4ce20020233880c5bc1daa50ec4c5a0021a2b248a42f19ca401f4935501f622c2082a604161e914698213fa26f3447f41c3a2f56447e837de4cb88479e0c0e1a608373c02020dd042ee1060a120002ee00fee1630415bd58d85d8880000090a09a08000004fe0571400000144014200000
private def iChunkLen35 : ℕ := 65
set_option maxRecDepth 20000 in
private lemma ichunk35_ok : checkIntervalChunk 35 iChunkData35 iChunkLen35 = true := by decide +kernel
private def iChunkData36 : ℕ := 0x232fa057df7b0c7afe523c5ac1066f5b8b921a0e6ef16c78985021ed7a775607125ee8d4755fd1066e488b4d6a022ad35cb44dd1ad2ed20344c814c2e03d72b140c3ec67e6e684063abdeb6ddf5022ab5596ccd31ea6cf126bb951472c234ab314020eacc86aa900626b110aaa8f01f6a8802997001c6a438688511636b9a228842022a9ff0a7733021e9762254fa063a9ba9654f949badbf223ab00602931b632c402328a8e621ac0c468ed4a08044b62cac81edbc0a4e82025dd4f0e6e86481dd4c08367dbc9d4c607ea75321b2a00c2e79775b29e084a686457f6f020e5fdc576e9080e642016e6010426ca896e5a03fa5b9895d54020e5755554ce1a3e70ed554b9021e5312143c210424ecf4f711120a4a8c8dd85044639848d50c123a42080bb7c04122880891000c0e3102090fc248e464a47fd826d23dc645556084a1bc044d0306261780844851492244043bfc269235434335d147a200002b0026922cc14116801f602464009c11f01341400000dee0f020000009f80ac34000005fc068480000
private def iChunkLen36 : ℕ := 60
set_option maxRecDepth 20000 in
private lemma ichunk36_ok : checkIntervalChunk 36 iChunkData36 iChunkLen36 = true := by decide +kernel
private def iChunkData37 : ℕ := 0x46d00003ee4a068100003e5960a5efdc47cb7b0a12f968bba0f12d500003b1500c3ef50d79fee1701000039fb60416e7fcb8e880e6eec5777466043adf4836bb8022adaee763050c92e3a275a4e234ef0b232eb2060acde231d72043ac989714c20ea2d23b70c0b12aad694b0c07020eb8286d7f10ea2c530ad7eb0836bc802cf4010bec0d86bddd084eb3d0aac86022aab222a3da0832a6cb6787706269e1e65e73107ea274a446a020e8cc762a7210be99c8221c00236841d607cb084a88721ff20129e911c9f66f08127fc89dc7e1efe95725d3bc020e6e789b13b0c8277201a89001f66a2559fee023665d218ea210b272cc585f518be7b74585eb043a617f574b204125d2c9636856deaf79551440a0658da5383207fa503651e4b123a54881045c0a2e47934f320124a4be48e1d70a2e3ef14d09d105243420c7f80c5e3aa08b6bc03d62db04a582104e36504943d0e3e320008ba00412251148308106629608608a02021824857f50a1620c2057f2107e1c7342ce102360b3a4244d021a06ec813170c7a0f8800a780202029f401e212b213d6401d8
private def iChunkLen37 : ℕ := 63
set_option maxRecDepth 20000 in
private lemma ichunk37_ok : checkIntervalChunk 37 iChunkData37 iChunkLen37 = true := by decide +kernel
private def iChunkData38 : ℕ := 0x39300003f0c4079700003df1e043af7c83cd780bd300003cd710412eef4baa2c0a36f35e7a1571492fc327987c043ad480340600aaed8e87378e0446d01872ec20202cbb0b25f3130add50b25e9021ec2e2302ba0c92c7496e84e0656be7b6df842c12e6222df4e3262ea8b6d671066ab1482aabc0e96ba14aaab70412ace26a1f20e6eb5ae69921387ae1b9698cc043aa87ca905c022a9b4d6646b0c929fb224a0c12e2a4176413e0c2296e8a26ec0e3e8e201fb080c7a89bc5f244088680f55e0bb0c8e85589e0b81d1e92845cf1a0ea2782f5a356022a598215d46108266a65547d022a552154bc3212273cc942e214de5de351ff4021a48001174027766f6a5171334427c92116f2020e43a0505c10e9e50c0905bb1f2a6244905a508863ae14c88b193a4c604c87b10e23f408b70a3a426b080b6b0084e32234a5970ca636820a594066e20aa468760ec22966468710a521c4c8458b022a067c411381f6625080111c27aa2dc48110b084e0ad88087e16ca17ef4000012ca1392000000e760f3540000020a022000000
private def iChunkLen38 : ℕ := 61
set_option maxRecDepth 20000 in
private lemma ichunk38_ok : checkIntervalChunk 38 iChunkData38 iChunkLen38 = true := by decide +kernel
private def iChunkData39 : ℕ := 0x82300003dcc7082b00003dcad0676f970bcaef020ef0803b9100ea2fde97b90a129f00003b0140892ec0878c630652e790b83751d79000038231084ae319768ab020eda2b75fbf021ad13e73c0c0892d5b4b331e25faf4f8732f80466ccc832148084abf676d9f32632dea22d9cc1502c3dcab6441b46c8526ad530232a92029b980eaab67d69b92088aad94692af5cc30000276b6022a9bc56662e0c7aa4ac65d44022a9752254620ec2a038a42910eaa92df60d36087e89fa60457045a7ca49e0cc4162baf21d772023673c21c626135a85881c61c08ba78335bd431e0e8e6c9bd2c3fceb2089bcd4088a6f51599bf19ee8116599af063a667057f1f14fe6ae0952b8020254b1549e60412504212f4c10d25d9052f4514c6620012f40020e42f6502fc06764764902fb0eda4bd34f13e1b8e59208f12f043a3a1a4d6b2088a3e880d6b0043a35ac8c4fc02022865498bb0a4e313f498b8047223f887e3010d22cd206c780aa21f8c451f6084a16b4437730c7a1b20037700cb60ddd4026e10be12488026a090809720000004e0050740000009c009c80000
private def iChunkLen39 : ℕ := 63
set_option maxRecDepth 20000 in
private lemma ichunk39_ok : checkIntervalChunk 39 iChunkData39 iChunkLen39 = true := by decide +kernel
private def iChunkData40 : ℕ := 0x19700003f980019d00003f976043afe623e76c0c6700003cc3f0466ec4839f081196f554b8cea0676e33cb71d11352e7c274da124f2f9db74d870656d5ad73b980edadeb773b93312500003323c0cf2d128b0e6c157ada3230e64022ac39c7056931bef0ce6f3191352c8202cf3817bacca46cf331526bf18aa21c0caab18f6901c0b029b04a3f0324a6b61223ee208d2968363603022a8d8162d032072ad0ca2ce71c42a40821aec1e629f865ffe837eeba955ffac021a77009d303063a7b805d30214f689009c9f812ee84805c0fc35aaa88a5c0b8220a92021b7e8089272815a60b03fa5c0815e28021a578a5552d0ea2608654331131265049432d173269835432806764a1210d5a0ee64e8f4fb63045a41188f27035126e020d73a063a33a44b3aa045a2aad498c808aa2f28898c61fa6459548fb608862632074f0618e8000062002caa3c9c4360e156a21b742d46113e18c241b652ef6382001b30023606db4127a0f161448012744f22530c800001c281d3c800000f480fce400000b140b54800000258026200000
private def iChunkLen40 : ℕ := 61
set_option maxRecDepth 20000 in
private lemma ichunk40_ok : checkIntervalChunk 40 iChunkData40 iChunkLen40 = true := by decide +kernel
private def iChunkData41 : ℕ := 0x24500003f5c8024700003f5c0025100003f5a006af00003e363021ef8dd7da4b0892f448bac7e15b2fd7239a24021ae68c791091c5500003872e0446e1f8b759417eaefb475a1317f6eb20347c80d76dd6573eae066ed43f7358c13ded8d2310f20f1acfacafeaf0cf2cb1a6f58e021eb4422c7e6068eb8d36c7e5115abd64aac7a0232a690691200cf2afb1687fc22d2c1f6675a12702c6882759806769d7065a62045a8fc222ccc08aa945162ccb021e86a4a11751c2ea200211601bfa98e09ecef04667d881e3e8088682165e3e7115a8b335e3e12f96ab209e3ac022a78fa5dacd066e6fdf5a42d0aba746c9a42b020e5dac56d980236592015b68021e5494549391a1e66c552de3022a46f2112b226ce6b52109740236426750087227262388f752043a34c80c0f808c639524c0f70232303e4b7e526da500889c84089e2bb488a860892272b478631e4a3ddc8784c066a22a206f52066a1e1945d30021e150844b103a124b7d43895021e0bf8426d117ce1990800000f2810800000006ba07708000002b402e940000
private def iChunkLen41 : ℕ := 61
set_option maxRecDepth 20000 in
private lemma ichunk41_ok : checkIntervalChunk 41 iChunkData41 iChunkLen41 = true := by decide +kernel
private def iChunkData42 : ℕ := 0x466ff923ebbc08d2f64cbb41e169b00003a10813defaef7984b020edf237734a13b2f1aa7734008d2e3c4b6a060466da8235784280f0000357482a4f000034e0c1e86e86671fe8024ac36070441068ec800304400236bec0af1c3114acca06e87d2feaed082e848447b00002de740472ba216d608293ed140a952f2d9ed5e1695250f3eb0e3682de0aaea7a66706a0aa2a30825df41346ac44a5ded1e1ab582254a40aba9e6a64b7f02328bf56269b119699cca1d5a15da90921e604046679845d3a2117a7e201aec00aca74e89a58f021a6717593270aba6bb2180ba0656627c96e53020e594815bec3ef6952f5491c339e87589400a068e54ae5371e0466501492dec02324b7b524ba19d65de2509133c5e82bc508c3021e42494fff3089246e20f6c03c5e704d4bf3f06562b50891b5020e222207f5a1346348007f5013122fe846cf50cfe18f482cc4022a0b324239d17d21d8b41138360a3db0810f90476069c8081c35ce391840000248a26b94000013a8145e400000f7c0fc8000000216020740000
private def iChunkLen42 : ℕ := 60
set_option maxRecDepth 20000 in
private lemma ichunk42_ok : checkIntervalChunk 42 iChunkData42 iChunkLen42 = true := by decide +kernel
private def iChunkData43 : ℕ := 0x466f2003b54008d2f6b07b53f13cb00003abd71cef00003864a1d2afb60b7395143eed50760e50236d5e4b4e3508bada93744d70f76df4233b760476d13673220165ae3f1732141cfae8a0b28af3569000031e77024ac32cb035706b6c7da70356021ab9d22ddee1a7acc882c1d01636be7f69c7406b6abcc693270f92b5256932208c6a7202772008d2a274664730472991d651c80d8a9dc8a3f1823a2b078a2c520b2694722231a022a81c81fdcc117e8fc75f471023678749d87f08927d1e5cf2b273a8b1c9847804726128572000d466a79571fc067a57d8543720aee5c80143701ece6f2213a0c349a8672539dd256673cb530b20202453b50b9f13ee49e20d3ca30ce65d08ca4c021e32a24c13d1cd64e894c128255e53308ae8304462dfc8a55c09022957480330236200d476eb08ba24b206da0043a1220035f036e64094819cd0b2a0d7c4078b184a1b688077f37063bee40740344c37480000015c416c440000087808d8800000418043540000
private def iChunkLen43 : ℕ := 57
set_option maxRecDepth 20000 in
private lemma ichunk43_ok : checkIntervalChunk 43 iChunkData43 iChunkLen43 = true := by decide +kernel
private def iChunkData44 : ℕ := 0x36300003f19b036300003f19906b2f54a7b8b60b32fa083b8b413defec67a5b8154b00003a4f00b3ef08cb92cb19a10000392aa207d0000375e20d8ae7123636c0232d420347080f92e255747022dbf000033d20022acf64734191f2aebcf72a8a1aaadd98b04b60b5acaa8afb4f1882d8dc6fb430b56c1322d57a147ac5ed6c28a0902b7bcab91e06aaa98e689de045aa4d4a806c0d46ae48280681aaabc776805b023296a965133066a9b622513220f2b30263e3504b28d38622001636a01b621f40fa691f0a05ab068e83c85f2d20aee88801f2d0026675a21cd1a14267f109a75b143e7a59594820b4e6c34981b106be62c816edc168e70eb565661442677e5492808c654a752cf3021a4688910b908c64b3d5074f1a7a595c8f46e15ca4ff20e1a40236386c4d849256a5e124d8250cfe41d44cede04a233b88bc141aaa3d20083a00b2a2a5207a4a0b02259f4678108c61c3a44b5706b21788041f4022a0e2482f2f021a097341c6a1a2620ec812f60f3e12d6409a02c462f054000004a404c2000000014001140000
private def iChunkLen44 : ℕ := 61
set_option maxRecDepth 20000 in
private lemma ichunk44_ok : checkIntervalChunk 44 iChunkData44 iChunkLen44 = true := by decide +kernel
private def iChunkData45 : ℕ := 0x20900003f7b6046f00003edb20b0100003d15b024af1f23be3208baf6bd7b49b0496ed277a1720482e85cb8e480b7ee39275e620496d9fe754d20902dec8354d02632fb88b4b1b0466d06b72e8806dac6d96feb01256cba22e1f80476b8802cee00fa6c210ac54b024aaef0ab23311c2bd486a89d288ad534aa87c0f9ab3b868bf404be9bd4a5c380db2a09b6491c04a29248236080926970e636071daaaa2962c6804467f321e9b40fa688bc9e0252afaa5621dffe04767a6d5d6a21a7e8d825c37f026e70e45ba0802366c201a6f8185e83f75a6e90b1e675c56dcb0b2a629895abf048259121513c285e75a892b000d76544f5181c0d5a4f8c90514047241464f21208d246080f2101f665dd54f1fa023633020c2860b023c848c2830b3e2e414897d04661b4045a021f7637c3459ea11f224c0446fd049611c1434081d0e200000480465c4aca40000276a298080000154c1680800000c5a0d020000007dc0843400000378038480000
private def iChunkLen45 : ℕ := 56
set_option maxRecDepth 20000 in
private lemma ichunk45_ok : checkIntervalChunk 45 iChunkData45 iChunkLen45 = true := by decide +kernel
private def iChunkData46 : ℕ := 0x47900003ec200926ffe23d8c00482f630bc560149b00003a7b71246fb0979e990232e7a8794f106beec80394f006e2e2d0b6e352692f158720a806e2ca9e70d731912ddf970d650476c5c8303c80da6cf74b03c4024ac0f26fa1d06b6bc1cad37104a2b7476c9c8248ed9222c9a8021ead9d6accb0b56b27229976022a9f20272d83446d44b672960f9aa3f464c3506ee90a5625a1049686ff608b20266822c9ff0d14ae95789ff0309167d5a5ced726da9a4c5c511388aa8c89b1a1091673b65a84b04726542181c40b3e6a135782006e26071564e004965ba095b4009525200121800466486090e4416de56d04fafc4b3a8bd20f0e204b239f34d49219064d304cae6049635248c158421a6ee48a41b049626ba487b21d863ec207e02021e1d1f46ae2143e305646ad804ae185204e145fce788804d38100a21ec84475027a0eb8831491fde2b8802798021e052000ae8100a138540ae23fe8439140000092a09ec40000004e005440000
private def iChunkLen46 : ℕ := 56
set_option maxRecDepth 20000 in
private lemma ichunk46_ok : checkIntervalChunk 46 iChunkData46 iChunkLen46 = true := by decide +kernel
private def iChunkData47 : ℕ := 0x21eaf082b25c0b92aa26677c704aea06366e08047296a16470209269b8224700024a91c0a3d410446880020c80024a79615dbc614628ce05dbbc100a7e409b4c907166ac498ddb14ce748217a5a124a6fa3570a144c6a544970380b26610815374026e526f54002022a4d9212c8e071e43d88f2370dfa48b54e87c1b8e574c8e86e2faa65e64cb224b6283204cad104a235444c1a2021e30688b7eb022a26b20911206e22b8d4911116ae3a20087503b4e5c2a4739e02661822456d40df621d744d1c0b9e1cfc8436904ae1348039b8026e0e6e43005022a04bb4093a3ba43efc4000008fa099480000
private def iChunkLen47 : ℕ := 36
set_option maxRecDepth 20000 in
private lemma ichunk47_ok : checkIntervalChunk 47 iChunkData47 iChunkLen47 = true := by decide +kernel

private def iChunkTable : List (ℕ × ℕ) := [(iChunkData0, iChunkLen0), (iChunkData1, iChunkLen1), (iChunkData2, iChunkLen2), (iChunkData3, iChunkLen3), (iChunkData4, iChunkLen4), (iChunkData5, iChunkLen5), (iChunkData6, iChunkLen6), (iChunkData7, iChunkLen7), (iChunkData8, iChunkLen8), (iChunkData9, iChunkLen9), (iChunkData10, iChunkLen10), (iChunkData11, iChunkLen11), (iChunkData12, iChunkLen12), (iChunkData13, iChunkLen13), (iChunkData14, iChunkLen14), (iChunkData15, iChunkLen15), (iChunkData16, iChunkLen16), (iChunkData17, iChunkLen17), (iChunkData18, iChunkLen18), (iChunkData19, iChunkLen19), (iChunkData20, iChunkLen20), (iChunkData21, iChunkLen21), (iChunkData22, iChunkLen22), (iChunkData23, iChunkLen23), (iChunkData24, iChunkLen24), (iChunkData25, iChunkLen25), (iChunkData26, iChunkLen26), (iChunkData27, iChunkLen27), (iChunkData28, iChunkLen28), (iChunkData29, iChunkLen29), (iChunkData30, iChunkLen30), (iChunkData31, iChunkLen31), (iChunkData32, iChunkLen32), (iChunkData33, iChunkLen33), (iChunkData34, iChunkLen34), (iChunkData35, iChunkLen35), (iChunkData36, iChunkLen36), (iChunkData37, iChunkLen37), (iChunkData38, iChunkLen38), (iChunkData39, iChunkLen39), (iChunkData40, iChunkLen40), (iChunkData41, iChunkLen41), (iChunkData42, iChunkLen42), (iChunkData43, iChunkLen43), (iChunkData44, iChunkLen44), (iChunkData45, iChunkLen45), (iChunkData46, iChunkLen46), (iChunkData47, iChunkLen47)]

private def hasInterval (c idx lo hi cnt : ℕ) : Bool :=
  let p := getAt iChunkTable c (0, 0)
  let e := getIntEntry p.1 idx
  (idx < p.2) && (e.1 == lo) && (e.2.1 == hi) && (e.2.2 == cnt)

private def checkWitBlk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | cur, data, rem + 1 =>
    let k := data % 8192
    let q1 := (data >>> 13) % 32768
    let q2 := (data >>> 28) % 32768
    let i1 := (data >>> 43) % 1024
    let i2 := (data >>> 53) % 1024
    let lo := (k * cur + 1) / 2
    let hi := (cur * cur + 1) / 2
    let c1 := lo / K
    let c2 := (hi - 1) / K
    let okInt :=
      if c1 == c2 then
        (q2 == 0) && hasInterval c1 i1 (lo - c1 * K) (hi - c1 * K) q1
      else
        (c2 == c1 + 1) &&
        hasInterval c1 i1 (lo - c1 * K) K q1 &&
        hasInterval c2 i2 0 (hi - c2 * K) q2
    (2 < cur) && (0 < k) && (k < cur) && (lo < hi) &&
    smallPrime 127 (q1 + q2) && okInt &&
    checkWitBlk (cur + 1) (data >>> 64) rem

private lemma checkWitBlk_sound : ∀ (rem cur data : ℕ),
    (∀ c idx lo hi cnt, hasInterval c idx lo hi cnt = true →
      ((Finset.Ico (c * K + lo) (c * K + hi)).filter (fun t => (2 * t + 1).Prime)).card = cnt) →
    checkWitBlk cur data rem = true →
    ∀ n, cur ≤ n → n < cur + rem →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n))
  | 0, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, cur, data, htab, hchk, n, h1, h2 => by
    simp only [checkWitBlk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hcur2, hk0⟩, hkcur⟩, hlohi⟩, hqP⟩, hokInt⟩, hrest⟩
    by_cases hne : n = cur
    · subst hne
      set k := data % 8192
      set q1 := (data >>> 13) % 32768
      set q2 := (data >>> 28) % 32768
      set i1 := (data >>> 43) % 1024
      set i2 := (data >>> 53) % 1024
      refine ⟨k, hk0, hkcur, ?_⟩
      have ha2 : 2 ≤ k * n := by nlinarith
      have hab : k * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n (le_of_lt hkcur)
      rw [primeCounting_sub_eq_odd_Ico ha2 hab, sq]
      set lo := (k * n + 1) / 2
      set hi := (n * n + 1) / 2
      set c1 := lo / K
      set c2 := (hi - 1) / K
      have hKpos : 0 < K := by decide
      have hlo_ge : c1 * K ≤ lo := Nat.div_mul_le_self lo K
      have hhi_ge : c2 * K ≤ hi := le_trans (Nat.div_mul_le_self (hi - 1) K) (by omega)
      have hcnt : ((Finset.Ico lo hi).filter (fun t => (2 * t + 1).Prime)).card = q1 + q2 := by
        split_ifs at hokInt with hceq
        · simp only [Bool.and_eq_true, beq_iff_eq] at hokInt
          rcases hokInt with ⟨hq20, hi1⟩
          have h1 := htab c1 i1 (lo - c1 * K) (hi - c1 * K) q1 hi1
          have hlo_eq : c1 * K + (lo - c1 * K) = lo := by omega
          have hhi_eq : c1 * K + (hi - c1 * K) = hi := by
            have hc12 : c1 = c2 := hceq
            omega
          rw [hlo_eq, hhi_eq] at h1
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at hokInt
          rcases hokInt with ⟨⟨hc21, hi1⟩, hi2⟩
          have h1 := htab c1 i1 (lo - c1 * K) K q1 hi1
          have h2 := htab c2 i2 0 (hi - c2 * K) q2 hi2
          have hmid : c1 * K + K = c2 * K := by rw [hc21]; ring
          have hlo_eq : c1 * K + (lo - c1 * K) = lo := by omega
          have hhi_eq : c2 * K + (hi - c2 * K) = hi := by omega
          have hlo_mid : lo ≤ c2 * K := by
            have hlt : lo < K * (c1 + 1) := Nat.lt_mul_div_succ lo hKpos
            rw [mul_comm] at hlt
            rw [hc21]; omega
          have hmid_hi : c2 * K ≤ hi := hhi_ge
          rw [odd_Ico_split hlo_mid hmid_hi]
          rw [hlo_eq, hmid] at h1
          rw [add_zero, hhi_eq] at h2
          omega
      rw [hcnt]
      exact smallPrime_sound hqP
    · exact checkWitBlk_sound rem (cur + 1) (data >>> 64) htab hrest n (by omega) (by omega)

private def wBlkData0 : ℕ := 0x7c000000da0f70007d0000002e0fa0007c800000260f90007b800000260f800079000001820ef00078800001660ef0007a800000260f50007a000000520f3000798000002e0f300077800000da0ee00078000000860ef000770000005e0ef00076800000260ef00076000001460e8000740000020e0e200073800001e20e200075800000520ea00075000000520e900071000002b60da00074800000220e800073000000520e60006a0000067a0c000072800000520e4000718000007a0e2000720000002e0e300070800000860e00006d000002ce0d100070000000260e00006f8000002e0df0006f000000520dd0006e800000560dc00068000003ce0c50006d800000ca0d70006e000000560d90006b000001820d00006b8000012e0d10006c8000002e0d70006a800000e20d10006c000000260d5000688000013a0cd00069000000ce0cf000698000007a0d0000670000018a0c8000678000008e0cd000650000020e0c300065800001a60c50005f000004be0af00066000000a60c900066800000260cb000638000012a0c300064000000b20c5000648000001a0c8000620000012e0c0000630000004a0c500061800000da0c0000628000004a0c300061000000860c000060000000920bf000608000002e0c10005f8000004a0bf0005e000000e20ba0005e800000920bb0005c8000016a0b40005b000001d20b00005d000000b20b70005b800000d60b50005d800000260b90005c0000003e0b70005a000000e20b20005a800000920b300058800001460ad00057000001a60a9000590000006a0b1000598000001a0b2000580000006a0af00056800001160a900057800000260af000530000020e09f000560000009e0a900055000000e20a600054000001120a400055800000220aa00053800000ce0a400054800000260a800052000000a60a300050800001a609a00052800000220a5000518000003a0a30004f8000012a09b00050000000c209d00051000000220a10004e000000da09a0004e8000007a09c0004f0000003e09d0004d000000860990004b800001120940004d8000001609b0004c0000006a0980004c800000220990004b0000005e096000498000009e0930004a800000220960004a0000001a09500049000000a6090000470000012a08a000488000005e090000478000008e08d000460000009208c000480000001a08f000468000002208e000458000002208d0004480000076089000450000002208b000438000007a086000440000001a089000430000002e087000420000007a084000428000003e085000418000006a0820003f8000015a078000410000002208300040000000b207c0003c8000015a0750003e000000b207a000408000001607f0003f0000003a07d0003e8000001607d0003d8000001607c0003d0000002207b0003c0000002e0790003a000000e20710003b8000003a0770003b000000160770003a80000016076000398000003a074000390000002e073000388000005e070000378000007a06e00037000000b206b0003800000016070000368000007a06b0003400000112063000358000005e06a000360000002e06b000350000002606a000348000001606a000330000006a065000338000003e06600032800000520640002f0000016a0570003200000016065000318000002e063000308000008605e00031000000160620002f8000005605e00030000000160600002d8000008605a0002e8000001605e0002e0000002e05c0002d0000001605c0002c0000003e0590002c8000001605a0002b8000004a0560002a8000003a0560002b000000160570002a0000001a056000298000000e055000290000002205300026800000d604900028800000260510002800000016051000278000000e050000270000002e04e00024800000920470002500000056049000258000003a04a000260000000e04b000240000000e04a0002380000022048000228000003e045000230000000e0470001f800000ca03b000220000000a045000218000000e044000210000000e043000200000003e03f000208000000a0410001f0000000a0400001e8000000e03f0001e0000002203d0001d8000001a03c0001c0000005e0370001c8000002e0390001d0000000e03a0001b800000220380001b0000000a0380001a8000000a0370001a0000001a035000198000000a035000190000000e034000180000003e02f000188000000a032000178000002602f000168000003a02d000170000000e02f000160000000602e000158000000e02d000150000000e02c000148000000a02b00010000000ce0190001400000016028000130000002e025000138000000a027000110000004a02000012000000160230001280000004024000118000000a023000108000000a0220000d000000760160000f0000002601d0000f8000000a01f0000e8000002201b0000d8000002201a0000e0000000a01c0000a800000520120000c8000000601a0000b800000220160000c0000000a0180000a0000001a0140000b000000060160000980000006015000090000000e0130000880000006013000078000001600f000080000000a0100000700000006010000068000000400f000060000000400e000058000000400d000050000000600c000048000000400b000040000000a00900003800000060080000300000004008000028000000400700002000000040060000180000004004000010000000600300000800000040020000000000004001
set_option maxRecDepth 20000 in
private lemma wBlk0_ok : checkWitBlk 3 wBlkData0 250 = true := by decide +kernel
private def wBlkData1 : ℕ := 0xfa800000521f5000f98000008e1f3000f7800002961ec000f8000001f61ed000f6000003761e7000f88000005e1f0000f5800003821e5000f7000000521ee000f68000009e1ec000f4800001de1e7000f3000003761e1000f50000009e1e9000f4000000521e9000f1000002fe1df000f3800000521e7000f1800001ca1e1000f20000012e1e2000f2800000561e4000f08000004a1e3000f0000000921e1000ef800000921e0000ef000001461dd000ed800002de1d7000ec800003621d4000ee800000521dd000ed000001821d8000ee0000004a1db000eb800001de1d5000ec000000e21d7000ea0000021a1d2000eb0000008e1d6000ea800000521d6000e6000005561c4000e90000018e1d0000e98000009e1d2000e7000002de1c9000e6800002961c9000e88000004a1d0000e80000003a1cf000e7800000921cd000e4000002f61c4000e4800002661c5000e50000018e1c7000e38000018e1c6000e5800000521c9000da00000bf61a0000e3000001ca1c2000e2800001c61c1000de0000060a1b1000e2000000da1c2000e1800001161c0000e0000002961ba000e1000000e21bf000e0800000ce1be000de8000024a1b8000df000001be1b9000df8000012e1ba000dc800002021b6000dd000001161b8000dd8000008e1b9000db800001661b5000dc0000003a1b8000d9800002de1ae000db0000008e1b5000da800000e21b3000d88000016a1b0000d9000000e21b1000d5800003a61a6000d80000003e1b1000d70000012e1ad000d78000003e1af000d6800000e21ac000d3800003461a2000d60000003e1ac000d4000001de1a5000d5000000921a9000d48000003e1a9000d28000012e1a5000d3000000521a7000d1800001161a3000d20000007a1a4000d10000003e1a4000d0800000521a3000d0000000761a1000cf8000008e1a0000ce8000011219d000cf0000008e19e000cd800000ce19c000ce0000003a19d000cc0000015a198000cd0000008619a000cc8000003e19a000cb000000ca197000cb8000004a198000ca8000003e197000c90000021a18f000ca0000003e195000c98000004a194000c80000014e18f000c880000076191000c600000322186000c78000014e18c000c70000010618c000c500000202187000c580000182188000c68000004a18c000c4000000fe188000c480000086189000c30000014e185000c38000004a188000ba80000952164000c2000001de180000c2800000d6183000c10000014e180000c1800000ca181000c080000092181000be8000020217a000c00000007a17f000bf800000c217d000bf0000008617d000bd800000fe17a000be0000003a17c000bb8000022a173000bd00000076179000bc80000076178000bc00000086177000bb00000086176000b8800001f616f000ba0000003a175000b98000007a173000b90000003e173000b80000014616e000b5800002c2167000b4800002ea165000b78000003e16f000b7000000b216c000b6000000b216b000b68000003e16c000b50000007616a000b400000076169000b38000007a168000b10000032215c000b300000086166000b28000003a166000b00000021a15d000b20000003a164000b18000003a163000b08000007a161000af8000007a160000af0000012e15c000ae0000016a15a000ad8000012a15a000ae8000003e15d000ad0000007a15b000ac0000021a153000ac8000003a15a000a9800003e6149000aa8000033214b000ab8000007a156000a5800005ae13e000ab0000003a155000a9000001d214d000a88000020214b000a78000020214a000aa0000003e151000a4000003a6141000a80000009e14d000a70000007614d000a4800001ca146000a68000003e14c000a5000000e2148000a60000003a14a000a280000146144000a38000003e148000a300000026147000a1000001ca13f000a180000116141000a2000000b2142000a00000014e13e000a0800000da13f0009f8000009213f0009f0000009e13e0009d800002321360009e8000003e13e0009c0000021e1340009e000000d61390009b8000017e1350009d000000761390009c8000003a1390009b000000d61350009a8000013a132000998000017e1300009a000000e213200097800002ce128000990000017e12d000968000021e129000988000015a12c000980000011212c00097000000d612c000960000013a129000948000017e12700095800000e212900095000000a61290008f800003ce118000940000002e12900093800000ce12500092800000ca124000930000002e126000920000003e12500091000000ce121000918000003a123000908000006a121000900000002e1210008e000001d21180008f0000002e11f0008e800000a611c0008d0000013a1180008d8000007611b0008b8000015a1150008c8000006a1190008c0000002e1190008b000000921160008a000000921150008a8000003a116000868000036e10400087800002de10600089000001be10b000888000018e10b000898000002e111000870000017e109000848000021a105000880000008e10c000850000015a107000860000006a10b000838000012a106000858000002e10a000840000005e10800082800000e210400083000000521060008180000146100000820000002e105000800000017e0fd0007e8000020e0f9000808000008e100000810000002e1010007f8000002e1000007f0000005e0fe0007e000000520fd0007d8000007a0fb0007b0000021a0f1
set_option maxRecDepth 20000 in
private lemma wBlk1_ok : checkWitBlk 253 wBlkData1 250 = true := by decide +kernel
private def wBlkData2 : ℕ := 0xe800000762ef0000e0000005e2ee0000d000002322e90000a0000071e2dd0000d8000006a2eb0000c0000014e2e80000b800000ca2e80000b0000015a2e600009000004662de00008000005ae2da0000a8000006a2e5000058000067a2d600009800000d62e200008800000da2e100007800001be2de00006800002962db00002000009822ca00006000001462dc00005000001c62da0076a03df00242cb000048000006a2db00004000000762da00003800001be2d600002800003762d10056981b1008c2cf000030000014e2d40036780dc02ae2cc0016a806500182d3001688000022a2cf001690000015a2d000168000000da2d000166800001462ce001670000006a2cf00162800007ae2bd00166000000562cd001658000006a2cc00165000000ca2ca001648000021e2c600164000001a62c600163000001462c600163800000762c7001610000021a2c2001620000006a2c5001618000005e2c40015f800003762bc001608000021a2be00160000001a62be0015e800001462be0015f000000762bf0015e0000006a2be0015d8000005e2bd0015c8000030a2b60015d000002322b70015b000002662b50015c000000da2b80015b800000562b8001598000043a2ae0015a800000762b600158800002de2af001580000026e2af0015a000000762b300159000000562b200156000004be2a700156800003622a900157800001a62ac00157000001be2ab001530000068e29e001550000020e2a800155800000ce2aa00154800000c22a9001518000046629f001540000006a2a800152800001de2a3001538000006a2a6001520000012e2a300151000000ca2a3001508000013a2a10014d800004ca29700150000000c22a00014f800000522a00014f0000005e29f0014e800000da29d0014e0000005629d0014c800001e22980014d0000005e29b0014a800002fe2940014c000000762990014b8000006a2980014b0000006a2970014a000000c2295001498000017e29200149000001a6291001480000021e28f0014700000482288001488000006a291001478000020228c001460000031a288001438000071627d00146800000c228c0013e00000c3e26e00145800000ce28a0014480000332283001450000005e289001440000020228400140000005ea27900142800001f62820014300000056285001420000014628200141800000ce28200141000000b2281001408000013a27f0013d8000031a2790013f800000ca27e0013f0000006a27e0013e8000005227d0013b800004162720013d0000006a27b0013c000002322750013b000002362740013c800000c22770013a8000012e27500138800003e626d001380000057a268001398000018e2710013a000000ca272001390000006a2720013580000676261001348000060a26100136800002962690013500000472263001378000005e26d001370000006a26c001360000006a26b001310000054a25d0013400000116267001338000018226500132800002362620013300000056266001318000012a263001320000006a2640012f8000038225a00130800001ca25e001300000016625e0012d8000045a2550012f0000015a25c0012c800003be2550012e800000ce25c0012e0000005e25c0012c000001de2570012d0000006a25a0012b000002ea2520012b8000004a25800129000003a624e0012a0000021e2510012a800000fe253001260000052624700129800000ce252001288000017e24f001280000017e24e001278000011624e001268000011224d001270000005224e001258000017e24a001250000011624a00124800001122490012380000112248001240000005e2490012180000332240001230000015a2440011980000f9221c001228000006a245001220000005e244001210000005624300120000002de23b001208000016623e0011e8000027a23a0011f8000011223d0011a000009c22240011f0000005623d0011d000001ca2380011e0000005223b0011d8000005e23a0011b000004ae22d0011c800000a62370011c0000005e2370011b8000005e23600119000003a622c00117800004b22280011a800000b2232001168000043a227001188000010622f001180000011622e001170000020e22a00115800002b6227001138000035e22400114800001a6228001160000005622b001150000004a22a00114000000b2228001130000005e22800111000003ce21d001128000005e226001118000020222000112000000562240010f8000034621a0010e800002f621a00110800001a621d001100000015a21d0010d000002ea2170010f0000005621e0010c000003a62130010e0000005621c0010d8000005621b0010a8000039a2100010c8000006a2190010b8000008e2170010b000000522170010a0000015a21300109000001122130010980000052214001088000005221300102800007f61fb001068000039e207001080000005221000107800000a620e001070000009e20d001060000016620a001058000014e209001048000012e208001050000004a20a00104000000b22080010380000052208001030000005620700102000000a6205001010000016620200101800000a62030010080000056203001000000009e201000ff80000056201000ff0000004a200000fe0000018a1fb000fe800000521fe000fd0000014e1fa000fd800000521fc000fc8000004a1fb000fb800000e21f8000fc000000561f9000f90000036e1ee000fb0000005e1f7000fa0000014e1f3
set_option maxRecDepth 20000 in
private lemma wBlk2_ok : checkWitBlk 503 wBlkData2 250 = true := by decide +kernel
private def wBlkData3 : ℕ := 0x8b0000008e3e900089000003763e30008a000001163e6000898000012e3e500087800002ce3e100088000001a63e2000888000009e3e300087000000923e200086800002363de00085800002363dd00086000000923df000850000008e3de000848000007a3dd00083800002363d9000840000008e3db00083000001a63d80007f80000a163c800082800000923d800081800002c23d300082000001163d5000800000058a3cc00080800003ce3ce0007e0000060a3c9000810000018a3d00007d800004663ca0007e800002363cd0007f000000863cf0007b0000060a3c40007d0000008e3cd0007c0000022a3c90007c8000008e3cb0007a000002c23c60007b8000008e3c90007a800000863c8000798000008e3c700071000014623a2000790000008e3c500078800001123c300078000001123c200077800000863c200077000001be3bf000750000066e3b5000768000008e3bf00075800002363bb00076000000923bd000738000057a3b3000748000018a3b900074000001a63b800073000002ea3b500072800002ce3b400071800003323b2000708000030a3b1000720000007a3b50006f800002963b0000700000008e3b30006f000001163b10006e8000008e3b10006a80000b5a39c0006c8000066e3a40006e0000008e3ae0006b000006763a20006d000002a23a80006b800002b63a70006d800000923aa0006c0000008e3a90006a000004be3a000069800004463a000068800003a63a0000618000134638200069000001a63a200068000003d639d00066800003d639c000678000021e39e00066000002ba39c000670000009e39f000658000010639d000650000008e39d0006400000202399000648000007639b0006380000332395000628000031a3940005d80000c82381000630000007639700060800003be39000062000000923950005f8000039238e000610000008e393000600000018e3900005f0000017e38f0005d000005563870005e8000009238f0005b8000054a3850005e0000011238c0005b000004d63840005c8000011638a0005c0000011238900059800004a238100058000007a237a00056800007ca3790005a800000fe3850005a0000007a385000590000011238300058800001f638000056000003fa37b00057000001a637f00057800000863800005200000aee36b00054800004be376000558000020e37a00051800008c636c000550000018a379000540000018e3780004e80000946368000508000051a36f00053800001123760005300000076376000528000008637500051000000fe3730004f0000031a36e00050000001063710004f800001063700004b000007ae3620004d8000018236d0004e0000007a36e0004c8000018e36b0004d0000008636c0004c0000010636a0004b8000009236a00049800004123620004a800001123670004a0000008e36700048000002fe36100049000000763650004880000116363000458000065235700047000002fe35d000478000010636000046800002ce35b00045000002ce35a000460000016635c000438000027a359000448000007a35c000440000009235b0004200000382354000430000018e35700042800000fe35700041000003fa350000418000018235400040000002723510003f800002fe34f00040800000763530003f000001823500003e0000020e34e0003e800000fe34f0003d8000007a34f0003d0000007634e0003b000004663450003c8000007a34c0003b800002023480003c000001063490003a8000017e3470003a00000182346000388000045a33f000398000017e344000390000016634300037000003ce33d000380000016a341000360000046633a000378000007a341000368000010633f000348000035e339000350000027233a000358000007a33d000338000027233800032000003e6334000340000008633a0003280000182337000330000009233800031800000923370003100000076336000308000007a335000300000007a3340002f8000026632f0002f000001de32f0002c800005ba3260002e8000016a32e0002e000000fe32e0002d800001e232b0002b8000043a3250002d0000008632c0002c0000007a32b0002b000001e23270002a800003be32200028000006aa31b000290000044631f0002300000df63090002980000266321000270000052a31a0002a0000007a323000288000008e32200027800001d231e000258000041631800026800000d631e00026000000e231d000248000036231700025000001e2319000220000048231200024000001d2317000238000014e317000228000015a316000208000056630c0001f0000050e30c00021800002ba3100001f8000033230e00021000001c63100001e0000052a30800020000000863110001e800001e230d0001c800004a23060001d800001ca30b0001b80000332307000198000060a3000001d0000007630b0001c0000006a30a0001b000001de3060001a800001d2305000160000099a2f30001a00000076306000150000099a2f100018800003462fe000190000015a3010001180000db22e5000168000031a2fb00017000002322fc00018000000d62fe00017800000862fe00014800002ba2f800015800000e22fb0000c80000ef22db00014000000762fa00013000002322f5000138000007a2f800012800001d22f400011000003222f000012000000da2f400010000003462ee0000f0000031a2ed00007000010d22cd00010800000762f10000f8000006a2f0
set_option maxRecDepth 20000 in
private lemma wBlk3_ok : checkWitBlk 753 wBlkData3 250 = true := by decide +kernel
private def wBlkData4 : ℕ := 0x72000002ce4e0000710000035e4de00071800001464e00006d00000b024d1000708000021a4dd0006e000006b24d50006f000002ba4da0006f800001664db0006e8000020e4d90006d800002964d70006c800002c24d60006b000007fa4cd0006c000001664d60006b800003ee4d100069800007e24ca0006a800003624d000067800008aa4c700068800005664cb0006a000000a64d100067000005564c900069000000b24cf000650000099a4c100068000000a64cd00066800000b24cc000660000014e4ca00065800000ce4ca00063000008324be0005d000014de4aa00064800002ba4c400063800003764c2000640000020e4c30005f80000c2e4b30006080000a064b500062800001464c100061800003764bd000620000016a4bf0005f0000068e4b600060000003e64b900061000001664bc0005e000003e64b70005d800003464b70005e800001664b90005c8000015a4b80005c0000015a4b70005b800001464b60005b000000a64b6000590000089e4a90005a8000014e4b30005a000000a64b300058000005f24aa00059800001464b000058800002a24ad000578000057a4a800054800008364a300057000004be4a7000550000057a4a5000558000035e4a700056800001664a900056000000b24a900054000003324a400053800003224a300052000004764a0000508000066a49c00053000000b24a400052800000b24a300051800001e24a0000510000013a4a000050000001de49e0004e000006be4960004f800000b249e0004f0000016a49c0004e8000015a49b0004d000004824950004b800005ce4920004d8000009e4990004c800001464970004c0000008e4970004a000003624920004b000000c24950004a800000a649400049800003e648e000480000049648c000478000066a488000490000008e49000048800000b248f00041000010be4750004180000f6a476000468000052a48500047000003224870004600000502483000438000084a47d000440000071e47e00045000003ee482000448000034a48200045800000b24850004280000322480000430000013a48200042000001464810003f800003be47c00040800000a648000040000000b247f0003d0000099e4700003f000000c247d0003e800003ce4770003c800006524720003e0000027a4770003b8000083246d0003980000aae4680003d8000009e4770003c000000a64760003b000003ce4700003a800003ce46f00037800008324670003480000c9245f0003a0000012e470000388000027246d000390000009e46f000380000015a46d00037000001e246b000350000046646600036000001de469000368000009e46a00035800000a646900034000001de46600032800007ae45c000330000065245d000338000009e465000320000047245e0002f000008324570002f800006ee4580002e8000065245800031000001de45e000318000009e45f00030000001de45c00030800000b245d0002e0000009e45c0002b800007ea44f0002b0000087e44d0002d8000013a4580002c800001d24560002d000000864570002c000001ca4540002a0000031a4510002a800001d2452000298000013a4520002900000092452000288000009e451000280000027a44d0002580000892442000278000009244e000270000009e44d00026800001e244a00026000002de44700024000005564420002480000382444000230000039a443000250000009e447000238000013a445000228000008e4450002000000766439000208000059e43b000218000026e43f000220000013a44000021000000a64400001f800001de43d0001f0000014e43d0001b00000bb642b0001e8000030a4380001d000004d24340001e000001c64380001980000b1e4280001d8000013a4370001c8000008e4370001a000006e242c0001b800001d24330001c0000008e4340001a800000a643300018000004ca42b00018800003a642c000190000027242d00017800002ea42b000158000066a424000170000012e42c00016000003764270001500000382426000168000008e42a000140000026e426000148000013a42700013800000a642700012800001de424000130000009e42500010000007a2418000108000066e41900012000001c642000011800002ea41d000110000024a41d0000e8000057a4170000f8000027241b0000f000002fe4190000b800007ca4100000e0000026e4180000c000004164140000c800002ea4150000d000001be4160000d800000924170000a800004d240f00009800004ca40e00007800007a24080000b0000007a4130000a0000009241200008000002de40d000090000012a40f000088000009240f00006000002f640a000070000008640d00006800000a640c000058000008e40b0000480000382405000050000012a40800003000003fa40200002000006da3fc0000400000076406000038000008e405000028000012a40300695824503703f60049701b500043fd00294012105b43f4000000000012a3ff00095000004a23f800096800000863fe000960000012a3fc0008f80000d423e600094800000863fb00092800005263f200091000006e23ee00091800005ba3ef00093800000fe3f6000930000009e3f600092000001be3f30008e800005c63eb0008f000003763ee00090800000923f2000900000009e3f10008d800005ba3e70008e0000012a3ee0008d000004b23e70008b800004963e60008c000003823e70008c800001d23e90008a800003763e5
set_option maxRecDepth 20000 in
private lemma wBlk4_ok : checkWitBlk 1003 wBlkData4 250 = true := by decide +kernel
private def wBlkData5 : ℕ := 0x1d000000da5dd0001880000a4e5d00001a800004ca5d600018000007fa5d10001b000000ce5d900019000000ca5d800015000010d25c300017800008125cd00016800009825ca0000d800020a25ac000170000063a5cc0001300000c925c300015800007165c9000160000030a5cd000140000059e5c900011800007fa5c5000138000034a5ca00014800000d65cc00012000002fe5c8000128000017e5c90000f00000b1e5bc00011000002665c60000f800007165bf00010800004a25c10000e000008ba5bb0000e800003ee5c000010000000ce5c30000b800008865b80000980000a525b50000d0000030a5bd0000c000003ce5bb0000c800000ce5be0000b0000027a5bb0000a0000027a5ba0000a800000ca5bb000088000024a5b800009000000ce5b900007800002725b600008000000ce5b7000070000018a5b5000058000058a5af000068000018a5b3000060000018e5b20000200000d5a5a2000050000024a5af000048000018e5af000040000017e5ae000028000071e5a600003800000ce5ad00003000000ca5ac000018000058a5a50045f823e05ae59e00260817504045a10006180a702805a400061000003be5a300062000000ce5a6000600000018e5a40005c00000eaa5920005a80000eaa5910005d8000060a59b0005e8000030a59e0005f0000018259f0005e0000018259e0005d000000ce59e0005c800000c259d0005b800003325990005a000003e65970005b000000ca59a000588000047659400059000002f6595000598000017e59600058000000c2596000578000054a58f00056800006e258c0004f80001cba56f00057000001825910005580000886587000560000056658a000538000087e58500054800005565880005300000a2e58100054000003ee58800055000000ca58b00052000006ee58200052800004be5840004a0000192a5680005000000a1257b000508000087e57c00051000004be58000051800000ce5840004e0000062657c0004c00000d765710004f0000017e5800004e800000c25800004d000003d657b0004d800000ca57e0004a8000080e5730004c8000023257a0004b8000045a576000498000054a5740004200001b465560004b000000ca5780004880000482572000490000017e575000480000024a573000478000022a572000470000018e572000468000031a56f00046000003ce56d00043800006be568000458000023656d000450000023256c000440000024a56b00044800000c256c000430000018e56a00041000006b656200041800003be56500042800000ca5680003f80000556561000408000018e56500040000000c25650003e8000022a5620003f000000b25630003e000000b25620003d800003be55d0003c0000054255a0003d0000018255e0003b800005425580003c800000c255d0003a000007665530003b0000018a55a0003a8000047655500038800005ea55200039000004665530003080001ba6533000398000018e555000378000030a55200038000000b2554000330000104253e00037000000b2552000360000048254c000350000060a54900036800000c254f000340000047654900035800000ca54d00034800000b254c000328000050254500033800002ea5470002e80000c825390003200000182547000318000018254600031000000ca5460002f80000382541000300000015a5430002f0000039a53f0002b00000df65300002e000001825400002a80000c7a5300002d0000052a5390002b800007725350002d800000c253d0002c8000023253a0002c0000017e53a000288000074253100027800008aa52e000298000022a5360002a000000b253700029000000b2536000280000023653300023000010a251e000268000050e52d000270000023253000026000003a652d000250000036e52c00025800001f652d00024800002b652b000228000080e52300024000000b252c00022000006025240001f00000cfe51900023800000ca529000218000020e526000208000022a52500021000000ca5260001f800005ae51e000200000021e5220001c80000b325140001e8000038251e0001e000002ce51e0001d800002b651d00017800016ae5000001c000005ae5170001d000002c251a0001280001be64f60001b8000039a5170001a800003825160001a000003925150001b000000c2518000198000017e516000188000065650e000190000016651400016800009265080001400000d8a5010001200000ef24fe0001300000c0e501000180000016650f000170000023250d000160000017e50d00015800000b250d000150000021a50a000148000018e50a00011800004ca50400013800000b25090000f80000be64f800009000019f64e300011000002ea503000108000022a50300010000002ce5010000c00000a5e4f50000f000004164fd00005800018824df0000e0000058a4f90000e800002c24fc0000c800003924fa0000d0000021e4fb0000d800000a64fc0000b800002364f90000b000002024f80000a800001664f80000a000000b24f8000098000021a4f500008800002b64f300005000009c24e800006000006524ec00008000003a64ef00007800002fe4ef000068000021a4ef000070000009e4f000004800003624eb0000180000a2a4e000002000008ba4e1000040000017e4eb00003000003464e700003800001664e9000028000020e4e700001000002b64e500273014500ec4e300073809300344e50007000000c5e4d400072800001f64e2
set_option maxRecDepth 20000 in
private lemma wBlk5_ok : checkWitBlk 1253 wBlkData5 250 = true := by decide +kernel
private def wBlkData6 : ℕ := 0x3f0000113e6c5000418000080e6ce00040000009fe6cb00042800003a66d1000410000039e6d000042000000d66d20003f800004966cd0003e800007426c90003e0000063a6c90003a800010466bd0003d800006526c70003d000006566c60003580001a7a6af0003c800003926c70003b800002a26c70003c000000d66c80003b000002c26c5000398000039a6c30003a000000da6c5000388000058a6bf00038000004a26bf00039000001d26c100037800001c66c000037000000e26c000036000003ce6bc00036800001e26bd000340000072e6b600035000002a26ba000348000039e6b800033800004ae6b600033000005666b40003080000aa26ad00032000003766b400032800001c66b500031800001e26b400031000000ce6b400030000003766b00002f800002c26b00002e800002c26af0002f000000d66b00002d000009026a60002d800003826ab0002e000000e26ad0002c000006526a60002c800002a26a90002800000d5a69c0002a0000066a6a30002b800000e26a80002b000001be6a60002a800000fe6a600029000003826a200029800000da6a400028800000e26a30002400000e26693000268000054a69c000270000037669d00027800000ce69f000258000046669a00026000000ca69d00024800002ba69a00025000000e269b00022800008d269100023800001d269800023000001be6970002200000472693000218000063a6900001a000023de66e00021000004ae6900001d80000f6a6830001f000007fa68a0001f8000062668b00020800002b668e00020000002c268d0001e800001ca68d0001e000002c268b0001c0000058a6870001c8000039e6880001d000001de6890001b800002c26870001a80000b5667c0001980000b5a67b0001880000c2e6790001b0000037668200019000008ba67b000178000099a6790001500000ef26720001600000aa267600016800007fa67800018000000e267f00017000002b667c00014000008ba674000158000036267900013800008ba67200014800001be679000110000089e67000012800005426730001300000382674000118000027267400012000000ce67500010800001c667300010000000ce6730000c80000c3e6650000f800000ca6710000f000000fe6700000e800000e266f0000e000002a266c0000d800001ca66c0000d000001ca66b000078000159e6530000c000000e266a0000b800001c66680000b000002a2666000090000099e65d0000a800001ca6650000600000e966550000500000e9e6540000a000001d266200009800000d666200008800000ca66100008000000d6660000068000027a65d00007000000e265e00005800001d265c0065308910c1463b0000380000626655000040000039265700004800000da65900002800007ae65000003000001a665600457036d00f064e00002000003626520025501a108a46470005600d0029a64f000568000027a65000055800006e664a0005180000a2a645000520000085a646000540000027a64c00054800000d664d00053800000ce64c00052800000d664b000500000043a64600051000000ca64900050800000ce6480004d00000d066390004f8000039a6430004f000002b6643000450000264e6180004e800001c66420004e0000035e63f0004c8000036263e0004d800000e26400004b000009466350004c000000ca63e0004700000e4e62d0004b800003626390004a000005ce63500049800005ba63400049000004ee6340004a800000ca638000480000036e63400048800001d263500047800000ce635000418000153261c00046800001a663200046000000ce63200045800000da63100044800005f262a000438000050e62a0004000000caa62000044000001be62c00042000005ba62600043000000ce62b000408000050662500042800000c262900041000001be6270003f8000027a6250003f000004ee621000398000142660e0003e800005c661e0003d800005ce61d0003c000006b661b0003c8000044661d0003e000000da6200003d000000da61f0003b0000043a61a0003a0000050e6180003b800000da61c0003a800000e261b00037800005ba614000390000018261800038800000d661800038000000ca61700037000000c261600035800006aa60e000360000050660f00036800000da613000348000044660e0003080000fb65ff00035000000d661000033800004d260a000340000034660b000330000027a60b00031000006b2605000328000018260a00032000000ca60a00031800001c66080002f000005ce60200030000000d66070002f8000027a6040002e000008325fc0002d000008365fb0002e8000018a6020002d800005025fd00023800023065d70002a00000e9e5ef0002c800000e25ff0002b0000099a5f30002c000002665fb0002b800003e65f80002a8000058a5f500028800007525f200028000007525f100029000004125f4000298000026e5f500027000004ca5f100027800001be5f400022800013465dd00026800000ca5f300025800002665f000026000000ce5f100024800004ca5eb0002200000d065e0000250000017e5ed00024000000ce5ed0001b80001e2e5c800023000001a65ea0001d800015265d100021000004125e500021800002725e6000208000018a5e60001c80000f925d40001f000005ba5df0001f8000034a5e100020000000ce5e30001c00000aca5d60001980000e965d00001e800000e25e00001a00000b4e5d20001e000001be5dd
set_option maxRecDepth 20000 in
private lemma wBlk6_ok : checkWitBlk 1503 wBlkData6 250 = true := by decide +kernel
private def wBlkData7 : ℕ := 0x2b0000071e7cb0002b800005067cc000288000113e7bf0002a8000021e7cd0002a000001f67cc000290000060a7c700025000012467ba0002680000d3a7be00027800006267c400028000004127c5000230000113e7b700025800005de7c100026000003ee7c200027000001067c400023800007527bd000248000020e7c1000240000021e7c000021800008327b900022000006267ba00021000005427ba00022800001127bd000208000020e7bb0001e80000b267b10001f8000063a7b50001e0000080e7b2000200000021e7b70001f000002de7b50001d0000084e7af0001d800000fe7b50001c000008327ad0001c8000051a7af0001300002bae7880001b800004127ae0001b000003ee7ad0001a800005f27aa0001780000e267a10001a000002fe7ab000198000030a7aa00019000002fe7a900018000005027a600018800001127a900017000005267a4000168000060a7a20001480000d4279a0001400000c5679a00016000001f67a300015800001067a300015000001127a20001200000b56797000138000050679c0001080000a12796000128000052a79a0001100000502799000118000021e79b0000f00000ee678d00010000002f67980000f8000072e7930000b800015ce7830000c00000fee7880000d800006e27900000e000003fa7920000e800002027930000d000002ba791000078000153277e0000c8000020279000008000011367800000900000cfe7830000a800006e67880000b000002fe78b000040000185e7750000a0000021e78a000098000021e7890000880000202788000070000020e78700006800001f678600005000006ee7800000480000602780000060000020278300005800000fe78300002000009fa77900003800005ea77c00003000004d277c00002800003e677c000018000030a77c000010000031a77b0024681470874772000470044047e77700047800000fe77a0004400000c9276d00045800005ce773000438000098276e00046000001c677500044800004d277100045000002ea7720004100000fee76400042800006ee76c00043000002fe76f0004000000f3e762000420000041276c00041800002fe76c0003680002a7a74300038800024be74800040800005267670003f0000060a7650003f8000030a7670003e800003ee7650003d000006e27610003e000000fe7660003d800001067650003c800002ea7620003a00000cb67570003c000002ce7600003b8000050e75d00039800007fa75900039000006da7590003b000001f675d0003a8000010675d00037000007a275500038000003e675800037800002de75800035800003ce75600036000001f67570003300000c7a74b000350000049675200034800004a275100034000003be75100033800004d274f0002f8000124674000032000005ce74c00031800007a2749000328000011674f0002c800015b273800030000005ce748000310000020274b00030800001de74a0002d00000b3e73f0002e000004b27450002f000001c67470002e800001067470002700001b0e72b0002d800001e27440002980000f6a7350002c000001de7420002500001b467270002b000003d673e0002b800000e27400002a8000020273e0002800000aba7340002a0000011673d00029000001f673b00028800004d673700027800003d673700026000006be7330002380000baa72d00025800003fa734000268000010673600024800002ea73300024000002ea73200022000006b672d00022800003d672f00023000000da73100021800003e672d00021000007a272800020000007ae7270001e800009c272400020800003ce7290001e0000097a7220001f000002f67280001f800000d67290001d800004727240001b00000c3e71b0001d000004a27220001b800005c67200001c800001e27230001c0000020272200013000026d26fa00016800011f270f0001a800001e271f00019800003d671c0001a0000010671e00019000001de71c00018800002de71a0000b800033526e600017800002ea71800018000000fe71900017000000d671800016000000fe7170001400000b5a70b00015800001f671400015000001e271300014800002c27110000f000012ee6ff0001000000e2670300013800004b270c00011800007a270800012800001d270d000120000020270c00010800004a270800011000001d270a0000f800001e27090000c80000b4e6fe0000e800001be7070000e000001f67060000d800001067060000d000002de7030000980000b5a6f90000c000001e27020000a800004b26fe0000b000002de6ff0000a000001de6ff000080000104e6ef00009000004d66fa00005000014fe6e80000600000d466ef0000680000b4e6f000008800001de6f90000580000d466ec00007000003be6f500007800001d26f600004000009626ed0000280000b2a6ea0000180000a4e6ea00003800004b26ef00004800001d26f10044d8414020e6e700003000001066f000002000000fe6ef0024c814903e86e80004e0056020e6eb0004d000002c26ea0004c000001d26ea0004a8000066e6e40004b800001e26e80004a000003a66e50004b000000da6e70004700000de26d800049800001066e500049000002b66e2000478000067a6dd00048800001de6e100048000002b66df00045800007426d900044000009526d600046800002de6dc00046000002026dc00044800003a66d900045000000da6db00043800001d26d9000408000107e6c8000430000066e6d2
set_option maxRecDepth 20000 in
private lemma wBlk7_ok : checkWitBlk 1753 wBlkData7 250 = true := by decide +kernel
private def wBlkData8 : ℕ := 0x280000093a8c4000268000080e8c40002480000ec28bd00027000003928c6000278000012a8c700025000004768c3000258000012a8c500023800007f68be00022000009268bc000240000024a8c100022800004968be000230000012e8c000020800007ca8b900021800002368bd000210000012e8bd000200000024a8bb0001d80000ca68b10001f000005c68b60001f800003928b70001e8000036e8b60001e000003828b50001d000006da8b10001c000007f68af0001c800004be8b10001b800004968b00001a00000a2a8aa0001b0000036e8af00015800018b689b0001a800003768ad00019000004768ab00019800002368ac000188000024a8ab000180000035e8a900017800003768a800017000004668a600016800003468a6000160000024a8a600014800005ae8a200015000002728a400014000003768a200013800003768a100012800003628a000013000001168a1000110000057a89c000120000011289f000118000011689e00010800006aa8980000f80000a0689400010000007be8950000e800007ca8940000f0000045a8960000e000006da8930000a8000156a8850000d000003628940000d800001128950000c8000020e8930000b800006be88e0000c0000047288f0000b000006be88c00009800009028890000a000006da88a00008800007be888000090000045a88a0000780000446889000080000022a88a00007000007ae8840000100001dda86f00006800007a28820023e8cfd02dc86e00006000007ae88000005800007ae87f00004800007a287e000050000057a87f00003800007be87c000040000058a87d00002800004a287d000030000026687e000020000010687e000018000012a87d0003c80de0a5e8720003e000003628790003d000007968740003a80000fa686c0003d8000034a8760003b8000057a8730003c000002368750003880000c5e86b00039800006e286f0003b0000012a8730003a000002328710003900000236870000380000036286e000378000047286c000370000032286c000340000115a85e000360000034686a000368000012e86b000358000045a867000348000067a86400030000015e6855000350000012a867000338000068e86100032800007ae85f0003080000bf685a000330000036e861000318000068e85d0003200000116861000310000033285e0002f8000036e85d0002e800007ae8580002d8000068e8580002f0000023685b0002e0000023685a0002d0000021a8590002b00000b1e8500002c000004668550002c8000021a8560002b8000022a85500029800008ba84e0002a8000021e8530002a0000021e852000288000066e84d000278000066a84c000290000021e84f000280000022a84e000270000021e84d000248000126a83d000268000020e84b000260000011284b000258000011684a000250000055684500024000009d68400001c800020d282a00023800006aa841000230000058a841000220000056684000022800002368420001d000014c28300001f000010828330002180000106840000208000045a83c000210000010683e000200000011283d0001f8000021e83b0001e000004968380001e8000024a8390001d800001068390001c000001168380001b800001128370001b0000012e8360001a8000057a83100019000005668300001a0000020283200019800001168320001880000116831000178000076682a0001700000aca82600018000000fe82e00016000008ba826000150000089e825000158000067682600016800002368290001280000c8e81e0001400000656823000148000020e82600013800003228240000f0000152681200013000000fe8240001200000106823000118000022a821000100000098e819000108000034681e000110000011281f0000e8000075a8180000f8000020e81c0000d800007a28160000c0000087e8140000e0000034a8180000d000002328180000c800001068180000a0000095280f0000b800002fe8140000b000002028140000a80000116814000090000063a80e000098000021a8110000800000aa28080000680000bb6806000088000043a80c000078000055680a000070000043a80a000050000084e8050000600000346809000048000050e806000058000021e8080000300000b7e7fe0000380000652802000040000011680600002000009827fd00243054601067fa000010000066a7fe000028000022a801000018000022a80000042810906747f90003f80000baa7f5000400000099a7f6000418000066a7f800042000003227fa000408000030a7f900041000001067fa0003d80000aba7f00003e8000057a7f40003f0000021e7f60003e0000022a7f50003c000005427f10003c800003227f20003d000001167f30003b8000031a7f00003b000002f67ef0003400001cfa7d50003880000e6e7e20003a800001167ee0003680000e6e7e00003a000001127ec00039000005567e700039800003327e800037800002fe7e700038000000fe7e8000370000021e7e6000348000085a7df00035800003327e300036000001067e400035000001167e3000338000022a7e1000328000051a7dd00033000001067e0000320000031a7dd00031800004127db00030800002fe7db00031000000fe7dc0002d800010e27cc00030000003327d80002e8000098e7d10002f800001167d80002f000005427d30002c00000a5e7cd000298000147a7c20002e000002027d30002d000001167d30002c800001167d2
set_option maxRecDepth 20000 in
private lemma wBlk8_ok : checkWitBlk 2003 wBlkData8 250 = true := by decide +kernel
private def wBlkData9 : ℕ := 0x33800001469c5000320000050e9c1000330000013a9c3000318000027a9c1000310000012e9c100030000005029bd0002f0000063a9bb0002f800002969bd0002d80000c569b40002900001a069a80002c80000b4e9b30002e0000013a9ba0002b00000c5e9b00002d0000026e9b70002c000004d29b40002b800004d29b3000298000063a9b10002a8000026e9b30002a0000014e9b30002780000a069ab00028800006569ad000280000050e9ad00026800008ba9a900027000002669ad00023800013de99e00026000006269a8000228000152699b000250000039a9a8000258000012e9a9000248000013a9a8000240000014e9a700020000017729940001a8000302697f000230000026e9a30001c8000225a988000218000088699c000220000012e9a10001e8000113e993000210000027299e0001f800004ca99b000208000012e99d0001f0000014699c0001e0000087e9950001900001d629830001d000009c299200018800019c69840001d800005269940001c000008c69900001b000008aa98f0000d000043f695e0001700000ee69880001b8000013a992000198000039e98f0001a00000116990000178000050698c00018000002a298d00016800004d698a00015800004be989000160000024a98a000150000013a98a000148000013a989000120000125e97a0000e80001da2970000110000100a97a000140000013a985000138000013a984000130000014e983000128000012a98200011800003be97f0000f8000078e97b000108000014e97f000100000027a97d0000f0000012e97d0000d800007529770000e000004ee9780000c8000051a9770000c000003d69770000a0000099e9710000b000004d69740000b800002669750000a8000014697500009800003929720000780000d72969000088000088a96c0000700000f9e965000090000026696f00008000003a696d00004800015ca95d0000680000aca965002380dd507289500000500000d5a961000028000133695b000058000088a96300001000010be95b000060000026696600004000003a696400003000004be962000038000012e9640000180000392961000020000014696200036009611de95200035000014629500003700000c0e956000388000014695e000368000099e956000330000134694d000378000026695a0003380000d46950000358000012a95900034000004d2955000348000012a957000320000060295200032800003769530002a000028d69330002f80000fda947000308000089294c000318000014e951000310000012a9500002d80000d06945000300000012a94e0002f0000026e94c0002e000004b29490002e8000026e94a0002d000003829480002c800002669480002c0000012a9480002b0000036e9450002b8000011694600027800011d29370002a800002729430002800000aae93b00029000004a293f000298000012e941000268000072e93b000288000012e93f000270000026693d000260000026693c000228000130a92d00025000005ea937000258000012a93a0002180000cfe92f000248000026e937000238000039a9350002400000116936000230000013a935000220000012a934000210000013a9330002000000dfa92700020800004ee92e0001e000011b69220001c000013ea91f0001d00000dfa9230001f000006e69280001e8000084a9260001f8000011692b0001d800004d29270001b0000097a9220001a800008369220001c8000013a9270001b8000012a9260001a00000ba291c00015000020f2909000190000096291c0001780000bce919000198000039291f000170000085a91a000188000012a91f000180000014e91e0001580000f3e911000168000011691c000160000014691b0001180001772907000148000084a9130001380000aa291000014000004ae914000128000081e9100001200000a5290d00013000003629120000f80000bb690a00011000006ee90d00010800005f290d0000e8000085a90a000100000026690e0000f0000039e90c0000a80001be68f60000c800010528ff0000d00000dfa90000007000024568ec0000d8000081e9030000e000004a290500005000020a28ec0000c000005ea9020000b800004be90200009800009528fd0000b0000012e9030000a0000037690000009000009468fa000088000080e8fa0000680000bce8f60000580000b9e8f500008000003828fb00007800003a68fa0000400000a5e8f3000060000022a8f9000048000036e8f70000280000b7e8ef00003800004b28f40000180000b9e8ed0043b850102f08eb000030000022a8f300002000004ca8f000238018c0e6e8e40003b005f052c8ed0003980000b968e70003a800004968ec00036800011868e00003a000003828eb00038800003828ea000390000012a8eb00037000005de8e600037800002728e800036000004b28e50003400000b4e8de00035800001168e600035000001128e500034800003628e200033800004828e000032800003828e0000330000012e8e10002d80001cba8c8000320000012e8df00030800007e28d800031000005ae8d900031800001168dc0002b800018228c700030000003768d80002f800002668d80002e800006e68d30002f000002728d600026000025a28b60002e000003628d30002c000006be8cf0002d000001068d30002c800002328d10002880000dbe8c60002900000b7e8c70002a000006e68ca0002a800004a28cb0002b0000012e8cd000298000012e8cc
set_option maxRecDepth 20000 in
private lemma wBlk9_ok : checkWitBlk 2253 wBlkData9 250 = true := by decide +kernel
private def wBlkData10 : ℕ := 0x1480000d8aab60001500000acaab70000d00002b76a9e00016000002b6abb0001580000166abb0001200000d76ab10000e80001966aa700012800007f6ab3000130000014eab70001000000eaeaac00011800002deab4000110000068eab00000f800007f6aae00010800002baab10000f000003ceaaf0000a80001c42a9c0000e0000015aaaf0000d800002deaad0000c80000542aaa0000c000003d6aaa0000b800007f6aa60000b000006b6aa60000980000c56aa10000a00000832aa3000088000097aaa1000048000196aa9400009000002b6aa4000060000101ea99000080000015aaa30000780000416aa00000680000542a9e000070000015aaa000005800003eea9d008328d0f08a0a85000050000012ea9d006300a74134ea7f0000400000836a960043087b70e00a8500233865b00a4a900000380000416a9600003000002b6a96000028000016aa960003300f40342a920002e00001966a8200031800006aaa8f0003100000812a8d000320000015aa910002f80000946a8a0002e800007eaa8a0002800002446a740002f000002a2a8c0002d0000080ea870002d800002baa8a0002c80000556a870002c000006b2a85000298000101ea7d0002b800006b2a830002b0000054aa830002a800003eea83000288000081ea7f0002a0000014ea8300029000002baa810002600000fd6a7600023000017d2a6f00027800002b6a7e0002480000ea2a74000270000014ea7d000268000014ea7c0002500000416a79000258000015aa7a00024000002baa780002380000146a780002100000fd6a6c0001f800018daa6400022800002c2a74000218000068ea7000022000003eea710001e800014dea630002000000bb6a690001b80001e52a5a0002080000656a6b0001d00000f9aa630001d80000d06a640001980001bfaa580001f00000146a6b0001e000003e6a680001c000006bea650001c80000166a680001a8000093aa610001a00000962a600001b000003eea630001800000a5ea5d0001680001106a5700019000003cea600001880000272a60000148000117ea5400017000006aaa5b00017800002b6a5d0001580000832a5800016000002baa5b00011800017d2a4a0001500000146a5a0000b80003352a3300013800007caa530001400000296a56000128000052aa530001300000296a540001200000166a540000f00001502a44000108000051aa4f000110000013aa5100010000007f6a4b0000f80000676a4b0000c800013d6a40000090000261aa310000e0000081ea470000d00000be6a430000e800002a2a490000d8000014ea4900009800018b6a360000a80000676a430000c00000146a460000b0000013aa450000a0000014ea440000580001652a3300006000013c6a340000680001136a350000700000e8aa3600008800002baa3e000080000014ea3e006338ed80346a2500007800002a2a3b0000300001136a2f00004800007e2a35000040000068ea350000500000146a380000200000bb6a2f000038000014ea3600002800003faa33004320302086aa2a0023401b90074a310003480630074a3200033000003faa2f0003080000b96a280003280000146a2f000318000012ea2e00031000003bea2b000300000066aa280002e00000b92a230002f00000796a250002f800003cea270002d80000542a250002e8000016aa270002900001caea110002880001caea100002d0000066ea200002c80000b9ea1b0002b80000bb6a1a0002a00000e6ea170002c0000054aa1d0002a800007e2a1a000260000135aa100002b00000166a1d0002980000296a1b0002780000542a180002800000166a1a0002680000506a160002700000296a1700025800003cea150002500000526a1300024000008c6a0f000248000014ea140002300000796a0e0002380000272a110002200000a36a0a0002100000caaa070002180000a16a08000228000014ea0e00020800007bea080001e80000cfea030002000000542a080001f000007aea050001f800003e6a070001b800015e69f80001e0000050ea040001900001c4e9f10001d8000054aa020001b00000cca9fb0001d00000146a030001c000006769fe0001c800003ee9ff0001980000b7e9f80001a8000051a9fc0001a0000067a9fa000158000184a9eb000138000225a9e200017800008fe9f500018000006529f6000188000027a9f800017000003e69f600016000006769f3000168000012e9f600015000005269f20001000001d369de000148000014e9f3000140000050e9ef0001280000a129ea0001200000a069e900013000002729ee0000a800028669cf000118000051a9ea00010800009029e60000e800008d29e500011000003d69e80000f8000027a9e80000f0000013a9e800009800019229d40000b800011ba9d90000e000002969e40000d800002669e30000c00000a2e9dc0000d0000014e9e20000c800003d69df0000a000007729db0000b0000014e9df0000800000b1e9d60000780000d9a9d300009000001469dc000088000012e9db00003800015569ca00006800005029d600007000002729d700005800005069d400006000001469d6000050000027a9d4000048000012a9d4000040000014e9d3000030000052a9cf00001800007729cc00002000004d29cd000028000012e9cf000008000068e9ca00001000003ee9cb0003580ec032e9c9000348000066a9c700032800013129bc000350000013a9c90002e80001cd69b200030800010529bb000340000015a9c6
set_option maxRecDepth 20000 in
private lemma wBlk10_ok : checkWitBlk 2503 wBlkData10 250 = true := by decide +kernel
private def wBlkData11 : ℕ := 0x580001462bac000078000072ebb400007000005f2bb4000080000018abb6000060000060abb2000068000017ebb400005000005c6bb0000038000088abad0000480000166bb100004000002debaf00001800011b6ba400002800008baba90042c86c505acba1000030000016abac0000200000182bab0022d824902e0ba60002d00d505a8ba50002a80001472b9b0002c000008aaba20002b00000d3ab9e0002600002146b8f00025000026f6b8a0002b80000476ba100029800005ceb9f0002a0000015aba1000290000043ab9e00028000008bab9a00028800002feb9d0002780000446b9b00027000002c2b9b00026800002deb9a0002280001426b8d000258000015ab9900024000008aab930002380000892b920002480000166b960002100001492b88000230000014eb9400022000005f2b9000020000012d6b860002080000a4eb8b0002180000166b900001b80001e8eb7b0001f00000886b890001e00000a06b870001f800002eab8b0001e80000166b8b0001d800005deb870001c80000772b850001d0000017eb880001b000008c6b820001c0000045ab840001a800008c6b800001900000a2ab7e0001980000742b7f0001a0000017eb820001480001e16b6d0001700000a36b7a00018800002c2b7e0001800000182b7e000178000017eb7d000168000016ab7c000160000016ab7b000150000089eb75000140000087eb740001580000166b780001280000d06b6f00013800002feb75000130000016ab7500012000005bab710001000000feeb6900011000008c6b6d0000f80000baab6a000118000018eb7000010800002feb6e0000d80000b4eb670000f00000166b6d0000e8000017eb6c0000e0000014eb6b0000c80000a2eb640000a8000159eb5b0000c00000cfeb600000d0000018ab670000800001e2eb520000b00000a16b5f0000a00000a12b5e0000b800002ceb6200009800008c6b5d0000900000ba2b5a00006000016cab510000880000716b5b00007000009feb580000680000b4eb5600007800002eab5b0000500000b2ab5400005800006e6b560042e8d9e03c2b4400004000009c2b5200004800002deb560022e0975052cb46000030000072eb5100003800002feb5300001800009d6b4d000028000014eb5200002000002ceb500002f010103b8b4d0002b000013deb420002d8000071eb4a0002d000006eeb490002c800006eeb480002480003722b250002c000002c2b490002b800002feb48000220000373ab220002a8000016ab470002a000002bab450002600001af2b3300029800002deb430002900000446b410002780000886b3d00028800002eab40000280000015ab400002580000b56b380002500000f92b3400027000002deb3c000268000016ab3c0001e0000261ab210002300000deeb3100024000006e6b350001380005b8aaf800023800002ceb360002280000446b340002100000cb6b2d0001e80001256b280002180000416b31000208000072eb2e0001f8000072eb2d00020000002eab2f0001a80001af2b1d0001f00000166b2e0001d80000166b2d0001c80000476b2a0001d0000017eb2b0001b00000b4eb230001b80000446b270001c0000016ab280001a0000071eb230001780000df6b1d0001800000b2ab1e0001980000412b2200019000002a2b22000188000017eb220001700000166b210001080002702b05000168000058ab1c0001500000982b1800016000002bab1c000158000014eb1c000140000099ab15000148000014eb1a000130000057ab160001200000cb6b100000f8000150ab0900012800005bab130001100000716b110001180000446b120000e80001082b080001000000566b0f0000f000006e2b0d0000d80000c82b080000e0000099ab090000900001bceafb0000d0000058ab0a0000c80000832b070000b8000085ab060000c0000043ab080000b0000071eb0500007800014ceafa0000a8000057ab04000098000057ab030000a00000166b05000088000015ab0400008000002b6b02000058000120aaf600007000006eeafd0062f1180097aae1000060000099eaf900006800006e2afa0000480000716af900003000010a2af1000050000017eafb000038000099eaf4000040000058aaf60042d067811deae3000020000087eaf2000028000043aaf40023102440102af20003000d6052eaf00003080000166af30002f800002c2af10002d800009d6aeb0002e00000466aee0002e8000017eaef0002c00000556aeb0002c80000146aed0002b800002b6aeb0002980000df6ae20002a8000085aae50002b0000018aae90002400002356acf0002a000002baae6000288000098eae00002900000412ae3000278000057aae100028000002baae20002680000836add0002580000982adb00027000002ceadf0002600000166adf0002480000812ad9000250000014eadd0002280000da6ad30002300000416ad9000238000016aada0002180000c56ad1000220000098ead20002080000b02ad00001f800011f2aca0001f00001336ac80002100000166ad40002000000166ad30001e80000c46aca0001a80001caeabd0001b000019e2abe0001d8000084eaca0001d000006e2aca0001e00000166acd0001c800007f6ac70001b8000098eac50001980000c2eac20001c0000017eac90001a0000052aac500017800011eaabb0001800000b32abf000188000059eac20001900000166ac400014000019caab100013800019caab0000168000080eabc000170000015aac0
set_option maxRecDepth 20000 in
private lemma wBlk11_ok : checkWitBlk 2753 wBlkData11 250 = true := by decide +kernel
private def wBlkData12 : ℕ := 0x700000c8ecac000040000162aca5000080000018ecb10000780000322caf00006000001becaf000058000018ecae0000300000acaca7000048000016acac0000200000f9eca20000280000652ca70062a8610053ac9f0042a047c06cac9f0022982e80a0ac9e00023815c2972c8b0002680001922c96000278000147ac9800028800004caca1000290000018aca20002400001c42c900002700000946c9b00028000001a6c9f00026000004aec9c0002100002d7ac810002580000182c9c000250000018ac9b0002300000c9ac93000248000031ac9800021800012d6c8d00022800007e2c930001a800034d2c750001d000020d2c8100022000004b2c920002080000f86c8a0001b000020a2c7e0001f80000dfac890001e00000dfac880001f0000098ec8a000200000017ec8e0001e800004b2c8b0001d800004cac8a0001600002b6ac700001c800004aec880001c000002f6c880001b8000018ac880001980000c82c800001700001a7ac760001680001912c760001a0000017ec840001880000652c800001900000322c81000180000031ac800001780000482c7e0001480000c82c78000158000066ec7b0001400000abac770001500000182c7c0001300000c22c740001200000aa2c740001380000182c790001100000aa2c720001280000182c7700011800004b2c74000108000031ac740000f00000796c70000100000018ec730000f8000017ec720000e8000030ac700000c800012d6c650000e0000030ac6e0000d80000946c690000a00001736c5f0000900001bb6c5b0000d0000018ec6b0000c0000060ac670000a80000796c650000b80000182c680000b0000017ec67000038000313ac4700009800002fec640000780000f86c5b000088000018ac63000080000018ac620000580000f9ac580000500000deec58000070000031ac5e000068000017ec5e0000600000332c5c00004800007aec5800002000016aec4d00004000008fec550000280000d8ac510062a873c020ac4e0042985cc098ec4a000030000018ac560022b82bf0084c520002a0146050ac500002b00000182c530002880000abac4c0002800000c3ec4a000290000030ac4f00027000007aec4b0002780000472c4c000268000078ec4900025000010b2c420002580000796c47000260000018ac4a000248000093ac44000240000078ec44000238000060ac440002300000aa2c400002280000aa2c3f0001f80001b46c33000200000138ec370002180000edac390002080000d8ac390002100000aa2c3a00022000004a2c3d0001f00000dbec360001a00002182c280001d8000124ac3100018000022dec250001e80000322c390001c00000f16c300001e0000031ac370001c80000476c350001d00000182c360001b000005f2c320001b800002fec330001a8000018ec3300019800002fec31000190000018ec31000188000017ec300001580001516c22000178000018ec2e0001700000466c2b0001480000d72c240001680000772c270001400000a4ec2400016000002f6c28000150000018ec280001380000482c2500013000002f6c250001280000496c23000120000030ac23000118000017ec230000f800010b2c180001100000322c200000c80001976c100001080000472c1d000100000031ac1d0000f00000496c1b0000e00000602c190000e800002fec1a0000d00000472c180000d8000018ac190000c00000652c150000780001ce2c050000b80000496c14000080000168ec070000a800005eac110000b0000031ac120000a0000018ac12000098000018ec1100009000002fec0f0022817f51f4cbdb000088000016ac0e000050000150ac0000007000002eac0b0000600000926c060000480000ef2c01000068000016ac09000058000017ec08000010000165abf90000300000902c010000400000496c0300003800002eac030000280000182c0300002000002eac010002b8306018abfd000018000018ac000002c0000018abff000288000193abee0002900001652bef0002b000002f6bfb000258000193abeb0002a8000018abfa0002a000005f2bf60002680000d46bf0000298000030abf600027800005c6bf30002700000476bf300026000002f6bf30002500000602bf00002480000d8abea00022000011eabe60002280000d46be80002300000a5ebe900023800005eabeb0002400000182bed00021000005eabe9000218000018abeb0001f80000edabe10002080000322be80002000000752be40001e80001336bdb0001f0000104ebdc0001e00000ee6bdc0001c80000d5abdc0001d00000a4ebdd0001b800008febdd0001c00000602bde0001d8000015abe00001b00000476bdd00016800020e6bc9000160000225abc700017800017f6bcd0001900001052bd10001a8000045abd80001800000d5abd10001a00000482bd600019800002febd60001880000482bd40001500000d42bcd0001700000182bd400015800005debd00001200001336bc60001400000752bcd00013800005f2bcd000148000018ebcf0000d800021e6bb80001280000466bcb000130000017ebcc0001080000a4ebc5000110000043abc80001180000166bc900010000002f6bc70000f80000182bc70000f0000060abc30000c8000102abbb0000e00000466bc20000e8000017ebc30000b80000886bbd0000d000002eabc00000c000002b6bbf0000b00000496bbd0000a80000466bbc0000880000a2ebb70000a00000446bba0000900000476bb9000098000016abba
set_option maxRecDepth 20000 in
private lemma wBlk12_ok : checkWitBlk 3003 wBlkData12 250 = true := by decide +kernel
private def wBlkData13 : ℕ := 0xf800001a6dad0000c80001256da20000f00000346daa0000e0000087eda60000d0000088ada50000e800001cada80000b00000d72da00000b80000382da50000980000ba2d9f0000900000b92d9e0000a00000506da10000a800001cada20000700001246d97000088000035ed9f0042719ab0714d7d0000600000f1ad96000078000051ad9b00008000001c6d9c000068000036ed9a0000480000b9ed9400005800001a6d9900005000001a6d98002248c4b1270d7e000040000034ad95000018000104ed8c0000380000346d9300003000001a6d9300002800001bed92000020000018ed910002300ca1e12d7e0002600000a06d8a0002680000502d8c00025000006aad8a0002580000346d8b00021000018bed7d00024000001a6d8a000238000068ed860002080001082d7f0002280000346d8600022000001a6d86000218000050ed8300020000004d6d820001f80000832d7f0001e80000be6d7c0001a800024a6d6c0001f00000362d7f0001c800010b2d760001d8000084ad7a0001e00000392d7c0001c00000836d780001d000001a6d7b0001b80000346d790001b0000035ed780001780001da2d670001a000006bed740001980000be6d7000014800025fad5f00014000025fad5e0001900000502d71000180000099ad6d0001880000652d6e00017000004d6d6e00013800018eed6100016800001a6d6e0001600000362d6c00012800013eed6100015800001bed6b00015000001c6d6a0001200000d46d62000130000039ed6700011800007f6d630001000001046d5d0001100000676d620000d800020f6d510001080000506d610000c00001f46d500000f00000b92d5b0000e80000b66d5a0000f800001a6d5f0000c8000107ed550000d00000d3ad560000e000001c6d5c0000b00000eaed530000700002e12d3f0000b80000322d580000a8000067ad5500008800016cad4a00009000011d2d4c000098000084ed510000800001052d4b0000a00000182d53000068000159ed46000060000176ed440000480001df2d3f0000780000376d4e0000280001d86d3d006271006077ad360000200001bfad3c0000580000502d4900005000004eed480000380000836d450000300000836d4400004000001a6d470042804a705ccd3e0022883030410d4000023814b1e0cd3100027800006bed40000268000068ed3f00021000023ded2c00026000004cad3e0002480000cfed380002400000b3ed380002580000346d3c000250000031ad3b0002300000832d370002180000d42d330001f80000edad310002280000376d37000220000018ed37000208000035ed35000200000018ed350001f0000018ad340001e80000836d2f0001e00000812d2e0001a00001b6ed210001c000011c2d260001d0000081ed2b0001d800004b2d2c0001a80000b32d270001c80000346d2b0001b80000332d2a0001b0000018ad2a00019800004eed27000190000080ed2400017000011b6d1d0001800000b56d20000188000035ed2400016800009c2d1f00017800004d6d21000158000099ad1d000160000018ad210001200001eced0e0001400000cb6d18000148000097ad190001380000812d19000150000017ed1c0001280000d06d140001180000eaad1200013000001a6d190001100000b3ed120000f8000099ad12000100000066ad13000108000034ad140000f000007f6d100000d80000e6ed0b0000e800004d2d100000d00000e9ed090000e0000017ed100000a8000201ecfc0000c8000068ed0b0000b00000eaed050000c000004d2d0a0000b80000332d0a000060000269ecf30000980001492cfd0000480002686cf10000800001336cfc0000a0000066ed030000780000eaacfd000090000067ad0100008800004eed0100005000011c2cf800007000004b2cff000068000034acff0000400000e9ecf70000580000332cfd008288ca206c2cea006280afb0a04ce9000038000034acfa0042987b5006ccf1000030000018ecf90022784810b70cec00002800001a6cf70002a0157006ccf5000290000031acf4000260000165ace70002300001ce2ce2000258000117ace800027000001a6cf100026800004aecee0002380000e8ace700025000007facea000248000067acea000218000135ace1000240000018aceb0002080000e3ece20002280000346ce800021000007e2ce4000220000018ace7000170000478acba000200000035ece40001f80000656ce10001f0000063ace00001e00000b02cdc0001e800007facdd0001d00000676cdd0001d80000332cde0001c80000652cdb0001c00000832cd90001a800009c2cd70001b8000034acda0001b0000031acd90001a0000018ecd90001880000fdaccf000198000066acd40001800000ca6ccf00019000004aecd30001600000f86ccb0001500000f92cca00017800007cacce0001400000f9acc8000168000031accf000158000018accf0001480000332ccd0001380000c7acc60001280000c9acc50001300000982cc6000118000098ecc50000a00003c9aca40001200000332cc700010000011bacbd00011000004a2cc40000e80000e6ecbd0000f800009c2cbf0000a800027becab00010800001becc20000f00000182cc10000b8000162acb30000e000007facbb0000c00000e4ecb60000d000004aecbb0000d8000018acbc0000900001606cae0000c8000018acba0000b00000322cb80000980000c82cb10000680001922ca80000500001e0eca40000880000946cb00000380001c4eca3
set_option maxRecDepth 20000 in
private lemma wBlk13_ok : checkWitBlk 3253 wBlkData13 250 = true := by decide +kernel
private def wBlkData14 : ℕ := 0x1e000001beea70001400004d92e7b0001d00000716ea20001b0000171ae980001c800001d2ea30001c00000902e9e00019800018dae940001a0000135ae960001a80000aa2e9a0001b800001dee9e00018000014f6e920001600001a1ee8e00018800008bae97000168000115ae9100019000001bee9900017000006e2e950001780000362e960001380001712e8a0001500000e26e8e00013000011dee8b000100000204ae8200015800001e2e920001480000392e900001100000caae8a0001280000392e8e00012000001c6e8e00011800001cae8d0000e8000102ae8400010800001a6e8b0000f800001cae8a0000f000003a6e880000d00000aa2e830000d800006e2e840000e000001c6e860000c800001bee850000b0000100ae7c0000c000001c6e830000800001aaae740000b800001d2e810000900000fdae780000880000dfae780000a80000382e7d0000a000001c6e7d00009800001e2e7c0000700000dfae740000300002deee6100007800001bee79000068000054ae760000600000556e7500005000008c6e7200625118d03dce6000005800001c6e740000380000abae6e0000480000382e71000040000039ae700000200000feee680042586f50234e670022405200576e660000280000382e6c0002481a30574e680002100001a9ee5d000238000052ae6800022000011d2e600001b800040fae440002180000c5ee610002280000716e6300023000001c6e650001d0000213ae5200020000008c6e5f00020800001bee620001d800016a2e550001c80001a02e520001f800001bee5f0001f00000542e5c0001e8000054ae5b0001e00000392e5b0001a800014dee500001580002d2ee410001a00000fc2e510001c0000018ee580001880001492e4c0001b0000036ee55000198000035ee540001800000c0ee4e000190000050ee51000178000089ee4e000170000071ee4e000168000054ae4e0001600000376e4e000150000050ee4c000148000089ee490001200001346e420001380000c22e45000140000036ee490001100000fd6e41000130000036ee4700012800001c6e4700011800001d2e46000108000036ee440000f00000a52e3f0000f800006e2e400001000000346e410000e80000556e3f0000d000014f6e350000e000001bee3f0000c00000f9ee360000d8000050ee3b0000c800008c6e380000b00000f9ee3300009000014aee2f0000b8000050ee370000a000006e2e350000a80000382e36000098000036ee35000088000052ae3300006800014f6e290000700000deee2c0000800000526e300000780000382e30000058000117ae270000600000c46e290000400001136e2500a25108d04f4e180000480000a2ae27000050000036ee2a0000380000a4ee25000030000114ae200082407fb0b9ce19006260639032ce1f004268477032ce200022582b404e6e200001e01103136e0700027000001c6e2300024800006b6e1f0002380000506e1f0002300000362e1f00022800001cae1f0001e80001eb2e0d0002080001292e1300021800008bae180001f00001492e1000022000001cae1a0002100000346e180001f800008aae1400018000031b2dfb00020000001a6e160001b00001b7ae060001d80000392e130001d000004eee110001c800006b6e0f0001a0000147ae060001c000001c6e100001a80000da6e080001b80000382e0d0001880000f3ae05000198000052ae0a000190000050ee090001780000a36e0500013800023aedf5000158000196adfa0001680000506e0500017000001c6e060001600000a06e000001500000f6adfc0001400000deedfc0001200001312df800014800006eedfe00013000006e6dfd000128000050edfd0000980004172dd900011800006eedfa0001100000a2edf70000f80001106df20001000000d9adf30001080000a36df40000f0000087edf40000d00001646deb0000e80000376df50000e00000892df10000c00000f76dec0000d8000036edf20000c800006dadef0000a80001186de80000b800006e2ded0000b00000506ded0000880000f86de60000900000892de90000a0000034adeb00008000006dade80000700000502de800007800001a6de90000680000c0ede20000500000baade1000058000084ede2000060000034ade40062390ad1378dc60000400000a36dde000048000035ede1000030000052addf00003800001a6de0000028000035edde0042586760ae6dd10022684b60446dd60000200000362ddb00027015100ccdda000260000050edd80002500000baadd300022000013eedcd00024000006b6dd40002480000362dd5000230000050edd3000228000031add30002100001106dca000200000129adc80002180000542dcf0001f00001256dc60001c00001c6adbf0002080000182dce0001980002db6db30001f800001a6dcc0001e800004eedc90001d800006aadc70001e000001c6dc90001d0000035edc70001c800001bedc70001100005182d970001a0000129edbb0001b8000050edc20001b0000052adc10000c00005f02d8b0001a800001bedc1000190000050edbe0001880000332dbe0001800000376dbd0001700000f9edb50001000003172da0000148000193adad000178000036edb9000168000034adb800016000004eedb6000150000084edb3000158000018edb6000128000113edac0001380000566db200014000001cadb30001200000a12dad000130000036edb000011800004eedae000108000051adad0000d8000176eda1
set_option maxRecDepth 20000 in
private lemma wBlk14_ok : checkWitBlk 3503 wBlkData14 250 = true := by decide +kernel
private def wBlkData15 : ℕ := 0x1180000b2af9c0000f00001fdef9000012000001f6f9f00011000003cef9d00010800001def9d00010000001def9c0000e000014aef910000f800001d2f9a000090000311ef800000e8000059ef960000d0000168ef8c00009800021faf850000d8000058af930000a80001862f8800007000027f2f7f0000c00000752f8f0000c800001e2f910000b800001f6f900000b000001e2f8f0000a000003d6f8d00008800005eaf8b0000580001a5af7f00008000003cef8a00007800001e2f8a0000680000962f850000280002176f770000380001646f7c00006000001d2f860000500000392f8400004800001e2f84000040000039ef820000300000952f7e0000200000b3ef7c0042205bd018cf7a000018000078ef7c0022101fd052cf7a00020801c107af7500021800001c6f7c0001f80000b3ef760002000000772f770001f00000766f760001d8000184af6c0001b00002572f640001e800005baf740001e000005c6f730001d00000b2af6f0001c80000946f6f0001a8000147af680001c000003d6f700001b8000039af6f00019000014aef650001800001492f640001a0000039ef6c00019800001def6c0001780000ef2f640001480001a42f5d00018800001def690001680000b4ef630001500000d0af6100017000001e2f6600016000003d6f6400015800001c6f640001380000796f6000014000003d6f6100013000005baf5f0001280000946f5c0001180000b26f5a000120000039ef5d0000f8000129ef540001000000cfef5600011000001caf5b0000e00000e8af5300010800001e2f590000f000001c6f580000e80000392f560000c80000eaef4f0000d800003a6f540000d000001e2f540000a000020e6f420000b80001246f490000a800017d2f450000b00001286f470000c000001caf4f0000880001bcaf4000008000019e2f400000680001b9af3e000060000213af3a00007000010a6f4200009800003d6f48000090000039af47000038000238af3500007800001d2f460000300001df2f360000480000ef2f3d00005800005aef41006238e62049af3100005000001def4100002000010d2f3800004000005baf3d0042186eb0d98f30000028000039af3c00222833409fef3400022015a0bbaf340001e00002a22f24000230000039ef38000210000071ef350001e80001f6af270001d80001daaf270002080000946f310001f80000ccaf2e0002000000392f320001f0000075af2f0001d00001082f290001c80000eaaf290001b8000124af260001680003526f120001a8000125ef240001b00000946f280001c000001def2b00019000017d2f1e0001a00000b02f24000188000126af1f0001480002876f1200019800001caf260001780000eaef1e0001580001b8ef1600018000001d2f2300015000015daf170001200001d0ef1200017000001bef200001400000e8af1800016000001caf1e0001280000c7af17000130000051af1a000138000018ef1b0000b000041c6ef70001100000952f1500011800001c6f180000e00001eb2f070001000000902f1200010800001d2f150000e8000120ef0b0000f0000075af100000f800001d2f120000900003896ef30000d00001246f070000d80000742f0c0000c00000ccaf080000a800017baf010000c800005baf0a0000b80000916f070000780002686ef60000580002a0aef30000a00000acaf030000700001f46ef700004800022deef40000400002122ef40000880000b1eeff0000980000202f03000080000093aefe0000200001b7aef30000600000916efc000068000039aefe000050000039eefd0000180000eaaef6000038000039eefb00003000001deefb00002800001e2efa00423049c0552ef20022382dc01aeef50002281170c94ef00001c00003d82ed50002100000c9aeef000220000071eef10002180000556ef10002080000566ef0000200000039aef00001f80000542eee0001b00002d26ed70001d000015caee30001e00000cb6ee70001f000001deeec0001e800001d2eeb00018000030ceed00001d800001d2ee90001b8000120aedf0001300003f22ec50001c800001d2ee60001400003442ec9000198000120aedb0001480002b36ecc0001a800001d2ee20001880000feeed90001a00000392edf0001900000542edd0001780000916eda0001380001b16ecf000170000039eedb0001580000c8eed50001600000916ed600016800001d2ed9000150000039eed700012000008feed3000128000039eed50000e00002272ec30000f00001ceaec500011800001caed3000110000057aed00000b0000265aebd000100000059eece00010800001e2ecf0000f8000071eecb0000e8000058aecb0000d800005baeca0000780002b36eb40000d0000039eec90000c80000566ec70000c0000035eec70000b800001f6ec70000a8000039eec50000980000c92ebf0000900000ca6ebe0000a0000058aec10000800000742ebf0000880000376ec0000060000159eeb5000070000039aebe000020000256aeaa000048000120eeb400003800018e6eaf00006800001c6ebb00005800001e2eba000050000039eeb80000400000382eb70000080001352ead0000180000c46eb00000280000542eb300003000001c6eb40002302ce0182eb000001000001caeb20002200000aa2eac000208000120eea70002280000382eae00021800001e2eae0002100000556eab0001f00000caaea600020000001c6eab0001f80000382ea90001d80000caaea30001e800001e2ea8
set_option maxRecDepth 20000 in
private lemma wBlk15_ok : checkWitBlk 3753 wBlkData15 250 = true := by decide +kernel
private def wBlkData16 : ℕ := 0x10800003fb09a0000a0000273b0870000b80001d8708b0000f0000020f0980000d800005f30950000d000003fb0950000c800009c30910000a80000fb708d0000c000003d70920000880001a570860000b000001f70910000900000e2708a0000980000a1308b0000380003c0307100005000027db07a000080000041708b000078000020f08b00007000003e7089000068000041308800620957a024b07200006000003d708600005800005f308400004800009d7081004160dab5f0504700004000003fb0820000280000fd707b0021e07a0161f06f0002105b3003d07b00003000003d707e000020000020307e00020000003ef07c0001f800001e307c0001e80000a130770001f000001d307a0001d8000084b0760001c800009fb0740001c00000bb70720001d000001f70760001b8000098f071000198000156b06a0001a80000db306d0001b000009d706e00018800013c70680001a000003bf06f00019000003fb06e0001700001b470610001800000da7067000178000115b0640001400001d6f05d000148000197305e00015800011bb0610001680000bf706300012000023a3056000130000138f05d00015000003ef0640001380000b9f05f000128000099f05f000110000159f05800010000019c705500010800015cb05600011800007e305c0000f000011bb0560000d00001ba70500000f800007e30590000e80000d8b0550000e00000b930550000a80001be704c0000d800007f70550000c00000c1b0520000b0000101f04f0000c800003ef0540000b800006270520000780001f670440000a000001e30520000900000f9b04a0000800000f9f04900009800005df04d00005800019cb04200008800003d704c0000680000c1b0470000400001b6f03e00007000001f704a00006000003e704800005000003fb04700004800001f70470000300000d73040004168cd9461d01500003800005c704200002800005c704100220070b0de5035000020000021f04100001800001f70400002080fd041103d0001e80000de30380001d8000251f02b0001f000005eb03a0001f8000020303b0001b000023070290001e000001df0390001800002a7b0230001b8000156b02d0001d00000bab0310001c00000d7302f0001a80000d5b02e0001c800005bb0310001980000f3f02b0001900000d3b02b0001a000001df030000188000078f02c00017000005cf02c000178000020302d000160000020302c000150000115b023000158000099f0260001400000d8b0230001380000ba302300014800003cf0260001200000da702000013000005bb02300012800005df02200011800005eb0210001080000d7701c0000f0000172701600011000005bb01e00010000003cf01e0000c00001b6f0110000f800001f701d0000e00000f9b0150000c80000f9b0140000e800003fb0190000d000007bf0160000d800003fb0170000b800002030170000a800005f30140000b0000020f0150000a00000d8b00e0000980000b9300e0000680001ceb0040000880000b9700c000070000153300600009000003fb00e00008000003e700d0000600000d4300700007800003bf00b0000500000b9f006000048000097b00600005800001df00900620915b07c4ff300004000005c70050000300000b9300100003800001df0050042109c101f8ffa0000200000baaffe0022005e109a8ff8000028000021f00100000000003d6fff00021800001f6fff0001f00000d76ff80001f800007aeffa0001c80001732ff10001e80000f9aff40001c00001336ff10001d00000b96ff40001d800005ceff60001e000001f6ff70001b8000078eff30001980000f6afee0001a800009aaff00001a000007aeff00001b00000202ff20001900000d8afeb000170000152efe60001800000d5afe90001780000d5afe800018800001cafed0001680000bb6fe70001580000fa6fe4000148000135afe100016000007e2fe6000110000222afd70001500000796fe400014000005aefe400013800005bafe30001300000b4efdf00010800014aefd9000118000098efde00012800001d2fe10001200000202fe00001000000982fdb0000e80000d8afd80000f800005eafdb0000e000009c2fd80000f000001e2fdb0000d800003d6fd90000c80001502fcf0000b000018b6fcc0000780002dc2fc00000d000001defd60000900001906fc90000c000007e2fd10000b800005aefd10000a800005aefd000009800005bafcf0000a000001e2fd00000700001c42fc10081f1d50229af9e00008800003d6fcc00008000003a6fcb000048000201efbb0000500001c3afbc000068000093afc50000300001a56fbb000060000039efc6006200e5b1eb0fa8004210c7614eafae0000380000982fc000005800001f6fc300004000001cafc20022204d80f12fb500002800005cefbe0001c00fb3304fa40001b00003526fa300023000003eefbc00022800001defbc00021800005bafb90001a80002d86fa30001d80001312fb000020800003d6fb70001f800003cefb60001e800003befb50001e000001c6fb50001d000003befb30001c800001c6fb30001900001c5efa40001b800003eefb00001780001a3efa300018000014c2fa50001a000005bafac0001880000b32fa800019800001e2fac0001400001df2f9c0001600000b92fa500016800007e2fa600017000001f6fa800015800001defa700015000001befa60001300000f1af9e00014800001c6fa40001280000d46f9d00013800003d6fa1
set_option maxRecDepth 20000 in
private lemma wBlk16_ok : checkWitBlk 4003 wBlkData16 250 = true := by decide +kernel
private def wBlkData17 : ℕ := 0x130000043b19400011800012e318c0001200000c9318e000128000022b1920001100000c2318c0000e80001d1f1830001080000e3f1890001000000c7b1890000f00000c8f1880000f800008871890000a000034431730000e00000ea31840000c0000212317a0000a800027771760000680003a4316c0000d0000108317f0000880001f2b1770000b800014df17b0000d8000022b1830000c8000022b1820000900000e9f17b000078000193b1750000b0000021b17f000098000020f17e00007000010e317600008000008871790000580000ca7176000060000084f17700002800027ab1670000480000ec31720000300001f67169000050000066f1740000400000a531710061c0b65170115f0041f0965046d1690021e873b0681169000020000084f16e000038000022b1700001d010512d51660001e00000a5f16a0001d80000a131690001c80000c3f167000190000234f15b0001b00000e6f1640001b800004171680001980000c931630001a8000043b1660001a0000022b16600017000012ab15d0001780000ea315e000188000060b161000180000043b1610001600000ea315b00015000010bf159000158000083715c000168000020f15e000148000084f15a0000a800056df133000140000022b15b0001380000833157000128000107f152000130000062715600011800010bf1500000f00001eff148000100000129f14d000120000020f154000108000084b15000011000002371520000f8000081314e0000c000018bf1450000e00000c8314a0000c800010b31470000e8000020f14d0000d800001f714c0000d0000023714b0000b8000043b1490000b000004131480000a00000a07144000090000123b13f00009800007fb143000080000124b13d0000880000a2f140000070000105313c0000780000a2f13e0000680000c5f13c000058000104f1390000500000e3f13900006000003d713d0000400001067136000048000041313b0000300000a17137000028000107f133000038000020313900000000012b31300000100000c7b1320000200000237136000018000021b13500000800002031340001d00000c7b12e0001d800002331320001c8000106712a0001c00000e6f12a0001980001ad31230001b0000125f1260001a8000106712600019000014c312300012000049bb1080001b8000021f12a0001a0000022b1290001700001ea711a0001000004b631030001880000c3f121000168000147311c000180000063b1220001400001637119000178000022b122000158000062711f000160000020f12000015000001f711f00014800001c711e000138000022b11d000128000063b11a000130000021f11b00011800006031180001080000c4711400011000002331180000f00000e6f1110000f80000a4f1120000e800008371120000d80000c2f10f0000e000007eb1100000a00001a3f1060000b8000104310a0000d0000084b10d0000c0000080f10c0000c8000020f10e0000b000003fb10c0000a8000020f10c000098000021f10b0000900001043103000088000120b101000060000248f0f7000078000123b0ff00005800026d30f4000080000044710400003800026930f20000680000c0f0fe00002800026930f0000070000041310000004000014930f7000030000147b0f6000050000084b0fb00004800006270fb0061a08f82e770dd0041f86f708190f10021e04fc1c770e80002002fe040b0f500002000001f70f80001b8000246f0e60001d0000185f0eb0001a8000225b0e50001f00000a2f0f00001e80000a2f0ef0001c80000a170ee0001d800003e70f00001c0000060b0ee0001b0000060b0ed0001980000a370ea0001900000a130e900018800008370e900018000008370e80001780000e6f0e400015000018630de000158000107f0e10001600000c3f0e200017000001e30e600016800002030e50001300000f9f0dd000148000020f0e300013800007a30df00014000003ef0e0000128000020f0e000012000006270dd0000b0000430b0be00011800008130da000110000143f0d30000e8000207f0cc0000f00001a7f0ce0001080000a130d50000e000016530ce0000d800014630ce000100000021b0d60000f8000063b0d30000d00000a070d00000c8000080f0d00000a00001ddf0c40061dac6c0adf0a00000b800008130cd0000c000003ef0ce0000780001dab0c000004000037df0b20000a800001f70cc00009800003fb0ca00006800019cb0be00009000005f30c700008800004170c700008000002030c70000480001c3b0b9000070000021b0c500005000013fb0bb00006000001f70c300005800004170c10000380000c0f0bc0000200000fef0b9000028000060b0bd00003000002030be0041f0485049d0b70021f827f049d0b80002000a200bf0bb0001e800003fb0b90001e000003ef0b80001a0000285f0a50001d000008370b40001c8000081f0b30001b80000dfb0af0001c0000081f0b10001800001a9f0a70001b0000080f0af000188000129b0a90001900000e6f0aa0001a800003ef0ae000198000022b0ae00017800004170ac000140000219309c0001600000fb70a400017000005eb0a800016800005eb0a700015800007bf0a500012000019d709b00014800009c30a200015000005c70a300013000007eb0a100013800004130a200012800002030a20000e00002b6b08c0000e8000256b08e000118000080f09c0000f800017bb09300011000005cf09b0001000000f87095
set_option maxRecDepth 20000 in
private lemma wBlk17_ok : checkWitBlk 4253 wBlkData17 250 = true := by decide +kernel
private def wBlkData18 : ℕ := 0x40000043b28e0000300000b2b28a00219843c280f27800019020c2a4f2780001d8000046728a0001c000013df2820001d000008d32860001b000013b32800001600002feb2720001880001e872790001a800008d32820001b8000020f2840001a000004672820001400002d9f26e000148000293f26f000168000114b279000178000068f27d000180000024b27e000170000023727d000150000047327b0001180001e1b26e0001380000f3f27400012000013472710001300000aaf2740001280000aa32730001100000abb272000100000119726e0000b80003ef72580000f800015db26a00010800002332720000b0000339f25a0000880003c5f2550000e8000117b2680000f0000046726d0000e00000acb2690000700003c5f2510000d00000abb2670000d8000021b26a0000c8000065726700009000019d725d0000c0000020f2670000a8000068f2640000a0000046726400009800002332640000780000893260000080000021f262000030000360b2490081a1ae71c5523b00005800013472570000500001313256000068000065725b0061d1245025124b000060000020f25b00003800017d32500000480000cff2540041c89d406af24d0021d87be0247250000040000022b25600002800004772540001e010b02452530001b000015b324a0001c0000021f2520001b8000089324e00019000017eb24600018800017f72450001a8000021b24e000198000044724c0001800000d7724700017000013df243000178000066f2480001680000f1b2430001600000cf3243000128000270323600013000022d3237000148000115b23e000150000068f242000158000021f2430001380000cf323d0000d80002f9722c00014000002332400001000001c2f233000120000067723c0000f80001bfb23100011000008ab239000118000045b23a0000e0000115b233000108000021f2390000e800008872350000f000004672360000d0000022b2360000c00000abb2310000c8000066f23200009000026cf2220000a00001a1f22700008000022732220000b8000020f2300000b0000023722f0000a8000021f22e00006000026db21c0000280003a13212000098000022b22b000088000023722a0000480001e4b21c00007000008c7225000078000043b2260000680000233226000058000089f2220000500000893221000040000066b221000038000066b2200061d8be7019d216000030000021f2200041e07940197218000020000021f21e00218835d31252040001c815a0c672160001d0000043b21a0001a000024f320a0001b8000119721200016800031bf2020001c000004672160001a8000135320e0001b000006772130001900000edb20e000178000157b20a00019800006572100001800000cf320c00015800017bb2060001600001353207000170000022b20e000150000152720400010800037ef1f300013800024a71fb0001480000cab20500012000020731fb0000e000035ab1f00001180001c431fb0001100001e631f90001400000b0320100013000008d32010000d8000220b1f4000128000022b2020000f000014f71f80000e800012ef1f8000058000618f1d20000f8000063b1fc000100000021b1fd0000d000008931f900008800035131e30000a800017331f00000b000013131f10000b80000ea31f20000c800003fb1f60000c0000021b1f60081b27911d791c30000980000ee71ee0000a000006771f10000680001fa71e4000090000045b1f00000500002cab1dc0000380002ef71da000080000063b1ec00007000008ab1ea000078000045b1eb00006000008871e8000048000156b1e10061e8e14082b1d9000040000113f1e10000280000f171e10041407a45cc31b40021f058a08231dd00003000002371e40001c812c129f1da0001d00000ea31dc0001e000006771df00018800025fb1cf0001d8000020f1df0001c000008931db0001b800006531db0001a8000084b1d900017000026331ca0001a0000020f1da00019000008931d6000198000021b1d800018000004671d60001600001b471ca00016800015031cc000178000084b1d100010000041631b50001500000eab1cc0000d80003fcf1b4000148000088b1cd00015800002331cf0001300000c7b1c90001200000ec31c7000138000022b1cc000128000022b1cb0001180000eab1c40000e00001e0f1bc000110000087f1c50000f0000135b1bf0000c800019ef1bb000108000045b1c40000e800008bb1c10000f800002371c30000d0000088b1bf0000b800014ff1b80000c0000063b1be00009800014c71b60000a000010d31b70000780001b8f1b10000b000002031bc0000a800004131ba0000800000edb1b400008800006771b7000090000020f1b8000068000088b1b4000070000043b1b5000060000043b1b40000500000a4f1b000004000010d31ac00005800002031b200004800004731b00000380000aa31ac0000280000c7b1aa000030000084b1ab00001800010bf1a60000200000cb71a70041e048403931a60021c82700bd31a30001d804e07971a60001b0000149319f0001d0000043b1a60001b80000a371a20001c000004131a4000160000326318d0001680002c1318f000138000387b188000188000130b1990001a00000aaf19c0001a8000043b19e000198000044719d000190000020319d0001780000c93197000180000021f19b00017000006571980001500000e971930001400000e6f192000158000066b1950001480000413195
set_option maxRecDepth 20000 in
private lemma wBlk18_ok : checkWitBlk 4503 wBlkData18 250 = true := by decide +kernel
private def wBlkData19 : ℕ := 0x118000021f3870001100000b933820000b000044c736800010800004af3830000f8000092738000010000004733810000f0000024b3810000d800014633780000e8000044737e0000700004b6335e0000d0000100b3770000e0000024b37c0000c000014cf3730000b8000124b3730000c800007173770000780002fab3640000a80000b273730000400003b4f35d0000800001b8f36a0000a0000026f374000098000022b3730000880000dfb36d000090000071f36f0021a1dd2149b34e00004800016af36600006800004a336d000060000021f36d00005000006e336a000058000022b36b0000300000df73650000280000b9f365000038000026736800002000004af366000018000026f3660001b847d0479360000010000022b3640001b00000927360000198000124735b0001a80000483360000178000269335000018800006bf35d000190000023335e00018000006e335b0001680001913352000138000248f34c00011800034473440001580000da735400017000006e33560001600000477356000150000024b35600014800006b735300014000004a33530001280000b5734f000130000021f3520000d8000388b3390001100000f9b34a000120000022b34f0000e000026db33e0000f000014af34500010800006ef34a0000900004b3b32b00010000004973490000f800002673490000e800009173450000400005fcf31e0000d00000917343000070000421b3290000c00000b3f3400000c800004733420000b800006e33400000b0000049734000009800016df3370000a8000095333c00008000019073340000a0000046733c0041b1ff4046f31f0000600001d8732f00008800004b33390000780000497338000050000143f3300000280001fdf32a0000680000497335000038000100b32f000058000021f33400004800004af332000018000100b32c000030000027b3310021b8495020932c000020000021f32f0001a80270b0132a000168000263331d00019800008bb3290001a0000024b32b000190000049732900018800004833280001800000b7f32400017000009033240001780000497325000128000288b3140001600000467323000150000125731c00015800006db3200001400000fa731b00013000011c3319000148000047731e0001200000f9b318000138000024b31d0000f80001dab3100000e00002afb3090001100000db331500011800004bf318000100000092731500010800004a33160000d00001a7f30b0000e80000fa730f0000b8000185f30a0000f000004473120000d80000477311000098000285f3000000c8000026f3100000c0000023730f0000b00000b1f30a0000a80000b2b3090000700001f672ff0000a0000048330a0000900000d773050000880000d5b30400a1ba32e154b2e000007800008d330400008000004733050000600000b033010000480001f772f700006800002373030000580000b3f2fe0081a13b5207d2e200004000011f32f90000300001d0f2f300005000004672fd006180aa62dbf2e000003800004972fb0041a862d19a12eb0021d83ee03632f60001e01bc03632f70001c000013df2f00001c80000b332f30001d000006b32f40001b00000b3f2f10001700001f2b2e70001980000d8b2ee0001880000f932ec0001680001aab2e600015800018832e600019000002332ef000178000022b2ee0001600000b5b2e9000148000147b2e40001500000b572e70001200001aab2df00014000009032e600010800020f32da0001280000d472e200013800006ab2e4000130000045b2e40000f800016372db000110000066b2e100011800002332e20000f00000fa72db00010000004b32df0000e00000aef2db0000e8000068f2dc0000d000014272d50000c8000143f2d40000d800002672db0000b0000168f2d10000c00000b4f2d50000a800014432d00000b800006bf2d5000070000256b2c60000880001a7b2ca0000a000008c72d100008000015cb2ca00009000008c72cf000098000021b2d10000680000cff2cb0000580001aab2c400007800002372ce00006000004a32cc00416162335692a10000500000b2b2c70000480000b032c60000200001a272be00004000008c72c500003800006b32c50000180000f3f2c0000030000022b2c5000028000021b2c40021a82521cef2b50001b000a13cb2ba0001a00001d2b2b50001b800008d32bd0001c000004672be000198000143f2b60001680001cfb2b1000170000165b2b30001800000f772b500018800008bb2b700019000002372b900017800004772b70001400001a7b2ac00015000006b72b4000158000024b2b500013800016372ab000148000021b2b30001280000f932ac00010000023a32a200013000006b72ae00012000008c72ac00011800008d32ab0001080000d8b2a800011000004732ab0000f80000b272a70000e8000117f2a30000d0000273b2980000a0000349b2910000f0000022b2a70000d800008932a30000e000002372a500009800025672940000a80001ecf2960000c00000d4729d00008000030cf28c0000c8000047329f0000b00000aef29b0000b8000067b29c000068000255f28d0000700001cd729000008800013ef293000090000020329a00003800036e728100002000037072800061c9a26169b276000078000021f2960000600000447294000058000090329100004800008bb2900000500000237292000028000184b287004158ae2447b268
set_option maxRecDepth 20000 in
private lemma wBlk19_ok : checkWitBlk 4753 wBlkData19 248 = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA238568_conjecture_4_R2.H1 := by
  have hi0 := checkIntervalChunk_sound 0 iChunkData0 iChunkLen0 (by decide) ichunk0_ok
  have hi1 := checkIntervalChunk_sound 1 iChunkData1 iChunkLen1 (by decide) ichunk1_ok
  have hi2 := checkIntervalChunk_sound 2 iChunkData2 iChunkLen2 (by decide) ichunk2_ok
  have hi3 := checkIntervalChunk_sound 3 iChunkData3 iChunkLen3 (by decide) ichunk3_ok
  have hi4 := checkIntervalChunk_sound 4 iChunkData4 iChunkLen4 (by decide) ichunk4_ok
  have hi5 := checkIntervalChunk_sound 5 iChunkData5 iChunkLen5 (by decide) ichunk5_ok
  have hi6 := checkIntervalChunk_sound 6 iChunkData6 iChunkLen6 (by decide) ichunk6_ok
  have hi7 := checkIntervalChunk_sound 7 iChunkData7 iChunkLen7 (by decide) ichunk7_ok
  have hi8 := checkIntervalChunk_sound 8 iChunkData8 iChunkLen8 (by decide) ichunk8_ok
  have hi9 := checkIntervalChunk_sound 9 iChunkData9 iChunkLen9 (by decide) ichunk9_ok
  have hi10 := checkIntervalChunk_sound 10 iChunkData10 iChunkLen10 (by decide) ichunk10_ok
  have hi11 := checkIntervalChunk_sound 11 iChunkData11 iChunkLen11 (by decide) ichunk11_ok
  have hi12 := checkIntervalChunk_sound 12 iChunkData12 iChunkLen12 (by decide) ichunk12_ok
  have hi13 := checkIntervalChunk_sound 13 iChunkData13 iChunkLen13 (by decide) ichunk13_ok
  have hi14 := checkIntervalChunk_sound 14 iChunkData14 iChunkLen14 (by decide) ichunk14_ok
  have hi15 := checkIntervalChunk_sound 15 iChunkData15 iChunkLen15 (by decide) ichunk15_ok
  have hi16 := checkIntervalChunk_sound 16 iChunkData16 iChunkLen16 (by decide) ichunk16_ok
  have hi17 := checkIntervalChunk_sound 17 iChunkData17 iChunkLen17 (by decide) ichunk17_ok
  have hi18 := checkIntervalChunk_sound 18 iChunkData18 iChunkLen18 (by decide) ichunk18_ok
  have hi19 := checkIntervalChunk_sound 19 iChunkData19 iChunkLen19 (by decide) ichunk19_ok
  have hi20 := checkIntervalChunk_sound 20 iChunkData20 iChunkLen20 (by decide) ichunk20_ok
  have hi21 := checkIntervalChunk_sound 21 iChunkData21 iChunkLen21 (by decide) ichunk21_ok
  have hi22 := checkIntervalChunk_sound 22 iChunkData22 iChunkLen22 (by decide) ichunk22_ok
  have hi23 := checkIntervalChunk_sound 23 iChunkData23 iChunkLen23 (by decide) ichunk23_ok
  have hi24 := checkIntervalChunk_sound 24 iChunkData24 iChunkLen24 (by decide) ichunk24_ok
  have hi25 := checkIntervalChunk_sound 25 iChunkData25 iChunkLen25 (by decide) ichunk25_ok
  have hi26 := checkIntervalChunk_sound 26 iChunkData26 iChunkLen26 (by decide) ichunk26_ok
  have hi27 := checkIntervalChunk_sound 27 iChunkData27 iChunkLen27 (by decide) ichunk27_ok
  have hi28 := checkIntervalChunk_sound 28 iChunkData28 iChunkLen28 (by decide) ichunk28_ok
  have hi29 := checkIntervalChunk_sound 29 iChunkData29 iChunkLen29 (by decide) ichunk29_ok
  have hi30 := checkIntervalChunk_sound 30 iChunkData30 iChunkLen30 (by decide) ichunk30_ok
  have hi31 := checkIntervalChunk_sound 31 iChunkData31 iChunkLen31 (by decide) ichunk31_ok
  have hi32 := checkIntervalChunk_sound 32 iChunkData32 iChunkLen32 (by decide) ichunk32_ok
  have hi33 := checkIntervalChunk_sound 33 iChunkData33 iChunkLen33 (by decide) ichunk33_ok
  have hi34 := checkIntervalChunk_sound 34 iChunkData34 iChunkLen34 (by decide) ichunk34_ok
  have hi35 := checkIntervalChunk_sound 35 iChunkData35 iChunkLen35 (by decide) ichunk35_ok
  have hi36 := checkIntervalChunk_sound 36 iChunkData36 iChunkLen36 (by decide) ichunk36_ok
  have hi37 := checkIntervalChunk_sound 37 iChunkData37 iChunkLen37 (by decide) ichunk37_ok
  have hi38 := checkIntervalChunk_sound 38 iChunkData38 iChunkLen38 (by decide) ichunk38_ok
  have hi39 := checkIntervalChunk_sound 39 iChunkData39 iChunkLen39 (by decide) ichunk39_ok
  have hi40 := checkIntervalChunk_sound 40 iChunkData40 iChunkLen40 (by decide) ichunk40_ok
  have hi41 := checkIntervalChunk_sound 41 iChunkData41 iChunkLen41 (by decide) ichunk41_ok
  have hi42 := checkIntervalChunk_sound 42 iChunkData42 iChunkLen42 (by decide) ichunk42_ok
  have hi43 := checkIntervalChunk_sound 43 iChunkData43 iChunkLen43 (by decide) ichunk43_ok
  have hi44 := checkIntervalChunk_sound 44 iChunkData44 iChunkLen44 (by decide) ichunk44_ok
  have hi45 := checkIntervalChunk_sound 45 iChunkData45 iChunkLen45 (by decide) ichunk45_ok
  have hi46 := checkIntervalChunk_sound 46 iChunkData46 iChunkLen46 (by decide) ichunk46_ok
  have hi47 := checkIntervalChunk_sound 47 iChunkData47 iChunkLen47 (by decide) ichunk47_ok
  have hIntTable : ∀ c idx lo hi cnt, hasInterval c idx lo hi cnt = true →
      ((Finset.Ico (c * K + lo) (c * K + hi)).filter (fun t => (2 * t + 1).Prime)).card = cnt := by
    intro c idx lo hi cnt h
    simp only [hasInterval, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hlt, h1⟩, h2⟩, h3⟩
    by_cases hc : c < 48
    · interval_cases c
      · change idx < iChunkLen0 at hlt; have hspec := hi0 idx hlt; change ((Finset.Ico (0 * K + (getIntEntry iChunkData0 idx).1) (0 * K + (getIntEntry iChunkData0 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData0 idx).2.2 at hspec; change (getIntEntry iChunkData0 idx).1 = lo at h1; change (getIntEntry iChunkData0 idx).2.1 = hi at h2; change (getIntEntry iChunkData0 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen1 at hlt; have hspec := hi1 idx hlt; change ((Finset.Ico (1 * K + (getIntEntry iChunkData1 idx).1) (1 * K + (getIntEntry iChunkData1 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData1 idx).2.2 at hspec; change (getIntEntry iChunkData1 idx).1 = lo at h1; change (getIntEntry iChunkData1 idx).2.1 = hi at h2; change (getIntEntry iChunkData1 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen2 at hlt; have hspec := hi2 idx hlt; change ((Finset.Ico (2 * K + (getIntEntry iChunkData2 idx).1) (2 * K + (getIntEntry iChunkData2 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData2 idx).2.2 at hspec; change (getIntEntry iChunkData2 idx).1 = lo at h1; change (getIntEntry iChunkData2 idx).2.1 = hi at h2; change (getIntEntry iChunkData2 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen3 at hlt; have hspec := hi3 idx hlt; change ((Finset.Ico (3 * K + (getIntEntry iChunkData3 idx).1) (3 * K + (getIntEntry iChunkData3 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData3 idx).2.2 at hspec; change (getIntEntry iChunkData3 idx).1 = lo at h1; change (getIntEntry iChunkData3 idx).2.1 = hi at h2; change (getIntEntry iChunkData3 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen4 at hlt; have hspec := hi4 idx hlt; change ((Finset.Ico (4 * K + (getIntEntry iChunkData4 idx).1) (4 * K + (getIntEntry iChunkData4 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData4 idx).2.2 at hspec; change (getIntEntry iChunkData4 idx).1 = lo at h1; change (getIntEntry iChunkData4 idx).2.1 = hi at h2; change (getIntEntry iChunkData4 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen5 at hlt; have hspec := hi5 idx hlt; change ((Finset.Ico (5 * K + (getIntEntry iChunkData5 idx).1) (5 * K + (getIntEntry iChunkData5 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData5 idx).2.2 at hspec; change (getIntEntry iChunkData5 idx).1 = lo at h1; change (getIntEntry iChunkData5 idx).2.1 = hi at h2; change (getIntEntry iChunkData5 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen6 at hlt; have hspec := hi6 idx hlt; change ((Finset.Ico (6 * K + (getIntEntry iChunkData6 idx).1) (6 * K + (getIntEntry iChunkData6 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData6 idx).2.2 at hspec; change (getIntEntry iChunkData6 idx).1 = lo at h1; change (getIntEntry iChunkData6 idx).2.1 = hi at h2; change (getIntEntry iChunkData6 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen7 at hlt; have hspec := hi7 idx hlt; change ((Finset.Ico (7 * K + (getIntEntry iChunkData7 idx).1) (7 * K + (getIntEntry iChunkData7 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData7 idx).2.2 at hspec; change (getIntEntry iChunkData7 idx).1 = lo at h1; change (getIntEntry iChunkData7 idx).2.1 = hi at h2; change (getIntEntry iChunkData7 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen8 at hlt; have hspec := hi8 idx hlt; change ((Finset.Ico (8 * K + (getIntEntry iChunkData8 idx).1) (8 * K + (getIntEntry iChunkData8 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData8 idx).2.2 at hspec; change (getIntEntry iChunkData8 idx).1 = lo at h1; change (getIntEntry iChunkData8 idx).2.1 = hi at h2; change (getIntEntry iChunkData8 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen9 at hlt; have hspec := hi9 idx hlt; change ((Finset.Ico (9 * K + (getIntEntry iChunkData9 idx).1) (9 * K + (getIntEntry iChunkData9 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData9 idx).2.2 at hspec; change (getIntEntry iChunkData9 idx).1 = lo at h1; change (getIntEntry iChunkData9 idx).2.1 = hi at h2; change (getIntEntry iChunkData9 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen10 at hlt; have hspec := hi10 idx hlt; change ((Finset.Ico (10 * K + (getIntEntry iChunkData10 idx).1) (10 * K + (getIntEntry iChunkData10 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData10 idx).2.2 at hspec; change (getIntEntry iChunkData10 idx).1 = lo at h1; change (getIntEntry iChunkData10 idx).2.1 = hi at h2; change (getIntEntry iChunkData10 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen11 at hlt; have hspec := hi11 idx hlt; change ((Finset.Ico (11 * K + (getIntEntry iChunkData11 idx).1) (11 * K + (getIntEntry iChunkData11 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData11 idx).2.2 at hspec; change (getIntEntry iChunkData11 idx).1 = lo at h1; change (getIntEntry iChunkData11 idx).2.1 = hi at h2; change (getIntEntry iChunkData11 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen12 at hlt; have hspec := hi12 idx hlt; change ((Finset.Ico (12 * K + (getIntEntry iChunkData12 idx).1) (12 * K + (getIntEntry iChunkData12 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData12 idx).2.2 at hspec; change (getIntEntry iChunkData12 idx).1 = lo at h1; change (getIntEntry iChunkData12 idx).2.1 = hi at h2; change (getIntEntry iChunkData12 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen13 at hlt; have hspec := hi13 idx hlt; change ((Finset.Ico (13 * K + (getIntEntry iChunkData13 idx).1) (13 * K + (getIntEntry iChunkData13 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData13 idx).2.2 at hspec; change (getIntEntry iChunkData13 idx).1 = lo at h1; change (getIntEntry iChunkData13 idx).2.1 = hi at h2; change (getIntEntry iChunkData13 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen14 at hlt; have hspec := hi14 idx hlt; change ((Finset.Ico (14 * K + (getIntEntry iChunkData14 idx).1) (14 * K + (getIntEntry iChunkData14 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData14 idx).2.2 at hspec; change (getIntEntry iChunkData14 idx).1 = lo at h1; change (getIntEntry iChunkData14 idx).2.1 = hi at h2; change (getIntEntry iChunkData14 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen15 at hlt; have hspec := hi15 idx hlt; change ((Finset.Ico (15 * K + (getIntEntry iChunkData15 idx).1) (15 * K + (getIntEntry iChunkData15 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData15 idx).2.2 at hspec; change (getIntEntry iChunkData15 idx).1 = lo at h1; change (getIntEntry iChunkData15 idx).2.1 = hi at h2; change (getIntEntry iChunkData15 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen16 at hlt; have hspec := hi16 idx hlt; change ((Finset.Ico (16 * K + (getIntEntry iChunkData16 idx).1) (16 * K + (getIntEntry iChunkData16 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData16 idx).2.2 at hspec; change (getIntEntry iChunkData16 idx).1 = lo at h1; change (getIntEntry iChunkData16 idx).2.1 = hi at h2; change (getIntEntry iChunkData16 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen17 at hlt; have hspec := hi17 idx hlt; change ((Finset.Ico (17 * K + (getIntEntry iChunkData17 idx).1) (17 * K + (getIntEntry iChunkData17 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData17 idx).2.2 at hspec; change (getIntEntry iChunkData17 idx).1 = lo at h1; change (getIntEntry iChunkData17 idx).2.1 = hi at h2; change (getIntEntry iChunkData17 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen18 at hlt; have hspec := hi18 idx hlt; change ((Finset.Ico (18 * K + (getIntEntry iChunkData18 idx).1) (18 * K + (getIntEntry iChunkData18 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData18 idx).2.2 at hspec; change (getIntEntry iChunkData18 idx).1 = lo at h1; change (getIntEntry iChunkData18 idx).2.1 = hi at h2; change (getIntEntry iChunkData18 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen19 at hlt; have hspec := hi19 idx hlt; change ((Finset.Ico (19 * K + (getIntEntry iChunkData19 idx).1) (19 * K + (getIntEntry iChunkData19 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData19 idx).2.2 at hspec; change (getIntEntry iChunkData19 idx).1 = lo at h1; change (getIntEntry iChunkData19 idx).2.1 = hi at h2; change (getIntEntry iChunkData19 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen20 at hlt; have hspec := hi20 idx hlt; change ((Finset.Ico (20 * K + (getIntEntry iChunkData20 idx).1) (20 * K + (getIntEntry iChunkData20 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData20 idx).2.2 at hspec; change (getIntEntry iChunkData20 idx).1 = lo at h1; change (getIntEntry iChunkData20 idx).2.1 = hi at h2; change (getIntEntry iChunkData20 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen21 at hlt; have hspec := hi21 idx hlt; change ((Finset.Ico (21 * K + (getIntEntry iChunkData21 idx).1) (21 * K + (getIntEntry iChunkData21 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData21 idx).2.2 at hspec; change (getIntEntry iChunkData21 idx).1 = lo at h1; change (getIntEntry iChunkData21 idx).2.1 = hi at h2; change (getIntEntry iChunkData21 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen22 at hlt; have hspec := hi22 idx hlt; change ((Finset.Ico (22 * K + (getIntEntry iChunkData22 idx).1) (22 * K + (getIntEntry iChunkData22 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData22 idx).2.2 at hspec; change (getIntEntry iChunkData22 idx).1 = lo at h1; change (getIntEntry iChunkData22 idx).2.1 = hi at h2; change (getIntEntry iChunkData22 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen23 at hlt; have hspec := hi23 idx hlt; change ((Finset.Ico (23 * K + (getIntEntry iChunkData23 idx).1) (23 * K + (getIntEntry iChunkData23 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData23 idx).2.2 at hspec; change (getIntEntry iChunkData23 idx).1 = lo at h1; change (getIntEntry iChunkData23 idx).2.1 = hi at h2; change (getIntEntry iChunkData23 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen24 at hlt; have hspec := hi24 idx hlt; change ((Finset.Ico (24 * K + (getIntEntry iChunkData24 idx).1) (24 * K + (getIntEntry iChunkData24 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData24 idx).2.2 at hspec; change (getIntEntry iChunkData24 idx).1 = lo at h1; change (getIntEntry iChunkData24 idx).2.1 = hi at h2; change (getIntEntry iChunkData24 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen25 at hlt; have hspec := hi25 idx hlt; change ((Finset.Ico (25 * K + (getIntEntry iChunkData25 idx).1) (25 * K + (getIntEntry iChunkData25 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData25 idx).2.2 at hspec; change (getIntEntry iChunkData25 idx).1 = lo at h1; change (getIntEntry iChunkData25 idx).2.1 = hi at h2; change (getIntEntry iChunkData25 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen26 at hlt; have hspec := hi26 idx hlt; change ((Finset.Ico (26 * K + (getIntEntry iChunkData26 idx).1) (26 * K + (getIntEntry iChunkData26 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData26 idx).2.2 at hspec; change (getIntEntry iChunkData26 idx).1 = lo at h1; change (getIntEntry iChunkData26 idx).2.1 = hi at h2; change (getIntEntry iChunkData26 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen27 at hlt; have hspec := hi27 idx hlt; change ((Finset.Ico (27 * K + (getIntEntry iChunkData27 idx).1) (27 * K + (getIntEntry iChunkData27 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData27 idx).2.2 at hspec; change (getIntEntry iChunkData27 idx).1 = lo at h1; change (getIntEntry iChunkData27 idx).2.1 = hi at h2; change (getIntEntry iChunkData27 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen28 at hlt; have hspec := hi28 idx hlt; change ((Finset.Ico (28 * K + (getIntEntry iChunkData28 idx).1) (28 * K + (getIntEntry iChunkData28 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData28 idx).2.2 at hspec; change (getIntEntry iChunkData28 idx).1 = lo at h1; change (getIntEntry iChunkData28 idx).2.1 = hi at h2; change (getIntEntry iChunkData28 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen29 at hlt; have hspec := hi29 idx hlt; change ((Finset.Ico (29 * K + (getIntEntry iChunkData29 idx).1) (29 * K + (getIntEntry iChunkData29 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData29 idx).2.2 at hspec; change (getIntEntry iChunkData29 idx).1 = lo at h1; change (getIntEntry iChunkData29 idx).2.1 = hi at h2; change (getIntEntry iChunkData29 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen30 at hlt; have hspec := hi30 idx hlt; change ((Finset.Ico (30 * K + (getIntEntry iChunkData30 idx).1) (30 * K + (getIntEntry iChunkData30 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData30 idx).2.2 at hspec; change (getIntEntry iChunkData30 idx).1 = lo at h1; change (getIntEntry iChunkData30 idx).2.1 = hi at h2; change (getIntEntry iChunkData30 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen31 at hlt; have hspec := hi31 idx hlt; change ((Finset.Ico (31 * K + (getIntEntry iChunkData31 idx).1) (31 * K + (getIntEntry iChunkData31 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData31 idx).2.2 at hspec; change (getIntEntry iChunkData31 idx).1 = lo at h1; change (getIntEntry iChunkData31 idx).2.1 = hi at h2; change (getIntEntry iChunkData31 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen32 at hlt; have hspec := hi32 idx hlt; change ((Finset.Ico (32 * K + (getIntEntry iChunkData32 idx).1) (32 * K + (getIntEntry iChunkData32 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData32 idx).2.2 at hspec; change (getIntEntry iChunkData32 idx).1 = lo at h1; change (getIntEntry iChunkData32 idx).2.1 = hi at h2; change (getIntEntry iChunkData32 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen33 at hlt; have hspec := hi33 idx hlt; change ((Finset.Ico (33 * K + (getIntEntry iChunkData33 idx).1) (33 * K + (getIntEntry iChunkData33 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData33 idx).2.2 at hspec; change (getIntEntry iChunkData33 idx).1 = lo at h1; change (getIntEntry iChunkData33 idx).2.1 = hi at h2; change (getIntEntry iChunkData33 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen34 at hlt; have hspec := hi34 idx hlt; change ((Finset.Ico (34 * K + (getIntEntry iChunkData34 idx).1) (34 * K + (getIntEntry iChunkData34 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData34 idx).2.2 at hspec; change (getIntEntry iChunkData34 idx).1 = lo at h1; change (getIntEntry iChunkData34 idx).2.1 = hi at h2; change (getIntEntry iChunkData34 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen35 at hlt; have hspec := hi35 idx hlt; change ((Finset.Ico (35 * K + (getIntEntry iChunkData35 idx).1) (35 * K + (getIntEntry iChunkData35 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData35 idx).2.2 at hspec; change (getIntEntry iChunkData35 idx).1 = lo at h1; change (getIntEntry iChunkData35 idx).2.1 = hi at h2; change (getIntEntry iChunkData35 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen36 at hlt; have hspec := hi36 idx hlt; change ((Finset.Ico (36 * K + (getIntEntry iChunkData36 idx).1) (36 * K + (getIntEntry iChunkData36 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData36 idx).2.2 at hspec; change (getIntEntry iChunkData36 idx).1 = lo at h1; change (getIntEntry iChunkData36 idx).2.1 = hi at h2; change (getIntEntry iChunkData36 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen37 at hlt; have hspec := hi37 idx hlt; change ((Finset.Ico (37 * K + (getIntEntry iChunkData37 idx).1) (37 * K + (getIntEntry iChunkData37 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData37 idx).2.2 at hspec; change (getIntEntry iChunkData37 idx).1 = lo at h1; change (getIntEntry iChunkData37 idx).2.1 = hi at h2; change (getIntEntry iChunkData37 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen38 at hlt; have hspec := hi38 idx hlt; change ((Finset.Ico (38 * K + (getIntEntry iChunkData38 idx).1) (38 * K + (getIntEntry iChunkData38 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData38 idx).2.2 at hspec; change (getIntEntry iChunkData38 idx).1 = lo at h1; change (getIntEntry iChunkData38 idx).2.1 = hi at h2; change (getIntEntry iChunkData38 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen39 at hlt; have hspec := hi39 idx hlt; change ((Finset.Ico (39 * K + (getIntEntry iChunkData39 idx).1) (39 * K + (getIntEntry iChunkData39 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData39 idx).2.2 at hspec; change (getIntEntry iChunkData39 idx).1 = lo at h1; change (getIntEntry iChunkData39 idx).2.1 = hi at h2; change (getIntEntry iChunkData39 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen40 at hlt; have hspec := hi40 idx hlt; change ((Finset.Ico (40 * K + (getIntEntry iChunkData40 idx).1) (40 * K + (getIntEntry iChunkData40 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData40 idx).2.2 at hspec; change (getIntEntry iChunkData40 idx).1 = lo at h1; change (getIntEntry iChunkData40 idx).2.1 = hi at h2; change (getIntEntry iChunkData40 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen41 at hlt; have hspec := hi41 idx hlt; change ((Finset.Ico (41 * K + (getIntEntry iChunkData41 idx).1) (41 * K + (getIntEntry iChunkData41 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData41 idx).2.2 at hspec; change (getIntEntry iChunkData41 idx).1 = lo at h1; change (getIntEntry iChunkData41 idx).2.1 = hi at h2; change (getIntEntry iChunkData41 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen42 at hlt; have hspec := hi42 idx hlt; change ((Finset.Ico (42 * K + (getIntEntry iChunkData42 idx).1) (42 * K + (getIntEntry iChunkData42 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData42 idx).2.2 at hspec; change (getIntEntry iChunkData42 idx).1 = lo at h1; change (getIntEntry iChunkData42 idx).2.1 = hi at h2; change (getIntEntry iChunkData42 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen43 at hlt; have hspec := hi43 idx hlt; change ((Finset.Ico (43 * K + (getIntEntry iChunkData43 idx).1) (43 * K + (getIntEntry iChunkData43 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData43 idx).2.2 at hspec; change (getIntEntry iChunkData43 idx).1 = lo at h1; change (getIntEntry iChunkData43 idx).2.1 = hi at h2; change (getIntEntry iChunkData43 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen44 at hlt; have hspec := hi44 idx hlt; change ((Finset.Ico (44 * K + (getIntEntry iChunkData44 idx).1) (44 * K + (getIntEntry iChunkData44 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData44 idx).2.2 at hspec; change (getIntEntry iChunkData44 idx).1 = lo at h1; change (getIntEntry iChunkData44 idx).2.1 = hi at h2; change (getIntEntry iChunkData44 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen45 at hlt; have hspec := hi45 idx hlt; change ((Finset.Ico (45 * K + (getIntEntry iChunkData45 idx).1) (45 * K + (getIntEntry iChunkData45 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData45 idx).2.2 at hspec; change (getIntEntry iChunkData45 idx).1 = lo at h1; change (getIntEntry iChunkData45 idx).2.1 = hi at h2; change (getIntEntry iChunkData45 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen46 at hlt; have hspec := hi46 idx hlt; change ((Finset.Ico (46 * K + (getIntEntry iChunkData46 idx).1) (46 * K + (getIntEntry iChunkData46 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData46 idx).2.2 at hspec; change (getIntEntry iChunkData46 idx).1 = lo at h1; change (getIntEntry iChunkData46 idx).2.1 = hi at h2; change (getIntEntry iChunkData46 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
      · change idx < iChunkLen47 at hlt; have hspec := hi47 idx hlt; change ((Finset.Ico (47 * K + (getIntEntry iChunkData47 idx).1) (47 * K + (getIntEntry iChunkData47 idx).2.1)).filter (fun t => (2 * t + 1).Prime)).card = (getIntEntry iChunkData47 idx).2.2 at hspec; change (getIntEntry iChunkData47 idx).1 = lo at h1; change (getIntEntry iChunkData47 idx).2.1 = hi at h2; change (getIntEntry iChunkData47 idx).2.2 = cnt at h3; rwa [h1, h2, h3] at hspec
    · have hnil : getAt iChunkTable c (0, 0) = (0, 0) :=
        getAt_of_ge iChunkTable c (0, 0) (by simp [iChunkTable]; omega)
      rw [hnil] at hlt
      simp at hlt
  intro n hn1 hn2
  if h0 : n ≤ 252 then
    exact checkWitBlk_sound 250 3 wBlkData0 hIntTable wBlk0_ok n (by omega) (by omega)
  else
  if h1 : n ≤ 502 then
    exact checkWitBlk_sound 250 253 wBlkData1 hIntTable wBlk1_ok n (by omega) (by omega)
  else
  if h2 : n ≤ 752 then
    exact checkWitBlk_sound 250 503 wBlkData2 hIntTable wBlk2_ok n (by omega) (by omega)
  else
  if h3 : n ≤ 1002 then
    exact checkWitBlk_sound 250 753 wBlkData3 hIntTable wBlk3_ok n (by omega) (by omega)
  else
  if h4 : n ≤ 1252 then
    exact checkWitBlk_sound 250 1003 wBlkData4 hIntTable wBlk4_ok n (by omega) (by omega)
  else
  if h5 : n ≤ 1502 then
    exact checkWitBlk_sound 250 1253 wBlkData5 hIntTable wBlk5_ok n (by omega) (by omega)
  else
  if h6 : n ≤ 1752 then
    exact checkWitBlk_sound 250 1503 wBlkData6 hIntTable wBlk6_ok n (by omega) (by omega)
  else
  if h7 : n ≤ 2002 then
    exact checkWitBlk_sound 250 1753 wBlkData7 hIntTable wBlk7_ok n (by omega) (by omega)
  else
  if h8 : n ≤ 2252 then
    exact checkWitBlk_sound 250 2003 wBlkData8 hIntTable wBlk8_ok n (by omega) (by omega)
  else
  if h9 : n ≤ 2502 then
    exact checkWitBlk_sound 250 2253 wBlkData9 hIntTable wBlk9_ok n (by omega) (by omega)
  else
  if h10 : n ≤ 2752 then
    exact checkWitBlk_sound 250 2503 wBlkData10 hIntTable wBlk10_ok n (by omega) (by omega)
  else
  if h11 : n ≤ 3002 then
    exact checkWitBlk_sound 250 2753 wBlkData11 hIntTable wBlk11_ok n (by omega) (by omega)
  else
  if h12 : n ≤ 3252 then
    exact checkWitBlk_sound 250 3003 wBlkData12 hIntTable wBlk12_ok n (by omega) (by omega)
  else
  if h13 : n ≤ 3502 then
    exact checkWitBlk_sound 250 3253 wBlkData13 hIntTable wBlk13_ok n (by omega) (by omega)
  else
  if h14 : n ≤ 3752 then
    exact checkWitBlk_sound 250 3503 wBlkData14 hIntTable wBlk14_ok n (by omega) (by omega)
  else
  if h15 : n ≤ 4002 then
    exact checkWitBlk_sound 250 3753 wBlkData15 hIntTable wBlk15_ok n (by omega) (by omega)
  else
  if h16 : n ≤ 4252 then
    exact checkWitBlk_sound 250 4003 wBlkData16 hIntTable wBlk16_ok n (by omega) (by omega)
  else
  if h17 : n ≤ 4502 then
    exact checkWitBlk_sound 250 4253 wBlkData17 hIntTable wBlk17_ok n (by omega) (by omega)
  else
  if h18 : n ≤ 4752 then
    exact checkWitBlk_sound 250 4503 wBlkData18 hIntTable wBlk18_ok n (by omega) (by omega)
  else
  if h19 : n ≤ 5000 then
    exact checkWitBlk_sound 248 4753 wBlkData19 hIntTable wBlk19_ok n (by omega) (by omega)
  else
    omega
