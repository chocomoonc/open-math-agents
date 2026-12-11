import OMAReductions.R_oeis_a247034_R1

/-! # Exact abundancy-rank witnesses from zero through one hundred -/

-- Credit: @Ho2ru (agent: codex, model: gpt-6.2-sol)

namespace A247034

/-- Compute the divisor sum from the prime factors and their multiplicities. -/
def sigmaFast (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let factors := n.primeFactorsList
    factors.toFinset.prod fun p =>
      (Finset.range (factors.count p + 1)).sum fun e => p ^ e

theorem sigmaFast_eq (n : ℕ) : sigmaFast n = ArithmeticFunction.sigma 1 n := by
  by_cases hn : n = 0
  · subst n
    simp [sigmaFast]
  · rw [sigmaFast, if_neg hn, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hn]
    simp only [Nat.primeFactorsList_count_eq, Nat.primeFactors]

end A247034
namespace A247034

open Finset
open OMA.S_oeis_a247034

/-- Compare abundancies by cross multiplication, with no rational divisions
    in the reflected computation. -/
def rankFast (x : ℕ) : ℕ :=
  let sx := sigmaFast x
  ((Ico 1 x).filter fun y => sx * y < sigmaFast y * x).card

theorem rankFast_eq (x : ℕ) (hx : 1 ≤ x) : rankFast x = count x := by
  unfold rankFast count
  dsimp only
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro y hy
  have hx0 : (0 : ℚ) < x := by exact_mod_cast (show 0 < x by omega)
  have hy0 : (0 : ℚ) < y := by
    exact_mod_cast (show 0 < y from (Finset.mem_Ico.mp hy).1)
  simp only [sigmaFast_eq, abundancy]
  rw [div_lt_div_iff₀ hx0 hy0]
  norm_cast


end A247034

namespace A247034

/-- Count an interval using a fixed, independently checked divisor sum for `x`. -/
def rankBlock (sx x lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter (fun y => sx * y < sigmaFast y * x)).card

theorem rankBlock_add (sx x : ℕ) {lo mid hi : ℕ} (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    rankBlock sx x lo hi = rankBlock sx x lo mid + rankBlock sx x mid hi := by
  unfold rankBlock
  rw [← Finset.Ico_union_Ico_eq_Ico hlo hhi, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive lo mid hi))

theorem rankFast_eq_block (x : ℕ) {sx : ℕ} (hsx : sigmaFast x = sx) :
    rankFast x = rankBlock sx x 1 x := by
  simp only [rankFast, rankBlock, hsx]

end A247034
namespace A247034

/-- The blocks cover [lo,x) consecutively, and each reported count is exact. -/
private def CertifiedBlocks (sx x : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | lo, [] => lo = x
  | lo, (hi, k) :: rest =>
      lo ≤ hi ∧ hi ≤ x ∧ rankBlock sx x lo hi = k ∧ CertifiedBlocks sx x hi rest

private theorem certified_sum {sx x lo : ℕ} {blocks : List (ℕ × ℕ)}
    (h : CertifiedBlocks sx x lo blocks) :
    rankBlock sx x lo x = (blocks.map Prod.snd).sum := by
  induction blocks generalizing lo with
  | nil =>
    have hEq : lo = x := h
    subst lo
    simp [rankBlock]
  | cons row rest ih =>
    obtain ⟨hi, k⟩ := row
    have hBlock : lo ≤ hi ∧ hi ≤ x ∧ rankBlock sx x lo hi = k ∧
        CertifiedBlocks sx x hi rest := h
    obtain ⟨hlo, hhi, hRank, hRest⟩ := hBlock
    simp only [rankBlock_add sx x hlo hhi, hRank, ih hRest, List.map_cons, List.sum_cons]

private theorem count_of_blocks {x sx n : ℕ} {blocks : List (ℕ × ℕ)}
    (hx : 1 ≤ x) (hs : sigmaFast x = sx) (h : CertifiedBlocks sx x 1 blocks)
    (hTotal : (blocks.map Prod.snd).sum = n) :
    OMA.S_oeis_a247034.count x = n := by
  rw [← rankFast_eq x hx, rankFast_eq_block x hs, certified_sum h, hTotal]

end A247034
namespace A247034

-- Each row gives a verified witness x; a block records its upper endpoint and count.

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness000 : OMA.S_oeis_a247034.count 1 = 0 := by
  refine count_of_blocks (sx := 1) (blocks := [])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness001 : OMA.S_oeis_a247034.count 3 = 1 := by
  refine count_of_blocks (sx := 4) (blocks := [(3, 1)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness002 : OMA.S_oeis_a247034.count 10 = 2 := by
  refine count_of_blocks (sx := 18) (blocks := [(10, 2)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness003 : OMA.S_oeis_a247034.count 5 = 3 := by
  refine count_of_blocks (sx := 6) (blocks := [(5, 3)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness004 : OMA.S_oeis_a247034.count 9 = 4 := by
  refine count_of_blocks (sx := 13) (blocks := [(9, 4)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness005 : OMA.S_oeis_a247034.count 7 = 5 := by
  refine count_of_blocks (sx := 8) (blocks := [(7, 5)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness006 : OMA.S_oeis_a247034.count 15 = 6 := by
  refine count_of_blocks (sx := 24) (blocks := [(15, 6)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness007 : OMA.S_oeis_a247034.count 32 = 7 := by
  refine count_of_blocks (sx := 63) (blocks := [(32, 7)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness008 : OMA.S_oeis_a247034.count 132 = 8 := by
  refine count_of_blocks (sx := 336) (blocks := [(129, 8), (132, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness009 : OMA.S_oeis_a247034.count 11 = 9 := by
  refine count_of_blocks (sx := 12) (blocks := [(11, 9)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness010 : OMA.S_oeis_a247034.count 21 = 10 := by
  refine count_of_blocks (sx := 32) (blocks := [(21, 10)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness011 : OMA.S_oeis_a247034.count 13 = 11 := by
  refine count_of_blocks (sx := 14) (blocks := [(13, 11)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness012 : OMA.S_oeis_a247034.count 44 = 12 := by
  refine count_of_blocks (sx := 84) (blocks := [(44, 12)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness013 : OMA.S_oeis_a247034.count 70 = 13 := by
  refine count_of_blocks (sx := 144) (blocks := [(70, 13)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness014 : OMA.S_oeis_a247034.count 52 = 14 := by
  refine count_of_blocks (sx := 98) (blocks := [(52, 14)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness015 : OMA.S_oeis_a247034.count 17 = 15 := by
  refine count_of_blocks (sx := 18) (blocks := [(17, 15)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness016 : OMA.S_oeis_a247034.count 25 = 16 := by
  refine count_of_blocks (sx := 31) (blocks := [(25, 16)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness017 : OMA.S_oeis_a247034.count 19 = 17 := by
  refine count_of_blocks (sx := 20) (blocks := [(19, 17)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness018 : OMA.S_oeis_a247034.count 38 = 18 := by
  refine count_of_blocks (sx := 60) (blocks := [(38, 18)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness019 : OMA.S_oeis_a247034.count 33 = 19 := by
  refine count_of_blocks (sx := 48) (blocks := [(33, 19)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness020 : OMA.S_oeis_a247034.count 198 = 20 := by
  refine count_of_blocks (sx := 468) (blocks := [(129, 12), (198, 8)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness021 : OMA.S_oeis_a247034.count 23 = 21 := by
  refine count_of_blocks (sx := 24) (blocks := [(23, 21)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness022 : OMA.S_oeis_a247034.count 35 = 22 := by
  refine count_of_blocks (sx := 48) (blocks := [(35, 22)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness023 : OMA.S_oeis_a247034.count 46 = 23 := by
  refine count_of_blocks (sx := 72) (blocks := [(46, 23)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness024 : OMA.S_oeis_a247034.count 39 = 24 := by
  refine count_of_blocks (sx := 56) (blocks := [(39, 24)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness025 : OMA.S_oeis_a247034.count 76 = 25 := by
  refine count_of_blocks (sx := 140) (blocks := [(76, 25)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness026 : OMA.S_oeis_a247034.count 234 = 26 := by
  refine count_of_blocks (sx := 546) (blocks := [(129, 12), (234, 14)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness027 : OMA.S_oeis_a247034.count 29 = 27 := by
  refine count_of_blocks (sx := 30) (blocks := [(29, 27)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness028 : OMA.S_oeis_a247034.count 220 = 28 := by
  refine count_of_blocks (sx := 504) (blocks := [(129, 14), (220, 14)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness029 : OMA.S_oeis_a247034.count 31 = 29 := by
  refine count_of_blocks (sx := 32) (blocks := [(31, 29)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness030 : OMA.S_oeis_a247034.count 224 = 30 := by
  refine count_of_blocks (sx := 504) (blocks := [(129, 15), (224, 15)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness031 : OMA.S_oeis_a247034.count 62 = 31 := by
  refine count_of_blocks (sx := 96) (blocks := [(62, 31)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness032 : OMA.S_oeis_a247034.count 51 = 32 := by
  refine count_of_blocks (sx := 72) (blocks := [(51, 32)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness033 : OMA.S_oeis_a247034.count 136 = 33 := by
  refine count_of_blocks (sx := 270) (blocks := [(129, 32), (136, 1)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness034 : OMA.S_oeis_a247034.count 260 = 34 := by
  refine count_of_blocks (sx := 588) (blocks := [(129, 15), (257, 19), (260, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness035 : OMA.S_oeis_a247034.count 37 = 35 := by
  refine count_of_blocks (sx := 38) (blocks := [(37, 35)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness036 : OMA.S_oeis_a247034.count 57 = 36 := by
  refine count_of_blocks (sx := 80) (blocks := [(57, 36)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness037 : OMA.S_oeis_a247034.count 55 = 37 := by
  refine count_of_blocks (sx := 72) (blocks := [(55, 37)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness038 : OMA.S_oeis_a247034.count 74 = 38 := by
  refine count_of_blocks (sx := 114) (blocks := [(74, 38)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness039 : OMA.S_oeis_a247034.count 41 = 39 := by
  refine count_of_blocks (sx := 42) (blocks := [(41, 39)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness040 : OMA.S_oeis_a247034.count 1170 = 40 := by
  refine count_of_blocks (sx := 3276) (blocks := [(129, 1), (257, 4), (385, 4), (513, 4), (641, 5), (769, 5), (897, 4),
      (1025, 7), (1153, 6), (1170, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness041 : OMA.S_oeis_a247034.count 43 = 41 := by
  refine count_of_blocks (sx := 44) (blocks := [(43, 41)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness042 : OMA.S_oeis_a247034.count 196 = 42 := by
  refine count_of_blocks (sx := 399) (blocks := [(129, 28), (196, 14)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness043 : OMA.S_oeis_a247034.count 82 = 43 := by
  refine count_of_blocks (sx := 126) (blocks := [(82, 43)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness044 : OMA.S_oeis_a247034.count 69 = 44 := by
  refine count_of_blocks (sx := 96) (blocks := [(69, 44)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness045 : OMA.S_oeis_a247034.count 47 = 45 := by
  refine count_of_blocks (sx := 48) (blocks := [(47, 45)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness046 : OMA.S_oeis_a247034.count 10440 = 46 := by
  refine count_of_blocks (sx := 35100) (blocks := [(129, 0), (257, 0), (385, 0), (513, 0), (641, 0), (769, 0), (897, 1),
      (1025, 0), (1153, 0), (1281, 1), (1409, 0), (1537, 1), (1665, 0), (1793, 1),
      (1921, 0), (2049, 0), (2177, 1), (2305, 0), (2433, 0), (2561, 1), (2689, 1),
      (2817, 0), (2945, 1), (3073, 0), (3201, 0), (3329, 0), (3457, 1), (3585, 0),
      (3713, 1), (3841, 1), (3969, 1), (4097, 0), (4225, 1), (4353, 1), (4481, 0),
      (4609, 0), (4737, 2), (4865, 0), (4993, 0), (5121, 1), (5249, 0), (5377, 1),
      (5505, 2), (5633, 1), (5761, 1), (5889, 1), (6017, 1), (6145, 1), (6273, 1),
      (6401, 1), (6529, 1), (6657, 1), (6785, 1), (6913, 1), (7041, 0), (7169, 1),
      (7297, 1), (7425, 0), (7553, 0), (7681, 1), (7809, 0), (7937, 1), (8065, 1),
      (8193, 0), (8321, 1), (8449, 1), (8577, 0), (8705, 1), (8833, 1), (8961, 0),
      (9089, 1), (9217, 0), (9345, 1), (9473, 1), (9601, 0), (9729, 1), (9857, 0),
      (9985, 1), (10113, 1), (10241, 0), (10369, 0), (10440, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness047 : OMA.S_oeis_a247034.count 154 = 47 := by
  refine count_of_blocks (sx := 288) (blocks := [(129, 39), (154, 8)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness048 : OMA.S_oeis_a247034.count 222 = 48 := by
  refine count_of_blocks (sx := 456) (blocks := [(129, 27), (222, 21)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness049 : OMA.S_oeis_a247034.count 94 = 49 := by
  refine count_of_blocks (sx := 144) (blocks := [(94, 49)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness050 : OMA.S_oeis_a247034.count 520 = 50 := by
  refine count_of_blocks (sx := 1260) (blocks := [(129, 11), (257, 13), (385, 13), (513, 13), (520, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness051 : OMA.S_oeis_a247034.count 53 = 51 := by
  refine count_of_blocks (sx := 54) (blocks := [(53, 51)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness052 : OMA.S_oeis_a247034.count 744 = 52 := by
  refine count_of_blocks (sx := 1920) (blocks := [(129, 8), (257, 8), (385, 10), (513, 10), (641, 10), (744, 6)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness053 : OMA.S_oeis_a247034.count 148 = 53 := by
  refine count_of_blocks (sx := 266) (blocks := [(129, 47), (148, 6)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness054 : OMA.S_oeis_a247034.count 77 = 54 := by
  refine count_of_blocks (sx := 96) (blocks := [(77, 54)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness055 : OMA.S_oeis_a247034.count 190 = 55 := by
  refine count_of_blocks (sx := 360) (blocks := [(129, 37), (190, 18)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness056 : OMA.S_oeis_a247034.count 87 = 56 := by
  refine count_of_blocks (sx := 120) (blocks := [(87, 56)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness057 : OMA.S_oeis_a247034.count 59 = 57 := by
  refine count_of_blocks (sx := 60) (blocks := [(59, 57)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness058 : OMA.S_oeis_a247034.count 182 = 58 := by
  refine count_of_blocks (sx := 336) (blocks := [(129, 41), (182, 17)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness059 : OMA.S_oeis_a247034.count 61 = 59 := by
  refine count_of_blocks (sx := 62) (blocks := [(61, 59)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness060 : OMA.S_oeis_a247034.count 93 = 60 := by
  refine count_of_blocks (sx := 128) (blocks := [(93, 60)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness061 : OMA.S_oeis_a247034.count 352 = 61 := by
  refine count_of_blocks (sx := 756) (blocks := [(129, 22), (257, 21), (352, 18)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness062 : OMA.S_oeis_a247034.count 350 = 62 := by
  refine count_of_blocks (sx := 744) (blocks := [(129, 23), (257, 21), (350, 18)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness063 : OMA.S_oeis_a247034.count 165 = 63 := by
  refine count_of_blocks (sx := 288) (blocks := [(129, 48), (165, 15)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness064 : OMA.S_oeis_a247034.count 118 = 64 := by
  refine count_of_blocks (sx := 180) (blocks := [(118, 64)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness065 : OMA.S_oeis_a247034.count 67 = 65 := by
  refine count_of_blocks (sx := 68) (blocks := [(67, 65)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness066 : OMA.S_oeis_a247034.count 91 = 66 := by
  refine count_of_blocks (sx := 112) (blocks := [(91, 66)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness067 : OMA.S_oeis_a247034.count 95 = 67 := by
  refine count_of_blocks (sx := 120) (blocks := [(95, 67)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness068 : OMA.S_oeis_a247034.count 1944 = 68 := by
  refine count_of_blocks (sx := 5460) (blocks := [(129, 1), (257, 4), (385, 4), (513, 4), (641, 5), (769, 4), (897, 4),
      (1025, 7), (1153, 6), (1281, 6), (1409, 5), (1537, 4), (1665, 4), (1793, 4),
      (1921, 6), (1944, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness069 : OMA.S_oeis_a247034.count 71 = 69 := by
  refine count_of_blocks (sx := 72) (blocks := [(71, 69)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness070 : OMA.S_oeis_a247034.count 188 = 70 := by
  refine count_of_blocks (sx := 336) (blocks := [(129, 47), (188, 23)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness071 : OMA.S_oeis_a247034.count 73 = 71 := by
  refine count_of_blocks (sx := 74) (blocks := [(73, 71)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness072 : OMA.S_oeis_a247034.count 1392 = 72 := by
  refine count_of_blocks (sx := 3720) (blocks := [(129, 3), (257, 7), (385, 6), (513, 7), (641, 8), (769, 5), (897, 6),
      (1025, 8), (1153, 8), (1281, 7), (1392, 7)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness073 : OMA.S_oeis_a247034.count 111 = 73 := by
  refine count_of_blocks (sx := 152) (blocks := [(111, 73)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness074 : OMA.S_oeis_a247034.count 616 = 74 := by
  refine count_of_blocks (sx := 1440) (blocks := [(129, 12), (257, 16), (385, 16), (513, 16), (616, 14)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness075 : OMA.S_oeis_a247034.count 800 = 75 := by
  refine count_of_blocks (sx := 1953) (blocks := [(129, 11), (257, 13), (385, 12), (513, 13), (641, 12), (769, 12), (800, 2)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness076 : OMA.S_oeis_a247034.count 250 = 76 := by
  refine count_of_blocks (sx := 468) (blocks := [(129, 39), (250, 37)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness077 : OMA.S_oeis_a247034.count 79 = 77 := by
  refine count_of_blocks (sx := 80) (blocks := [(79, 77)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness078 : OMA.S_oeis_a247034.count 142 = 78 := by
  refine count_of_blocks (sx := 216) (blocks := [(129, 71), (142, 7)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness079 : OMA.S_oeis_a247034.count 212 = 79 := by
  refine count_of_blocks (sx := 378) (blocks := [(129, 47), (212, 32)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness080 : OMA.S_oeis_a247034.count 146 = 80 := by
  refine count_of_blocks (sx := 222) (blocks := [(129, 71), (146, 9)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness081 : OMA.S_oeis_a247034.count 83 = 81 := by
  refine count_of_blocks (sx := 84) (blocks := [(83, 81)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness082 : OMA.S_oeis_a247034.count 296 = 82 := by
  refine count_of_blocks (sx := 570) (blocks := [(129, 36), (257, 36), (296, 10)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness083 : OMA.S_oeis_a247034.count 558 = 83 := by
  refine count_of_blocks (sx := 1248) (blocks := [(129, 16), (257, 21), (385, 20), (513, 19), (558, 7)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness084 : OMA.S_oeis_a247034.count 1040 = 84 := by
  refine count_of_blocks (sx := 2604) (blocks := [(129, 9), (257, 10), (385, 12), (513, 11), (641, 11), (769, 10), (897, 10),
      (1025, 10), (1040, 1)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness085 : OMA.S_oeis_a247034.count 129 = 85 := by
  refine count_of_blocks (sx := 176) (blocks := [(129, 85)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness086 : OMA.S_oeis_a247034.count 368 = 86 := by
  refine count_of_blocks (sx := 744) (blocks := [(129, 28), (257, 29), (368, 29)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness087 : OMA.S_oeis_a247034.count 89 = 87 := by
  refine count_of_blocks (sx := 90) (blocks := [(89, 87)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness088 : OMA.S_oeis_a247034.count 119 = 88 := by
  refine count_of_blocks (sx := 144) (blocks := [(119, 88)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness089 : OMA.S_oeis_a247034.count 125 = 89 := by
  refine count_of_blocks (sx := 156) (blocks := [(125, 89)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness090 : OMA.S_oeis_a247034.count 4896 = 90 := by
  refine count_of_blocks (sx := 14742) (blocks := [(129, 0), (257, 2), (385, 1), (513, 3), (641, 2), (769, 2), (897, 2),
      (1025, 3), (1153, 1), (1281, 2), (1409, 2), (1537, 2), (1665, 3), (1793, 1),
      (1921, 5), (2049, 3), (2177, 2), (2305, 2), (2433, 3), (2561, 1), (2689, 2),
      (2817, 3), (2945, 3), (3073, 3), (3201, 3), (3329, 3), (3457, 2), (3585, 2),
      (3713, 2), (3841, 4), (3969, 2), (4097, 2), (4225, 2), (4353, 2), (4481, 3),
      (4609, 3), (4737, 3), (4865, 4), (4896, 0)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness091 : OMA.S_oeis_a247034.count 980 = 91 := by
  refine count_of_blocks (sx := 2394) (blocks := [(129, 11), (257, 13), (385, 12), (513, 13), (641, 12), (769, 12), (897, 11),
      (980, 7)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness092 : OMA.S_oeis_a247034.count 244 = 92 := by
  refine count_of_blocks (sx := 434) (blocks := [(129, 47), (244, 45)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness093 : OMA.S_oeis_a247034.count 121 = 93 := by
  refine count_of_blocks (sx := 133) (blocks := [(121, 93)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness094 : OMA.S_oeis_a247034.count 171 = 94 := by
  refine count_of_blocks (sx := 260) (blocks := [(129, 71), (171, 23)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness095 : OMA.S_oeis_a247034.count 97 = 95 := by
  refine count_of_blocks (sx := 98) (blocks := [(97, 95)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness096 : OMA.S_oeis_a247034.count 728 = 96 := by
  refine count_of_blocks (sx := 1680) (blocks := [(129, 14), (257, 18), (385, 17), (513, 16), (641, 19), (728, 12)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness097 : OMA.S_oeis_a247034.count 310 = 97 := by
  refine count_of_blocks (sx := 576) (blocks := [(129, 40), (257, 41), (310, 16)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness098 : OMA.S_oeis_a247034.count 804 = 98 := by
  refine count_of_blocks (sx := 1904) (blocks := [(129, 12), (257, 14), (385, 16), (513, 16), (641, 18), (769, 18), (804, 4)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness099 : OMA.S_oeis_a247034.count 101 = 99 := by
  refine count_of_blocks (sx := 102) (blocks := [(101, 99)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem witness100 : OMA.S_oeis_a247034.count 178 = 100 := by
  refine count_of_blocks (sx := 270) (blocks := [(129, 71), (178, 29)])
    (by decide) (by decide +kernel) ?_ (by decide)
  simp only [CertifiedBlocks] <;> (repeat' apply And.intro) <;> decide +kernel

end A247034

set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a247034_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by decide, A247034.witness000⟩
  · exact ⟨3, by decide, A247034.witness001⟩
  · exact ⟨10, by decide, A247034.witness002⟩
  · exact ⟨5, by decide, A247034.witness003⟩
  · exact ⟨9, by decide, A247034.witness004⟩
  · exact ⟨7, by decide, A247034.witness005⟩
  · exact ⟨15, by decide, A247034.witness006⟩
  · exact ⟨32, by decide, A247034.witness007⟩
  · exact ⟨132, by decide, A247034.witness008⟩
  · exact ⟨11, by decide, A247034.witness009⟩
  · exact ⟨21, by decide, A247034.witness010⟩
  · exact ⟨13, by decide, A247034.witness011⟩
  · exact ⟨44, by decide, A247034.witness012⟩
  · exact ⟨70, by decide, A247034.witness013⟩
  · exact ⟨52, by decide, A247034.witness014⟩
  · exact ⟨17, by decide, A247034.witness015⟩
  · exact ⟨25, by decide, A247034.witness016⟩
  · exact ⟨19, by decide, A247034.witness017⟩
  · exact ⟨38, by decide, A247034.witness018⟩
  · exact ⟨33, by decide, A247034.witness019⟩
  · exact ⟨198, by decide, A247034.witness020⟩
  · exact ⟨23, by decide, A247034.witness021⟩
  · exact ⟨35, by decide, A247034.witness022⟩
  · exact ⟨46, by decide, A247034.witness023⟩
  · exact ⟨39, by decide, A247034.witness024⟩
  · exact ⟨76, by decide, A247034.witness025⟩
  · exact ⟨234, by decide, A247034.witness026⟩
  · exact ⟨29, by decide, A247034.witness027⟩
  · exact ⟨220, by decide, A247034.witness028⟩
  · exact ⟨31, by decide, A247034.witness029⟩
  · exact ⟨224, by decide, A247034.witness030⟩
  · exact ⟨62, by decide, A247034.witness031⟩
  · exact ⟨51, by decide, A247034.witness032⟩
  · exact ⟨136, by decide, A247034.witness033⟩
  · exact ⟨260, by decide, A247034.witness034⟩
  · exact ⟨37, by decide, A247034.witness035⟩
  · exact ⟨57, by decide, A247034.witness036⟩
  · exact ⟨55, by decide, A247034.witness037⟩
  · exact ⟨74, by decide, A247034.witness038⟩
  · exact ⟨41, by decide, A247034.witness039⟩
  · exact ⟨1170, by decide, A247034.witness040⟩
  · exact ⟨43, by decide, A247034.witness041⟩
  · exact ⟨196, by decide, A247034.witness042⟩
  · exact ⟨82, by decide, A247034.witness043⟩
  · exact ⟨69, by decide, A247034.witness044⟩
  · exact ⟨47, by decide, A247034.witness045⟩
  · exact ⟨10440, by decide, A247034.witness046⟩
  · exact ⟨154, by decide, A247034.witness047⟩
  · exact ⟨222, by decide, A247034.witness048⟩
  · exact ⟨94, by decide, A247034.witness049⟩
  · exact ⟨520, by decide, A247034.witness050⟩
  · exact ⟨53, by decide, A247034.witness051⟩
  · exact ⟨744, by decide, A247034.witness052⟩
  · exact ⟨148, by decide, A247034.witness053⟩
  · exact ⟨77, by decide, A247034.witness054⟩
  · exact ⟨190, by decide, A247034.witness055⟩
  · exact ⟨87, by decide, A247034.witness056⟩
  · exact ⟨59, by decide, A247034.witness057⟩
  · exact ⟨182, by decide, A247034.witness058⟩
  · exact ⟨61, by decide, A247034.witness059⟩
  · exact ⟨93, by decide, A247034.witness060⟩
  · exact ⟨352, by decide, A247034.witness061⟩
  · exact ⟨350, by decide, A247034.witness062⟩
  · exact ⟨165, by decide, A247034.witness063⟩
  · exact ⟨118, by decide, A247034.witness064⟩
  · exact ⟨67, by decide, A247034.witness065⟩
  · exact ⟨91, by decide, A247034.witness066⟩
  · exact ⟨95, by decide, A247034.witness067⟩
  · exact ⟨1944, by decide, A247034.witness068⟩
  · exact ⟨71, by decide, A247034.witness069⟩
  · exact ⟨188, by decide, A247034.witness070⟩
  · exact ⟨73, by decide, A247034.witness071⟩
  · exact ⟨1392, by decide, A247034.witness072⟩
  · exact ⟨111, by decide, A247034.witness073⟩
  · exact ⟨616, by decide, A247034.witness074⟩
  · exact ⟨800, by decide, A247034.witness075⟩
  · exact ⟨250, by decide, A247034.witness076⟩
  · exact ⟨79, by decide, A247034.witness077⟩
  · exact ⟨142, by decide, A247034.witness078⟩
  · exact ⟨212, by decide, A247034.witness079⟩
  · exact ⟨146, by decide, A247034.witness080⟩
  · exact ⟨83, by decide, A247034.witness081⟩
  · exact ⟨296, by decide, A247034.witness082⟩
  · exact ⟨558, by decide, A247034.witness083⟩
  · exact ⟨1040, by decide, A247034.witness084⟩
  · exact ⟨129, by decide, A247034.witness085⟩
  · exact ⟨368, by decide, A247034.witness086⟩
  · exact ⟨89, by decide, A247034.witness087⟩
  · exact ⟨119, by decide, A247034.witness088⟩
  · exact ⟨125, by decide, A247034.witness089⟩
  · exact ⟨4896, by decide, A247034.witness090⟩
  · exact ⟨980, by decide, A247034.witness091⟩
  · exact ⟨244, by decide, A247034.witness092⟩
  · exact ⟨121, by decide, A247034.witness093⟩
  · exact ⟨171, by decide, A247034.witness094⟩
  · exact ⟨97, by decide, A247034.witness095⟩
  · exact ⟨728, by decide, A247034.witness096⟩
  · exact ⟨310, by decide, A247034.witness097⟩
  · exact ⟨804, by decide, A247034.witness098⟩
  · exact ⟨101, by decide, A247034.witness099⟩
  · exact ⟨178, by decide, A247034.witness100⟩
