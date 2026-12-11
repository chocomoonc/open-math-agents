import OMAReductions.R_oeis_a236831_R1

-- SPDX-License-Identifier: Apache-2.0
-- Explicit certificates for all integers from 14 through 3000.

namespace OMA.A236831Finite


def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → ¬ d.val ∣ n)

lemma trialPrime_iff (n : ℕ) : trialPrime n = true ↔ Nat.Prime n := by
  simp only [trialPrime, decide_eq_true_eq]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, hd⟩
    exact ⟨hn, fun d hd2 hds => hd ⟨d, by omega⟩ hd2⟩
  · rintro ⟨hn, hd⟩
    exact ⟨hn, fun d hd2 => hd d.val hd2 (by omega)⟩

def factorial94 : ℕ := 108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000

lemma factorial94_eq : factorial94 = Nat.factorial 94 := by decide +kernel

lemma gcdPrime_iff (n : ℕ) (hn : 94 < n) (hmax : n ≤ 9000) :
    (n.gcd factorial94 == 1) = true ↔ n.Prime := by
  simp only [beq_iff_eq, factorial94_eq]
  change n.Coprime (Nat.factorial 94) ↔ n.Prime
  rw [Nat.coprime_factorial_iff (show n ≠ 1 by omega)]
  constructor
  · intro hfac
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hm : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hs
    have hb0 : Nat.sqrt 9000 ≤ 94 :=
      Nat.le_of_lt_succ ((Nat.sqrt_lt').mpr (show 9000 < 95 ^ 2 by decide))
    have hb : Nat.sqrt n ≤ 94 := (Nat.sqrt_le_sqrt hmax).trans hb0
    omega
  · intro hp
    simpa only [hp.minFac_eq] using hn

def isPrime (n : ℕ) : Bool :=
  if 94 < n ∧ n ≤ 9000 then n.gcd factorial94 == 1 else trialPrime n

lemma isPrime_iff (n : ℕ) : isPrime n = true ↔ Nat.Prime n := by
  unfold isPrime
  split
  · rename_i hn
    exact gcdPrime_iff n hn.1 hn.2
  · exact trialPrime_iff n


def packedAt (data i : ℕ) : ℕ := data / 8192 ^ i % 8192

lemma packedAt_zero (data : ℕ) : packedAt data 0 = data % 8192 := by
  simp [packedAt]

lemma packedAt_succ (data i : ℕ) :
    packedAt data (i + 1) = packedAt (data / 8192) i := by
  simp only [packedAt, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

def tableCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, data => decide (data = 0)
  | count + 1, start, data =>
      if isPrime start then
        decide (data % 8192 = start) && tableCheck count (start + 1) (data / 8192)
      else tableCheck count (start + 1) data

lemma tableCheck_sound (count : ℕ) :
    ∀ start data : ℕ, tableCheck count start data = true →
      ∀ i : ℕ, packedAt data i ≠ 0 →
        Nat.nth Nat.Prime (Nat.count Nat.Prime start + i) = packedAt data i := by
  induction count with
  | zero =>
      intro start data hc i hi
      have hd : data = 0 := by simpa only [tableCheck, decide_eq_true_eq] using hc
      simp [hd, packedAt] at hi
  | succ count ih =>
      intro start data hc i hi
      by_cases hp : isPrime start = true
      · have hp' : Nat.Prime start := (isPrime_iff start).mp hp
        have hc' : data % 8192 = start ∧ tableCheck count (start + 1) (data / 8192) = true := by
          simpa only [tableCheck, hp, Bool.true_eq, if_true, Bool.and_eq_true,
            decide_eq_true_eq] using hc
        cases i with
        | zero =>
            simpa only [Nat.add_zero, packedAt_zero, hc'.1] using Nat.nth_count hp'
        | succ i =>
            rw [packedAt_succ] at hi ⊢
            have hr := ih (start + 1) (data / 8192) hc'.2 i hi
            simpa only [Nat.count_succ, if_pos hp', Nat.add_assoc, Nat.add_comm 1 i] using hr
      · have hp' : ¬Nat.Prime start := fun h => hp ((isPrime_iff start).mpr h)
        have hc' : tableCheck count (start + 1) data = true := by
          simpa only [tableCheck, hp, Bool.false_eq_true, if_false] using hc
        have hr := ih (start + 1) data hc' i hi
        simpa only [Nat.count_succ, if_neg hp', Nat.add_zero] using hr

lemma tableCheck_nth {count data : ℕ} (h : tableCheck count 0 data = true)
    (i : ℕ) (hi : packedAt data i ≠ 0) :
    Nat.nth Nat.Prime i = packedAt data i := by
  simpa only [Nat.count_zero, Nat.zero_add] using tableCheck_sound count 0 data h i hi


def tableChunk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, data, tail => decide (data = tail)
  | count + 1, start, data, tail =>
      if isPrime start then
        decide (data % 8192 = start) && tableChunk count (start + 1) (data / 8192) tail
      else tableChunk count (start + 1) data tail

lemma tableChunk_sound (a : ℕ) :
    ∀ b start data tail : ℕ,
      tableChunk a start data tail = true →
      tableCheck b (start + a) tail = true →
      tableCheck (a + b) start data = true := by
  induction a with
  | zero =>
      intro b start data tail hc ht
      have he : data = tail := by simpa only [tableChunk, decide_eq_true_eq] using hc
      simpa only [Nat.zero_add, Nat.add_zero, he] using ht
  | succ a ih =>
      intro b start data tail hc ht
      have ht' : tableCheck b (start + 1 + a) tail = true := by
        simpa only [Nat.add_assoc, Nat.add_comm 1 a] using ht
      by_cases hp : isPrime start = true
      · have hc' : data % 8192 = start ∧ tableChunk a (start + 1) (data / 8192) tail = true := by
          simpa only [tableChunk, hp, Bool.true_eq, if_true, Bool.and_eq_true,
            decide_eq_true_eq] using hc
        have hi := ih b (start + 1) (data / 8192) tail hc'.2 ht'
        rw [Nat.succ_add]
        simpa only [tableCheck, hp, Bool.true_eq, if_true, Bool.and_eq_true,
          decide_eq_true_eq, hc'.1, true_and] using hi
      · have hc' : tableChunk a (start + 1) data tail = true := by
          simpa only [tableChunk, hp, Bool.false_eq_true, if_false] using hc
        have hi := ih b (start + 1) data tail hc' ht'
        rw [Nat.succ_add]
        simpa only [tableCheck, hp, Bool.false_eq_true, if_false] using hi


def primeData : ℕ := 934903384698725685934268983576824533420371255718752071975879341256340192026640028713798313858164021779233421978160349281637138637526351845735996565421134790642979372499526094413026753098853947036798797063589800544307177363577989452014770232083722497649461466658698905622499668881930465664338891744286657191730858451576199181660279753654884836923065225903058941808526338814398567743038597441777005971118464473741664221366780689546077979084577512033707305920565701473775266122891635352216089478520504097312553428241415716991298421102122784601213770703486488234113379514185138155700689407993052232470582372575744461122898801571468479933877802904679636699151968592166319264790146701304743497203758227332471503421929091231531920756970898060942152857313351620575562870831130661238656414797512544373322883691450370498554422376340846417476027190240932386825968075182278103030017818189850372802556401298409129398896550620803485945854656419563824604732760472542621887447835407509916672422361722965944837688347634979932991193352733191411423087746580646497085320144916435786040194895235273918315113667188071216860683696654494633783545800370488789310175553054697376195173655081865377865209519677142498260296565339621937493914568631791659854895606124699616113752705159788572235079070567111248432973360345808855529996082278440456510600590782129421373977310733575310052766199521174819649422044946818544014151986247383045196398492539771638837970711762253842415004135751220386662048912320705510263807863600575890763544007656039993603754656928095720018295220233891935891109613046458601569557354611181528293130476504301068403996310843322542778302204628683340532187953350679780742799385534630447912393277541165915408454863746217508866084336693504481067888565954589395793917059593205218885457993890089723007385922196318296086129027482343178989651847504399718355218084327245823131269127688504034712893029827367571783820966180470573708274376206263120091924972016637488630724045021128311803081217957769487282270264765800698569436700569376277823550614851752471368209954025196784744277352795815108017289059656467754565582542867671198781436612131812164950860460202208448195685536432236351229380435449604112545748012317861541985422862015167086691036417503347245397068856638905498755855158904521836319516030925609955299983754448452004580898858736255445910957979305916008733835817257459842582707950994467783515239091683413138471466994525135418484915803059958193050378871352485156209752792277011859079486461246412214036920679026002141828415408776747810629588771586802018256790301806329181625519271504806188599990223078430655756492881807885079467324823014596999145115102034802755756271134284400311870024617674812681840315076396331088653117020311677653039636774121066242819279139677678827069381239509680980393169994787563667995913907690336676092105720603378584981767375519124339345344329869336154033891006681359907069669991644804939006926544693225144761999379423234

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_0 : tableChunk 200 0 primeData (primeData / 8192 ^ 46) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_200 : tableChunk 200 200 (primeData / 8192 ^ 46) (primeData / 8192 ^ 78) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_400 : tableChunk 200 400 (primeData / 8192 ^ 78) (primeData / 8192 ^ 109) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_600 : tableChunk 200 600 (primeData / 8192 ^ 109) (primeData / 8192 ^ 139) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_800 : tableChunk 200 800 (primeData / 8192 ^ 139) (primeData / 8192 ^ 168) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_1000 : tableChunk 200 1000 (primeData / 8192 ^ 168) (primeData / 8192 ^ 196) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_1200 : tableChunk 200 1200 (primeData / 8192 ^ 196) (primeData / 8192 ^ 222) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_1400 : tableChunk 200 1400 (primeData / 8192 ^ 222) (primeData / 8192 ^ 251) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_1600 : tableChunk 200 1600 (primeData / 8192 ^ 251) (primeData / 8192 ^ 278) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_1800 : tableChunk 200 1800 (primeData / 8192 ^ 278) (primeData / 8192 ^ 303) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_2000 : tableChunk 200 2000 (primeData / 8192 ^ 303) (primeData / 8192 ^ 327) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_2200 : tableChunk 200 2200 (primeData / 8192 ^ 327) (primeData / 8192 ^ 357) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_2400 : tableChunk 200 2400 (primeData / 8192 ^ 357) (primeData / 8192 ^ 378) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_2600 : tableChunk 200 2600 (primeData / 8192 ^ 378) (primeData / 8192 ^ 407) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_2800 : tableChunk 200 2800 (primeData / 8192 ^ 407) (primeData / 8192 ^ 430) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_3000 : tableChunk 200 3000 (primeData / 8192 ^ 430) (primeData / 8192 ^ 452) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_3200 : tableChunk 200 3200 (primeData / 8192 ^ 452) (primeData / 8192 ^ 478) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_3400 : tableChunk 200 3400 (primeData / 8192 ^ 478) (primeData / 8192 ^ 503) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_3600 : tableChunk 200 3600 (primeData / 8192 ^ 503) (primeData / 8192 ^ 528) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_3800 : tableChunk 200 3800 (primeData / 8192 ^ 528) (primeData / 8192 ^ 550) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_4000 : tableChunk 200 4000 (primeData / 8192 ^ 550) (primeData / 8192 ^ 574) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_4200 : tableChunk 200 4200 (primeData / 8192 ^ 574) (primeData / 8192 ^ 599) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_4400 : tableChunk 200 4400 (primeData / 8192 ^ 599) (primeData / 8192 ^ 622) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_4600 : tableChunk 200 4600 (primeData / 8192 ^ 622) (primeData / 8192 ^ 646) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_4800 : tableChunk 200 4800 (primeData / 8192 ^ 646) (primeData / 8192 ^ 669) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_5000 : tableChunk 200 5000 (primeData / 8192 ^ 669) (primeData / 8192 ^ 692) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_5200 : tableChunk 200 5200 (primeData / 8192 ^ 692) (primeData / 8192 ^ 712) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_5400 : tableChunk 200 5400 (primeData / 8192 ^ 712) (primeData / 8192 ^ 738) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
lemma primeData_block_5600 : tableChunk 90 5600 (primeData / 8192 ^ 738) 0 = true := by
  decide +kernel

lemma primeData_checked : tableCheck 5690 0 primeData = true := by
  apply tableChunk_sound 200 5490 0 primeData (primeData / 8192 ^ 46) primeData_block_0
  apply tableChunk_sound 200 5290 200 (primeData / 8192 ^ 46) (primeData / 8192 ^ 78) primeData_block_200
  apply tableChunk_sound 200 5090 400 (primeData / 8192 ^ 78) (primeData / 8192 ^ 109) primeData_block_400
  apply tableChunk_sound 200 4890 600 (primeData / 8192 ^ 109) (primeData / 8192 ^ 139) primeData_block_600
  apply tableChunk_sound 200 4690 800 (primeData / 8192 ^ 139) (primeData / 8192 ^ 168) primeData_block_800
  apply tableChunk_sound 200 4490 1000 (primeData / 8192 ^ 168) (primeData / 8192 ^ 196) primeData_block_1000
  apply tableChunk_sound 200 4290 1200 (primeData / 8192 ^ 196) (primeData / 8192 ^ 222) primeData_block_1200
  apply tableChunk_sound 200 4090 1400 (primeData / 8192 ^ 222) (primeData / 8192 ^ 251) primeData_block_1400
  apply tableChunk_sound 200 3890 1600 (primeData / 8192 ^ 251) (primeData / 8192 ^ 278) primeData_block_1600
  apply tableChunk_sound 200 3690 1800 (primeData / 8192 ^ 278) (primeData / 8192 ^ 303) primeData_block_1800
  apply tableChunk_sound 200 3490 2000 (primeData / 8192 ^ 303) (primeData / 8192 ^ 327) primeData_block_2000
  apply tableChunk_sound 200 3290 2200 (primeData / 8192 ^ 327) (primeData / 8192 ^ 357) primeData_block_2200
  apply tableChunk_sound 200 3090 2400 (primeData / 8192 ^ 357) (primeData / 8192 ^ 378) primeData_block_2400
  apply tableChunk_sound 200 2890 2600 (primeData / 8192 ^ 378) (primeData / 8192 ^ 407) primeData_block_2600
  apply tableChunk_sound 200 2690 2800 (primeData / 8192 ^ 407) (primeData / 8192 ^ 430) primeData_block_2800
  apply tableChunk_sound 200 2490 3000 (primeData / 8192 ^ 430) (primeData / 8192 ^ 452) primeData_block_3000
  apply tableChunk_sound 200 2290 3200 (primeData / 8192 ^ 452) (primeData / 8192 ^ 478) primeData_block_3200
  apply tableChunk_sound 200 2090 3400 (primeData / 8192 ^ 478) (primeData / 8192 ^ 503) primeData_block_3400
  apply tableChunk_sound 200 1890 3600 (primeData / 8192 ^ 503) (primeData / 8192 ^ 528) primeData_block_3600
  apply tableChunk_sound 200 1690 3800 (primeData / 8192 ^ 528) (primeData / 8192 ^ 550) primeData_block_3800
  apply tableChunk_sound 200 1490 4000 (primeData / 8192 ^ 550) (primeData / 8192 ^ 574) primeData_block_4000
  apply tableChunk_sound 200 1290 4200 (primeData / 8192 ^ 574) (primeData / 8192 ^ 599) primeData_block_4200
  apply tableChunk_sound 200 1090 4400 (primeData / 8192 ^ 599) (primeData / 8192 ^ 622) primeData_block_4400
  apply tableChunk_sound 200 890 4600 (primeData / 8192 ^ 622) (primeData / 8192 ^ 646) primeData_block_4600
  apply tableChunk_sound 200 690 4800 (primeData / 8192 ^ 646) (primeData / 8192 ^ 669) primeData_block_4800
  apply tableChunk_sound 200 490 5000 (primeData / 8192 ^ 669) (primeData / 8192 ^ 692) primeData_block_5000
  apply tableChunk_sound 200 290 5200 (primeData / 8192 ^ 692) (primeData / 8192 ^ 712) primeData_block_5200
  apply tableChunk_sound 200 90 5400 (primeData / 8192 ^ 712) (primeData / 8192 ^ 738) primeData_block_5400
  apply tableChunk_sound 90 0 5600 (primeData / 8192 ^ 738) 0 primeData_block_5600
  decide

end OMA.A236831Finite

namespace OMA.A236831Finite

def allBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => f a
  | d + 1, a => allBlock f d a && allBlock f d (a + 2 ^ d)

lemma allBlock_sound (f : ℕ → Bool) (d : ℕ) :
    ∀ a : ℕ, allBlock f d a = true →
      ∀ n : ℕ, a ≤ n → n < a + 2 ^ d → f n = true := by
  induction d with
  | zero =>
      intro a h n hna hnb
      have hn : n = a := by
        simp only [pow_zero] at hnb
        omega
      simpa only [hn, allBlock] using h
  | succ d ih =>
      intro a h n hna hnb
      have hs : allBlock f d a = true ∧ allBlock f d (a + 2 ^ d) = true := by
        simpa only [allBlock, Bool.and_eq_true] using h
      by_cases hn : n < a + 2 ^ d
      · exact ih a hs.1 n hna hn
      · apply ih (a + 2 ^ d) hs.2 n (by omega)
        simp only [pow_succ] at hnb
        omega

def witnessAt (data n : ℕ) : ℕ := data / 1024 ^ (n - 14) % 1024

def rowCheck (test : ℕ → Bool) (primeAt : ℕ → ℕ) (data n : ℕ) : Bool :=
  let q := witnessAt data n
  let p := n - q
  decide (0 < q ∧ q ≤ n ∧ primeAt q ≠ 0) &&
    (test p && (test (p + 2) && test (p + primeAt q + 1)))

lemma rowCheck_sound (test : ℕ → Bool) (primeAt : ℕ → ℕ) (data n : ℕ)
    (htest : ∀ m, test m = true → Nat.Prime m)
    (hprime : ∀ q, primeAt q ≠ 0 → Nat.nth Nat.Prime (q - 1) = primeAt q)
    (h : rowCheck test primeAt data n = true) :
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (p + 2).Prime ∧
      (p + Nat.nth Nat.Prime (q - 1) + 1).Prime := by
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hq, hqn, hr⟩, hp, hp2, hpr⟩
  refine ⟨n - witnessAt data n, witnessAt data n, hq,
    Nat.sub_add_cancel hqn, htest _ hp, htest _ hp2, ?_⟩
  rw [hprime _ hr]
  exact htest _ hpr

end OMA.A236831Finite

namespace OMA.A236831Finite

def witnessData : ℕ :=
  1133933526294611610912561419060559893435616258269379820642956493952069518706756969579282334768083183090946212670061649203686291105398032397752149208217706222211012878670747143620021862075160299036485535803811372474347200614212277686896417765834759356543955462874343684572318469337663258443549349904019432568542125293177487191527121922806464460434186350999768566488061424252092779791491154584006894343289787061970628696737025732685520647812723759936619582083255424810839006915409325811718454939979264387601129617201280582347448009267583964075550321618575204572939034299877114801037328172343512805748274938579478543704172772966244356939477462529621211886939896407885976113448469422808754113790207569518498948761548711083167795774804208529386758472776188971413386669604506779201873615623512927156051765121917501716636449462321979161642594689684862804170310309022392920798991676653979345956906266047560349976058166405691666296683000623604846621236550778542027981771065072531717822554838455645586579592043638075250799173633740168035992913460926061823615185798324654739598641740556885663114104118165002089772930681294782808743821893082079469043364849938955941224543045344289942978495298451515288978315523193615844440784279061951353109636918747649271854723979424769875146966009096742486765795896113557206382964084321883657298507267464942257327984707951507040037648653800301393090459429969507822236804250349392417226474104424319900725707628106485607186220713154530927998066400745493185566663416472170214944646331168542603460507632157716076452080033230670843809224027294109065505261246286852760724867510521170815683400491320509642944043001004036684845708102817756191691730296848357572844245096001675510748314710604309453837980909616405363444532951223883258341451539824946278337189273204198038635106005236885975190768693593459822825991128589319526263670563506842328423241141009982549941766365442214446751984397494065124934918344027929140056280360493750549612764705263720049466740794595853863041424586562082718889703707050469295137714216603220132085384219615750847271862174397776503313320396602134799317390430381072878503612265039385229927264521374749234550883606646328962232866671264347520791591868784165884545665342342635829119906509597224593718592591935379390754541000097584020477295722759448292281530807048535889075958786409015480536886405646704789727846675111595371249612611137469222995512645669223200264492230791671101352111424392601278240951689839779742544177095999829785171628138890527670652794258484553990683189759531944418126149847144196050584085318314719591750521456167912992821258318355163594656613170269520681810148094678262085768332974102111005117216567352544324933179659655406646116126491534518165761361746118328544342450427566551120382282612757394649486981694079462285988670574852348525910648340671411689984653892218137268605706321709241558390010328446268819893231573275710013763425867162490048193990994460088000631275449955031748153989692878697371065838777199470067972122897512175212517249857591789870758384090246189032886898551866129613659300265357376425751321983451250240188176259782646891461621058522777516092626431960889164586931637033911279436088293657234164471752790744331906440607114118848816469160758726818717078683640907866728013347755151551710283404102117366231353563727882952128539120274545868814156254519343856427095796463227597359507578721260504271906292310821158982769502898555853631502668579194159357824693965579616093135535674529440988210047380301141461593746117624647027662123370813363651084902888659191656406328980455885756987793804594616858063779392226353897612518468939055556094437562503389485800985190937862106047508176939212132188425922459172525730894675718141728535714034185343827918834977207818620590635557018298139215814264455850109439947494402094188452745046758131804519959675632464121216388978827680692338360793420280746271214156476199085035766556703816427805934736879039396191635784195343232726669029677180875677868869315625691190656301756242104664762575011618297853056292000800234118874912780249070047881928269344367055415711073425832115623494427896015392346814942906795589206727127118374558423016631756779316402546962856384910260853151723927982717939471656985813181868383565677724444301159281108878089994939204642692726957999374052148783279609806157771527900907438407080580298173648109383759568812161782975242933893121725637823248450174029696544403416593301713838452233040942172144906140146407713733726909771485250844547503809958690847965599165453480660919553325884534275028443596986007475785035912016924479913635147591523022049984070128615527085196175537141526421854013742458494523491491659743613051745316370103225028078196961220459468175318689202320197380887175163129860898351714504346616486924290096845118791741508404356651835826107261475137911036530693215543170518791214425063811328070523060634371247567929481735610994829954053808292734294791454428431101643171300375183363612052063942720301819338858368287256636685708922967864111737876539938290972476970585699005121681796639418370235063177176311541858718629071443542455903161157462133405999356847025986226165590378158323216450087260958912777346421074112292951113528808760364758620278851711474257521438659669870309913758324609432247086151201911708635768188994513983820052626788727764387254823522839959858137127187761859991761437389914919945183004041740172991889072285522190529435491976543392227931485924453739465081801029855375629327217384850655411468443866797041328844612169888905485202246068923131355722022707640654628166607303633731865184389702377665908401545512777501562788831762644585952570207643439058190749091672682925280962676200480881590678794387635219276938935753632742775343424706408071165395930497345357608699585423090269303083321614052199277985610423753414176182200608114196517542895839505625171760652541282273184560276003902227253528647617650406720288394480460228895214870589129484472784298515549807101205888744348230152353000297377346348652898439178965954911348328517366454296445897694053119190029133708699246834080898499399096409893813246714388682274404550394895233503620217564680157486037071480128156657242475016042088276172305774539805490288474865330849285054366789226785509925025323557826263446652926655716977675354442153186945297092035213379614825704539970322152541656724916438902557059879111787550539579194552153593531319738971208013443101102079923069452799754380731365555876368004721072882778891228635936042002985216042206379275376327375651021750323776346294002868932610388390230512205199347799665822648765370850257816507196465850095293072093135874476441093585960311118471516475577124503017087321266889639704320832249341024816614518765771834992292671861353065860221740440577559270653694974319745217191565895170873979232314048917301032026356751702344355838436798390564352639384854558997821142230714466936854591388248193640272089747160398394465292627134478668425045294987821513540780879736614940982013892778712710926280904388999637986214395626736539681180753345018904894017860343162919479999397201261530793667495299946508483001946368526921591700700502064610935566552449246980416218501177346614066122911949545325426048626618019614082001652579685143535680387769996667266622097477232025664030843342294591519071700770352977071149345470163495285213701365278453353145586393724035625121811227505135985538510415212921387446773256460711703918392657310552635444600270401972620917525461178320674506516748416497970722972261173698405850882659008879501724800406963376355452337265255825621618159015481818903186888798389970095454890373042337138659825006956484459428961366843416009601873697179413454103316671765825911193041426060482967513175160277839906888867499986513039987601576721978089556592452483590531788912659873794785111711445505506285700812764653443666913546459789333533339144107783753500408949357710249037670969578737808200947687823567305414872434680887847548084226260735439452528011491721415527464687436114674434824096767580552161110701956550517453267255220083825582207799073691997538349554688970195293840392834900628369655732174946686488670723955014614875638649236694974782082393355250829704479129593805200075100528214769819946655828255709435150003501290491246101412669903053468129596382895256049081779468773321968438249987030837508741196395670041189807387390346807237822537593796206283699967744560929037998476338996877462617296018664680671862168871665924868031839147986004935526026683415933746677847076091189778636724827665736694510529870671784541014236897099826515644800778579933392748236935304410942935564616259875941728821910479784205082319935084511909132520787766324416135940616171317020087445714339459508591786600421474374289521937954573808073447667773665267305772551506898374222811022584485700016560005989260121794963337603044547038850498559614429586420905535874818918204383332811254728664482446084862979110975723609022322802747662544048246916191965051895190916901517481367032742325388704008850021168590660912262852557169151742914056908531875794778013731837502022472651791972438019

def primeAt (q : Nat) : Nat := packedAt primeData (q - 1)

def checkedRow (n : Nat) : Bool :=
  if 13 < n ∧ n ≤ 3000 then rowCheck isPrime primeAt witnessData n else true

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_00 : allBlock checkedRow 6 0 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_01 : allBlock checkedRow 6 64 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_02 : allBlock checkedRow 6 128 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_03 : allBlock checkedRow 6 192 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_04 : allBlock checkedRow 6 256 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_05 : allBlock checkedRow 6 320 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_06 : allBlock checkedRow 6 384 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_07 : allBlock checkedRow 6 448 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_08 : allBlock checkedRow 6 512 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_09 : allBlock checkedRow 6 576 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_10 : allBlock checkedRow 6 640 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_11 : allBlock checkedRow 6 704 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_12 : allBlock checkedRow 6 768 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_13 : allBlock checkedRow 6 832 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_14 : allBlock checkedRow 6 896 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_15 : allBlock checkedRow 6 960 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_16 : allBlock checkedRow 6 1024 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_17 : allBlock checkedRow 6 1088 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_18 : allBlock checkedRow 6 1152 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_19 : allBlock checkedRow 6 1216 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_20 : allBlock checkedRow 6 1280 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_21 : allBlock checkedRow 6 1344 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_22 : allBlock checkedRow 6 1408 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_23 : allBlock checkedRow 6 1472 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_24 : allBlock checkedRow 6 1536 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_25 : allBlock checkedRow 6 1600 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_26 : allBlock checkedRow 6 1664 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_27 : allBlock checkedRow 6 1728 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_28 : allBlock checkedRow 6 1792 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_29 : allBlock checkedRow 6 1856 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_30 : allBlock checkedRow 6 1920 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_31 : allBlock checkedRow 6 1984 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_32 : allBlock checkedRow 6 2048 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_33 : allBlock checkedRow 6 2112 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_34 : allBlock checkedRow 6 2176 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_35 : allBlock checkedRow 6 2240 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_36 : allBlock checkedRow 6 2304 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_37 : allBlock checkedRow 6 2368 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_38 : allBlock checkedRow 6 2432 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_39 : allBlock checkedRow 6 2496 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_40 : allBlock checkedRow 6 2560 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_41 : allBlock checkedRow 6 2624 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_42 : allBlock checkedRow 6 2688 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_43 : allBlock checkedRow 6 2752 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_44 : allBlock checkedRow 6 2816 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_45 : allBlock checkedRow 6 2880 = true := by
  decide +kernel

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem rows_46 : allBlock checkedRow 6 2944 = true := by
  decide +kernel

lemma rows_checked (k : ℕ) (hk : k < 47) :
    allBlock checkedRow 6 (64 * k) = true := by
  interval_cases k
  · exact rows_00
  · exact rows_01
  · exact rows_02
  · exact rows_03
  · exact rows_04
  · exact rows_05
  · exact rows_06
  · exact rows_07
  · exact rows_08
  · exact rows_09
  · exact rows_10
  · exact rows_11
  · exact rows_12
  · exact rows_13
  · exact rows_14
  · exact rows_15
  · exact rows_16
  · exact rows_17
  · exact rows_18
  · exact rows_19
  · exact rows_20
  · exact rows_21
  · exact rows_22
  · exact rows_23
  · exact rows_24
  · exact rows_25
  · exact rows_26
  · exact rows_27
  · exact rows_28
  · exact rows_29
  · exact rows_30
  · exact rows_31
  · exact rows_32
  · exact rows_33
  · exact rows_34
  · exact rows_35
  · exact rows_36
  · exact rows_37
  · exact rows_38
  · exact rows_39
  · exact rows_40
  · exact rows_41
  · exact rows_42
  · exact rows_43
  · exact rows_44
  · exact rows_45
  · exact rows_46

end OMA.A236831Finite

open OMA.A236831Finite

theorem OMA.solution : OMA.R_oeis_a236831_R1.H1 := by
  intro n hn hb
  have hk : n / 64 < 47 := by omega
  have h : checkedRow n = true :=
    allBlock_sound _ 6 (64 * (n / 64)) (rows_checked _ hk) n (by omega) (by omega)
  have hrow : rowCheck isPrime primeAt witnessData n = true := by
    simpa only [checkedRow, if_pos (show 13 < n ∧ n ≤ 3000 from ⟨hn, hb⟩)] using h
  have hresult := rowCheck_sound isPrime primeAt witnessData n
    (fun m hm => (isPrime_iff m).mp hm)
    (fun q hq => tableCheck_nth primeData_checked (q - 1) hq) hrow
  simpa only [OMA.S_oeis_a236831.prime] using hresult
