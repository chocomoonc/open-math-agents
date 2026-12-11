import OMAStatements.S_mo_201121

open OMA.S_mo_201121

private def complementXor (A : Finset (Fin 8)) : Fin 8 :=
  let bits := (List.finRange 8).foldl (fun x i => if i ∈ A then x else Nat.xor x i.val) 0
  ⟨bits % 8, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem xorGood : GoodChoice 8 5 complementXor := by
  unfold GoodChoice
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201121.main) :=
  fun h => h 8 5 (by decide) (by decide) ⟨complementXor, xorGood⟩
