import OMAStatements.S_mo_202628
import Mathlib
open OMA.S_mo_202628
namespace OMA.S_mo_202628
variable {H K L : Type} [Group H] [Group K] [Group L]
private theorem comp_res (f : K →* H) (g : L →* K) (x : B H) : res g (res f x) = res (f.comp g) x :=
  DFunLike.congr_fun (show (res g).comp (res f) = _ by ext; rfl) x
private theorem id_res (x : B H) : res (MonoidHom.id H) x = x :=
  DFunLike.congr_fun (show res (MonoidHom.id H) = .id _ by ext; rfl) x
variable (G : Type) [Group G]
private def drop (n : ℕ) : P G (n+1) →* P G n where
  toFun x i := x i.succ
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem first (n : ℕ) (x : B (P G n)) : res (ins G (0 : Fin (n+2))) (res (drop G n) x) = x := by
  rw [comp_res, show (drop G n).comp (ins G 0) = .id _ by ext; simp [drop, ins], id_res]
private theorem shift (n : ℕ) (i : Fin (n+1)) (x : B (P G (n+1))) : res (ins G i.succ.castSucc) (res (drop G (n+1)) x) = res (drop G n) (res (ins G i.castSucc) x) := by
  rw [comp_res, comp_res, show (drop G (n+1)).comp (ins G i.succ.castSucc) = (ins G i.castSucc).comp (drop G n) by
    ext a j; simp [drop, ins]; nth_rw 1 [← Fin.cons_self_tail a]; rw [Fin.insertNth_succ_cons, Fin.cons_succ]; rfl]
end OMA.S_mo_202628

theorem OMA.solution : type_of% @OMA.S_mo_202628.main := by
  intro G _ _
  refine ⟨fun x => ⟨_, by simpa [d] using first G 0 x⟩, fun n x hx => ⟨res (drop G (n+1)) x, ?_⟩⟩
  unfold d
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.castSucc_zero, first, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, shift, Finset.sum_neg_distrib]
  have h := congrArg (res (drop G n)) hx
  simp only [d, map_sum, map_zsmul, map_zero] at h
  rw [h, neg_zero, add_zero]
