import IU881Obstacle
/-! Exact status for §8.8.1. No proof of the nonexistence of
failureCode, and no claim to the printed theorem. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


theorem loss_from_single (bad : failsSlice M) : lostRow M := by
  obtain ⟨p,K,h,v,d⟩ := bad
  let I := (S (0 : N M)).v
  let a := singletonList p
  let f := fun w => read M K (read M w (0 : N M).v)
  have t : V (base M) f := (V.const _).rd ((V.root _).rd (V.const _))
  let H := graphOn M (vectors M I) f
  have u (z : Real M) : value M I a H z = obs K p (row M z 0) := by
    unfold value H obs
    rw [rd_graph t (vector_in _ _ _)]
    unfold f a I; rw [singleton_read]
  refine ⟨I,a,H,singleton_ok p,maps_graph t (fun _ e =>
    h.2 _ (((mem_vectors _ _).mp e).2 _ (next (0 : N M)))),fun q w => ?_,fun i e g => ?_⟩
  · apply v q
    apply row_test 0
    apply w.mono
    intro z a'
    exact (u z).symm.trans a'
  obtain rfl := only_index (M:=M) e
  have b : Fair M (fun y => below M (degree (join p y)) (obs K p y)) := by
    apply row_test 0
    apply g.mono; intro z r
    rw [← u]
    unfold value a I
    rwa [singleton_read] at r
  exact proper M ((b.inter d).mono fun _ r => r.2 r.1)

theorem exact_row_obligation (ad : AD M) : lostRow M ↔ failureCode M :=
  (Iff.intro (lost_to_slice ad) loss_from_single).trans (code_equiv ad)

theorem printed_obligation (M : Model.{u}) (h : ¬ Printed M) :
    AD M ∧ failureCode M := by
  obtain ⟨ad,t⟩ := slice_required M h
  exact ⟨ad,(code_equiv ad).mp t⟩

end IU881.Freeze
