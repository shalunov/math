import MartinLR.Grid.Ending
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 390000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes RR.Internal.Cubical MartinLR.Hyp
variable {o d' : Fn M} {K Z : Real M} {O : Ops M} {β : N M}
namespace Ops

theorem stays (q : O.Effective o) (x n : N M) :
    O.run (done x 0) n = done x 0 := by
  apply D.ind (r:=fun k => O.run (done x 0) k = done x 0) _ (start q _) _ n
  · exact (runD q (Num.const _) (Num.norm (V.root M))).eq (Num.const _)
  intro i ih
  have h : lo (0:N M) ≠ 1 := fun t => nlt (show 1 ≤ (0:N M) by rw [←t];exact lo_le _) one_pos
  rw [more q,ih,done_eq,pop,ite_eq_right h]

theorem unique (q : O.Effective o) (a : O.Reaches x (done y 0)) (b : O.Reaches x (done z 0)) :
    y = z := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,w⟩ := b
  have e : done y 0 = done z 0 := by
    calc
      done y 0 = O.run x (i+j) := by rw [follow q,u,stays q]
      _ = O.run x (j+i) := by rw [←plus_eq,comm];rfl
      _ = done z 0 := by rw [follow q,w,stays q]
  exact (cp_inj (cp_inj e).2).1

theorem end_calls (h : Full K) (q : O.Effective o) (v : O.Correct K)
    (g' : O.gate = Walk.gate Z) (d : O.reserve = reserveOp K)
    (leaf' : O.leaf = Walk.leaf f g) (β : N M) : O.EndsCalls Z β := by
  apply Cut.induction h (endD q Z)
  intro b ih a e x t
  let C := cp b a
  let u := O.dispatch (key C x)
  have ans : Cut.Answer K b (lo (ledger x)) (ledger x) u := by
    have z := get v C x
    rw [show cutOf C = b from lo_cp _ _] at z
    exact z
  have s : ∃ y, O.Reaches (O.enter C x t) (done y t) ∧ Ends Z (recent y) := by
    unfold enter
    dsimp only
    split
    · rw [leaf']
      exact ⟨_,⟨0,start q _⟩,by rw [recent_leaf];exact e⟩
    next l =>
      split
      · have end_child : Ends Z (child C (lo x) u) := by
          simp only [Ends,child,addr,dep,node,lo_cp,hi_cp]
          exact e
        have y : cp (S (hi (pred u))) (hi (child C (lo x) u)) = child C (lo x) u := by
          simp only [child,node,hi_cp]
        obtain ⟨z,r,w⟩ := ih _ (Cut.smaller ans l) (hi (child C (lo x) u))
          (by rw [y];exact end_child) (advance x) t
        rw [y] at r
        exact ⟨z,r,w⟩
      next p =>
        have lim : Cut.Limit K b := by
          rcases ans with ⟨_,z⟩|⟨j,_,z⟩|a
          · exact False.elim (l z)
          · exact False.elim (p (show lo (pred u) = 0 by rw [z,pred_s,lo_cp]))
          exact a.1
        have y : cutOf C = b := lo_cp _ _
        exact end_limit q h v (c:=C) (by rw [y];exact lim) g' d _ _ _ e
          (by rw [y];exact ih)
  obtain ⟨y,r,z⟩ := s
  exact ⟨_,chain q (one q (visit_eq O C x t)) r,z⟩
end Ops

theorem final_leaf (h : Full K) (q : (machine K Z d' (leaf f g)).Effective o)
    (v : (machine K Z d' (leaf f g)).Correct K)
    (e : Ends Z c)
    (a : (machine K Z d' (leaf f g)).Reaches (visit c x 0) (done y 0)) :
    Ends Z (recent y) := by
  have t := Ops.end_calls h q v (Z:=Z) (f:=f) (g:=g) rfl rfl rfl (lo c) (hi c)
  rw [full_pair] at t
  obtain ⟨z,w,l⟩ := t e x 0
  rw [Ops.unique q a w]
  exact l
end Schedule.Walk

end MartinLR.Grid
