import MartinLR.Grid.Branch
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 470000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Flow
variable {L : Flow C}

theorem leave (C : Course M) (z : ¬live C.Z (dep c) (addr c) (block c i) j) (x t) :
    C.O.Reaches (process (frame c i j) x t) (done x t) := by
  apply Ops.one C.run
  rw [Ops.process_eq,Ops.splitAt,ite_eq_right]
  exact fun v => z ((active _ _ _ _).mp v)

theorem limit (d : Deep C.K L.p L.r L.h c) (l : Cut.Limit C.K (cutOf c))
    (ih : ∀ j, Cut.below C.K (cutOf c) j → L.Calls (S j))
    (a : addr c ≤ rank C.Z (dep c)) (v : L.Current c i 0 x t) :
    L.Solved c (process (frame c i 0) x t) t := by
  let b := block c i
  rcases a with z|z
  · let n := stop C.Z (dep c) (addr c) b
    obtain ⟨g,w,p,o⟩ := Schedule.terminal (Z:=C.Z) (d:=dep c) (a:=addr c) z.symm b
    obtain ⟨y,r,v'⟩ := through (n:=n) d l ih v (fun j t =>
      ⟨IU823FO.trans t g,Sle.mp (p j t)⟩)
    obtain ⟨q,b',_,u⟩ := branch d l ih ⟨g,.inl w⟩ v'
    exact ⟨q,Ops.chain C.run r (Ops.chain C.run b' (leave C (o _ (next _)) _ _)),
      fun h => False.elim (ne_of_lt h z),fun _ => u w⟩
  obtain ⟨y,r,v'⟩ := through (n:=pow b) d l ih v (fun j e =>
    ⟨e,Sle.mp (Schedule.complete z b _ e).2⟩)
  have no : ¬live C.Z (dep c) (addr c) (block c i) (pow b) := fun u => ir _ u.1
  refine ⟨y,Ops.chain C.run r (leave C no _ _),fun _ => ?_,fun e => False.elim (ne_of_lt z e)⟩
  have no' : ¬(1 = (1:N M) ∧ Walk.index (frame c i (pow b)) < pow (Walk.bits (frame c i (pow b)))) := by
    simp only [Walk.index,Walk.bits,frame,lo_cp,hi_cp,b,block]
    exact fun h => ir _ h.2
  unfold Current Course.resumePos cell at v'
  rw [resumeAt,ite_eq_right no',bound_end] at v'
  exact L.forward (scaled (dep c) (S (addr c)) b).2 (unchanged _) v'

theorem solve (L : Flow C) (β) : L.Calls β := by
  apply Cut.induction C.order L.callsD
  intro b ih a x t c d l v
  let u := C.δ (Walk.key c x)
  have ans : Cut.Answer C.K b (lo (ledger x)) (ledger x) u := by
    have q := C.impl.dispatch.get c x
    rw [show cutOf c = b from lo_cp _ _] at q
    exact q
  apply prepend (Ops.one C.run (Ops.visit_eq _ _ _ _))
  change L.prior (dep c) (addr c) x (C.P.go (visit c x t)) at v
  have ee : cutOf c = b := lo_cp _ _
  change Deep C.K L.p L.r L.h c at d
  change addr c ≤ rank C.Z (dep c) at l
  change L.Solved c (if u = 0 then done (leaf C.f C.g (cp c x)) t
      else if lo (pred u) = 0 then visit (Walk.child c (lo x) u) (Walk.advance x) t
      else process (frame c (lo x) 0) (Walk.advance x) t) t
  split
  next z =>
    have end' : cutOf c = S 0 := by
      rw [ee]
      rcases ans with q|⟨_,_,p⟩|⟨_,_,_,_,_,_,p⟩
      · exact q.1
      · exact False.elim (sn _ (p.symm.trans z))
      exact False.elim (sn _ (p.symm.trans z))
    rw [C.haltVisit z] at v
    exact ⟨_,⟨0,Ops.start C.run _⟩,L.record _ _ _ d.1 (d.leaf C.order end') l v⟩
  next z =>
    have g := ih _ (Cut.smaller ans z)
    have sm := C.impl.next.step C.goStep (visitTick _ _ _ c x t)
    rw [descend,ite_eq_right z] at sm
    rw [sm] at v
    split
    next pred' =>
      have last : Cut.Last C.K (cutOf c) (hi (pred u)) := by
        rw [ee]
        rcases ans with q|⟨_,m,p⟩|⟨_,_,_,_,_,_,p⟩
        · exact False.elim (z q.2)
        · rw [p,pred_s,hi_cp];exact m
        rw [p,pred_s,lo_cp] at pred'
        exact False.elim (sn _ pred')
      rw [ite_eq_left pred'] at v
      let y := Walk.child c (lo x) u
      have childIH := g (hi y) (Walk.advance x) t
      rw [show cp (S (hi (pred u))) (hi y) = y by simp only [y,Walk.child,Walk.node,hi_cp]] at childIH
      have eq : dep y = dep c ∧ addr y = addr c := by
        simp only [y,Walk.child,Walk.node,dep,addr,hi_cp,lo_cp,and_self]
      have s := childIH (d.child C.order last _) (by rw [eq.1,eq.2];exact l)
        (by rw [eq.1,eq.2];exact L.forward (earlier_eq _ _) (advancing x) v)
      obtain ⟨w,r,o⟩ := s
      unfold Outcome at o
      rw [eq.1,eq.2] at o
      exact ⟨w,r,o⟩
    next lim' =>
      have lim : Cut.Limit C.K (cutOf c) := by
        rw [ee]
        rcases ans with q|⟨_,_,p⟩|q
        · exact False.elim (z q.2)
        · rw [p,pred_s,lo_cp] at lim';exact False.elim (lim' rfl)
        exact q.1
      rw [ite_eq_right lim'] at v
      apply limit d lim (by rw [ee];exact ih) l
      have l' : 1 = (1:N M) ∧ Walk.index (frame c (lo x) 0) < pow (Walk.bits (frame c (lo x) 0)) :=
        ⟨rfl,by rw [Walk.index,frame,hi_cp,hi_cp];exact pow_pos _⟩
      rw [Current,Course.resumePos,resumeAt,ite_eq_left l',cell,bound_start]
      exact L.forward (scaled _ _ _).1 (advancing x) v
end Flow
end Schedule.Replay
end MartinLR.Grid
