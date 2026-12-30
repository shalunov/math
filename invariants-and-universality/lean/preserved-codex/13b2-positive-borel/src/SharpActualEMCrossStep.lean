import SharpActualEMCrossName
import SharpActualEMCrossPad
import SharpActualEMCrossLength
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A U W C E S D F T R B n m a b x y c d p : V.obj}

/-- Resolve a single pair of new entries without touching the body of d.
The same compiled guard is used on both sides. -/
theorem sharp_actual_em_cross_instance (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (prev : sharpEMCrossAt V G.C U W S T R B n)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega W) (row : sharpEMCrossRow V R B n a b)
    (xu : V.mem x U) (yw : V.mem y W) (name : sharpEMCrossName V U W R x y)
    (dc : V.mem d G.C) :
    sharpEMInst V U S d a x ↔ sharpEMInst V W T d b y := by
  obtain ⟨φ,_,_,_,_,_,_,_,_,pi,pj,pk,pl,nx,ny⟩ := name
  obtain ⟨m,mw,read⟩ := sharp_actual_em_instance_prefix G dc
  obtain ⟨e,h,em,hm,eh,ae,bh,t,tw,et,ht⟩ :=
    sharp_actual_em_cross_pad mw am bm row pi pj pk pl
  have addr (j) : V.mem (sharpEMCrossAddr V t j) V.omega := by
    cases j with
    | zero => exact V.laws.infinity.1.1
    | succ j => exact V.laws.infinity.1.2 _ (tw j)
  obtain ⟨p,pc,guard⟩ := sharp_actual_em_formula_guard G dc φ _ addr
  have left := (guard _ _ _ _ _ _ f em).trans (sharp_actual_em_cross_guard nx tw em et xu S d)
  have right := (guard _ _ _ _ _ _ g hm).trans (sharp_actual_em_cross_guard ny tw hm ht yw T d)
  exact (read _ _ _ _ _ _ _ f am em ae _ xu).trans
    (left.symm.trans ((prev _ _ em hm eh _ pc).trans
      (right.trans (read _ _ _ _ _ _ _ g bm hm bh _ yw).symm)))

theorem sharp_actual_em_cross_step (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (names : ∀ x y, V.mem x U → V.mem y W → V.atPair B x y → sharpEMCrossName V U W R x y)
    (nw : V.mem n V.omega) (prev : sharpEMCrossAt V G.C U W S T R B n) :
    sharpEMCrossAt V G.C U W S T R B (V.succ n) := by
  intro a b am bm row d dc
  obtain ⟨r,rm,pa⟩ := sharp_actual_em_assignment_tail am
  obtain ⟨s,sm,pb⟩ := sharp_actual_em_assignment_tail bm
  have tail := sharp_actual_em_cross_tail nw am bm rm sm pa pb row
  have xu := (am.2 _ V.laws.infinity.1.1).1
  have yw := (bm.2 _ V.laws.infinity.1.1).1
  have name := (row _ V.laws.infinity.1.1).elim
    (sharp_actual_em_cross_slot xu yw) (fun e => names _ _ xu yw e.2)
  have eq := sharp_actual_em_cross_instance G f g prev rm sm tail xu yw name dc
  constructor
  · intro yes
    obtain ⟨z,zm,pz,sat⟩ := eq.mp ⟨_,am,pa,yes⟩
    exact sharp_assignment_push_unique sm zm bm pz pb ▸ sat
  · intro yes
    obtain ⟨z,zm,pz,sat⟩ := eq.mpr ⟨_,bm,pb,yes⟩
    exact sharp_assignment_push_unique rm zm am pz pa ▸ sat

end IU13B2.Dyadic.InternalTree.Loom
