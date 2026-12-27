import IU4101TemporaryCoreGuard
import IU4101CanonicalRawPoint

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4102.Native Classical
noncomputable section
namespace IU4101MovedCoordinate
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 40000000
set_option maxRecDepth 14000

theorem moved_entry_actual {P : RawPlan M} {L W V x y i k l : M.obj}
    (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X)
    (move : MovedDiagram M.omega P.a L W V x y)
    (slot : IU4102.rel V i k l) :
    ∃ f g p q, IU4102.val x i f ∧ IU4102.val y i g ∧
      IU4102.val f k p ∧ IU4102.val g l q ∧ MovedCell M.omega L W V i p q := by
  obtain ⟨ia,kw,lw⟩ := per.types slot
  let rx := (P.raw _).mp hx
  let ry := (P.raw _).mp hy
  obtain ⟨f,df⟩ := IU4103.total rx.family ia
  obtain ⟨g,dg⟩ := IU4103.total ry.family ia
  obtain ⟨p,kp⟩ := IU4103.total (rx.roster df) kw
  obtain ⟨q,lq⟩ := IU4103.total (ry.roster dg) lw
  exact ⟨f,g,p,q,df,dg,kp,lq,(move.rank rx df dg).entry per.toSlotBank (rx.roster df) slot kp lq⟩

theorem bottom_test_iff {P : RawPlan M} {L W V x y i k l n m : M.obj}
    (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X)
    (move : MovedDiagram M.omega P.a L W V x y)
    (slot : IU4102.rel V i k l) (zi : IU4102.void i) :
    RawTest y i l n m ↔ RawTest x i k n m := by
  obtain ⟨f,g,p,q,df,dg,kp,lq,cell⟩ := moved_entry_actual per hx hy move slot
  have same : q = p := by
    rcases cell with z|⟨j,ji,_⟩|li
    · exact z.2
    · exact (zi j (IU4103.succMem ji)).elim
    · exact (li.1.1 zi).elim
  let rx := (P.raw _).mp hx
  let ry := (P.raw _).mp hy
  exact (rawTestDigit ry dg (ry.roster dg) lq (.inl zi)).trans
    (same.symm ▸ (rawTestDigit rx df (rx.roster df) kp (.inl zi)).symm)

theorem successor_test_iff {P : RawPlan M} {L W V x y i j k l n m q : M.obj}
    (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X)
    (move : MovedDiagram M.omega P.a L W V x y)
    (slot : IU4102.rel V i k l) (pr : IU4102.succ j i) (other : IU4102.rel V j n m) :
    RawTest y i l m q ↔ RawTest x i k n q := by
  obtain ⟨f,g,p,r,df,dg,kp,lr,cell⟩ := moved_entry_actual per hx hy move slot
  have mask : MovedMask V j p r := by
    rcases cell with zi|⟨j',pr',h⟩|li
    · exact (zi.1 j (IU4103.succMem pr)).elim
    · exact (IU4103.predEq P.H pr' pr) ▸ h
    · exact (li.1.2 ⟨j,pr⟩).elim
  let rx := (P.raw _).mp hx
  let ry := (P.raw _).mp hy
  exact (rawTestBit ry dg lr pr).trans ((per.toSlotBank.maskRead mask other).symm.trans
    (rawTestBit rx df kp pr).symm)

theorem limit_test_iff {P : RawPlan M} {L W V x y i k l n m r p c d t : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    (per : TreeAction M.omega P.a L W V)
    (hx : M.mem x P.X) (hy : M.mem y P.X)
    (move : MovedDiagram M.omega P.a L W V x y)
    (slot : IU4102.rel V i k l) (li : IU4102.lim i) (nw : M.mem n M.omega)
    (xp : IU4102.rel x i k p) (here : PhysicalLocation M.omega L W i p n r c)
    (there : IU4102.rel V r c d) (word : IU4102.rel W r t d) :
    RawTest y i l n m ↔ IU4102.val t n m := by
  obtain ⟨f,g,p',q,df,dg,kp,lq,cell⟩ := moved_entry_actual per hx hy move slot
  let rx := (P.raw _).mp hx
  let ry := (P.raw _).mp hy
  obtain ⟨f',dx,kx⟩ := xp
  have e : p' = p := IU4103.unique (rx.roster df) kp ((IU4103.unique rx.family dx df) ▸ kx)
  have path : MovedPath M.omega L W V i p q := by
    rcases cell with zi|⟨j,pr',_⟩|lp
    · exact (li.1 zi.1).elim
    · exact (li.2 ⟨j,pr'⟩).elim
    · exact e ▸ lp.2
  have mw : MovedWord M.omega L W V i p n t := by
    obtain ⟨E,re,z⟩ := word
    exact ⟨r,c,d,E,here,there,re,z⟩
  have ia := (per.types slot).1
  have digits : IU4102.val q n m ↔ IU4102.val t n m := by
    refine ⟨?_,fun h => (path.2 _ _).mpr ⟨nw,t,mw,h⟩⟩
    intro h
    obtain ⟨_,v,mv,vm⟩ := (path.2 _ _).mp h
    exact (trees.wordUnique P.H per.toSlotBank ia nw mv mw) ▸ vm
  exact (rawTestDigit ry dg (ry.roster dg) lq (.inr li)).trans digits

end IU4101MovedCoordinate
