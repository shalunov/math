import BalanceLifts1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

namespace Guest
variable {s : Letters G} (u' : Guest s K E A X Y f I μ)

include u' in
theorem table (t : V.mem k K) :
    ∃ M, Represents V Y M (law V f I μ k) :=
  tabulate (binary (descDF u'.image.df f I) k) (u'.image.stable _ t)

include u' in
theorem present (a : V.mem k K) (b : V.mem l K)
    (add : ∀ x y : Point G, μ k x.v y.v = (x*y).v)
    (neg : ∀ x y : Point G, μ l x.v y.v = (x⁻¹).v) :
    ∃ P J, Conjugation.GroupOn V.toSets Y P (base G f) J ∧
      Represents V Y P (law V f I μ k) ∧
      ∀ x y, V.mem x Y → V.mem y Y → V.app J x = law V f I μ l x y := by
  obtain ⟨P,p⟩ := u'.table a
  have d : Binary V (law V f I μ l) := binary (descDF u'.image.df f I) l
  obtain ⟨J,j,r⟩ := V.func Y Y (fun x => law V f I μ l x x) (d (DF.input V) (DF.input V))
    (fun _ h => u'.image.stable _ b h h)
  have e (x y) (h : V.mem x Y) (t : V.mem y Y) : V.app J x = law V f I μ l x y := by
    rw [←ev_map j h,r _ h]
    obtain ⟨_,c⟩ := u'.lift h
    obtain ⟨_,m⟩ := u'.lift t
    exact (c.op c b (w:=fun x _ => x⁻¹) neg).eq (c.op m b (w:=fun x _ => x⁻¹) neg) (fun _ => rfl)
  have g : Assoc V Y (law V f I μ k) := by
    intro x y z h i t
    obtain ⟨_,u⟩ := u'.lift h
    obtain ⟨_,v⟩ := u'.lift i
    obtain ⟨_,w⟩ := u'.lift t
    exact ((u.op v a (w:=(· * ·)) add).op w a (w:=(· * ·)) add).eq
      (u.op (v.op w a (w:=(· * ·)) add) a (w:=(· * ·)) add) (fun _ => mul_assoc ..)
  have o := u'.zero
  refine ⟨P,J,⟨p.table,j,o.mem,((p.semi ⟨_,o.mem⟩).mpr g).2.2,?_,?_⟩,p,e⟩
  · intro x h
    obtain ⟨_,v⟩ := u'.lift h
    rw [p.same o.mem h,p.same h o.mem]
    exact ⟨(o.op v a (w:=(· * ·)) add).eq v (fun _ => one_mul _),
      (v.op o a (w:=(· * ·)) add).eq v (fun _ => mul_one _)⟩
  intro x h
  obtain ⟨_,v⟩ := u'.lift h
  have i := v.op v b (w:=fun x _ => x⁻¹) neg
  rw [e _ _ h h,p.same i.mem h,p.same h i.mem]
  exact ⟨(i.op v a (w:=(· * ·)) add).eq o (fun _ => inv_mul_cancel _),
      (v.op i a (w:=(· * ·)) add).eq o (fun _ => mul_inv_cancel _)⟩

theorem book (v : Guest s V.two E A X Y f I (Conjugation.operation G)) :
    ∃ P J, Conjugation.Book V.toSets Y P (base G f) J E ∧
      Represents V Y P (law V f I (Conjugation.operation G) V.empty) := by
  have a := (two_tags V).1
  have b := (two_tags V).2.1
  obtain ⟨P,J,t,p,j⟩ := v.present a b (fun x y => Conjugation.productAt G x.mem y.mem)
    (fun x _ => Conjugation.inverseAt G x.mem _)
  obtain ⟨H,c⟩ := make_chart (descDF v.image.df f I) v.image.stable
  exact ⟨_,_,⟨t,H,c.chart,fun x y u w => ⟨(c.atSlot a u w).trans (p.same u w).symm,
    (c.atSlot b u w).trans (j x y u w).symm⟩,
    (equations (fun _ l _ _ a b => c.atSlot l a b)).mpr v.satisfies⟩,p⟩

end Guest
end Balance
end Interval
end IU1636.Relative
