import RecordsCoding1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Records
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}
open Stitch
variable {D' : GroupCode V} {m' : SortKind} {s' : Cosets.Layer G}
open Expansion

variable {c' : Character s'.K D'} (u' : Coding s' c' X)

structure Displays (m : SortKind) (r : V.obj) : Prop where
  domain : Xs V r = X
  zero : O V r = u'.val 1
  add : ∀ x y, plus V m r (u'.val x) (u'.val y) = u'.val (x*y)
  neg : ∀ x y, eval V r (invTag V m) (u'.val x) (u'.val y) = u'.val x⁻¹
  mul : ∀ x y, br V m r (u'.val x) (u'.val y) = u'.val (s'.br x y)

theorem diff (V : ZFCModel.{0}) (m : SortKind) :
    invTag V m ≠ prodTag V m ∧ brTag V m ≠ prodTag V m ∧ brTag V m ≠ invTag V m := by
  have h := (two_tags V).2.2
  have p : V.two ≠ V.one := fun e => IU16410.not_self V V.one (e ▸ (two_tags V).2.1)
  have z : V.two ≠ V.empty := nonempty_set (two_tags V).1
  cases m
  · exact ⟨h.symm,z,p⟩
  exact ⟨p,h,z.symm⟩

theorem Coding.table (m : SortKind) :
    ∃ r, V.mem r (pool D') ∧ Displays u' m r := by
  let μ (k x y) :=
    if k = prodTag V m then u'.val (u'.get x * u'.get y)
    else if k = invTag V m then u'.val (u'.get x)⁻¹
    else u'.val (s'.br (u'.get x) (u'.get y))
  have d : Equations.Ternary V μ := by
    intro _ _ _ _ _ a b c
    unfold μ
    apply branch
    · exact DP.eq a.up (DF.const _ _)
    · exact u'.df ((u'.read b).mul (u'.read c))
    apply branch
    · exact DP.eq a.up (DF.const _ _)
    · exact u'.df (u'.read b).inv
    exact u'.df (s'.df (u'.read b) (u'.read c))
  have cl : Equations.Closed V (num V) X μ := by
    intro _ _ _ _ _ _
    unfold μ
    split
    · exact u'.mem _
    split <;> exact u'.mem _
  obtain ⟨T,h⟩ := make_chart d cl
  have w (l) (i : V.mem l (num V)) (x y) :
      act V T l (u'.val x) (u'.val y) = μ l (u'.val x) (u'.val y) :=
    ((displays h.chart).atSlot i (u'.mem _) (u'.mem _)).symm.trans (h.atSlot i (u'.mem _) (u'.mem _))
  obtain ⟨a,b,c⟩ := tags V m
  obtain ⟨p,q,r⟩ := diff V m
  refine ⟨_,in_pool u'.sub (u'.mem 1) h.chart,?_⟩
  constructor
  · simp only [Xs,mark,π₀_pair]
  · simp only [O,mark,π₀_pair,π₁_pair]
  · intro x y
    simp only [plus,eval,tab,mark,π₁_pair,w _ a,μ,ite_true,u'.back]
  · intro x y
    simp only [eval,tab,mark,π₁_pair,w _ b,μ,ite_eq_right p,ite_true,u'.back]
  intro x y
  simp only [br,eval,tab,mark,π₁_pair,w _ c,μ,ite_eq_right q,ite_eq_right r,u'.back]
end Records
end Interval
end IU1636.Relative
