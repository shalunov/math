import SparseCriterion1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}

def Short (C : Cube G I) (x : Point C.H) :=
  FiniteSet V (support V I G.id x.v)

theorem supported_iff (C : Cube G I) (x : Point C.H) (a : V.mem i I) :
    V.mem i (support V I G.id x.v) ↔ C.get x i ≠ 1 := by
  rw [support_iff,and_iff_right a,←point_v (C.map x) a]
  exact not_congr ⟨fun e => Point.ext e,congrArg Point.v⟩

theorem sub (C : Cube G I) : Cyclic.Group (Short C) := by
  refine ⟨fun x => DP.finite (supportD _ _ _ x.val),?_,?_,?_⟩
  · apply finite_sub _ (finite_empty V)
    intro i h
    exact (((supported_iff _ _ (support_iff.mp h).1).mp h) (C.one (support_iff.mp h).1)).elim
  · intro x y a b
    apply finite_sub _ (finite_union a b)
    intro i h
    have v := (support_iff.mp h).1
    apply (join_iff _ _ _ _).mpr
    rw [supported_iff C x v,supported_iff C y v]
    by_contra! e
    exact ((supported_iff _ _ v).mp h) (by rw [C.times v,e.1,e.2,one_mul])
  intro x a
  apply finite_sub _ a
  intro i h
  have v := (support_iff.mp h).1
  exact (supported_iff _ _ v).mpr fun e =>
    ((supported_iff _ _ v).mp h) (by rw [C.inverse v,e,inv_one])

structure Sum (G : GroupCode V) (I : V.obj) where
  H : GroupCode V
  abelian : Abelian H
  carrier : ∀ x, V.mem x H.carrier ↔ SparseMap V I G.carrier G.id x
  product : ∀ x y : Point H, ∀ i, V.mem i I →
    point G (x*y).v i = point G x.v i * point G y.v i

theorem direct_sum (a : Abelian G) (I : V.obj) : Nonempty (Sum G I) := by
  obtain ⟨C⟩ := cube a I
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (sub C)
  refine ⟨⟨H,?_,?_,?_⟩⟩
  · intro x y
    apply r.inj
    rw [r.times,r.times,C.swap]
  · intro x
    constructor
    · intro h
      let y : Point C.H := ⟨x,r.sub _ h⟩
      exact ⟨C.map y,(r.image y).mp h⟩
    exact fun w => (r.image ⟨_,(C.carrier _).mpr w.1⟩).mpr w.2
  intro x y i h
  rw [←r.inc,←r.inc x,←r.inc y,r.times]
  exact C.times h _ _
end Sparse
end Interval
end IU1636.Relative
