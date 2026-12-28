import ChartsPair1636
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
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

open BorelHosts (Cantor)

abbrev Tag (V : ZFCModel.{0}) := cross V (Cantor V) (cross V (Cantor V) (Cantor V))
def tags (V : ZFCModel.{0}) := pair (cantor V) (pair (cantor V) (cantor V))

def left (V : ZFCModel.{0}) (x : V.obj) := π₀ V (π₁ V x)
def right (V : ZFCModel.{0}) (x : V.obj) := π₁ V (π₁ V x)
def eval (V : ZFCModel.{0}) (D x y : V.obj) :=
  V.ev D (V.ordered (left V x) (right V y))

structure Square (V : ZFCModel.{0}) (W D : V.obj) : Prop where
  prod : V.Product (Cantor V) (Cantor V) W
  univ : Syntax.LMSW.Square V.toSets (Cantor V) W D
  sigma : Syntax.LMSW.Sigma V.toSets (Cantor V) W D

theorem evalD (V : ZFCModel.{0}) (D : V.obj) : Binary V (eval V D) :=
  fun a b => (DF.const _ _).ev ((fieldDF _ false (fieldDF _ true a)).ordered
    (fieldDF _ true (fieldDF _ true b)))

namespace Square
variable (sq : Square V W D)
include sq

theorem value (h : V.mem x (Tag V)) (k : V.mem y (Tag V)) : V.mem (eval V D x y) (Cantor V) := by
  obtain ⟨_,t,_,b,rfl⟩ := (cross_spec V _ _ _).mp h
  obtain ⟨_,u,_,c,rfl⟩ := (cross_spec V _ _ _).mp k
  obtain ⟨_,_,l,_,rfl⟩ := (cross_spec V _ _ _).mp b
  obtain ⟨_,_,_,r,rfl⟩ := (cross_spec V _ _ _).mp c
  simp only [eval,left,right,π₀_pair,π₁_pair]
  exact ev_mem sq.univ.1 (pair_of sq.prod l r)

theorem plot (a : Family V Z A) (u : (tags V).Plot Z A α) (v : (tags V).Plot Z A β) :
    (cantor V).Plot Z A (fun z => eval V D (α z) (β z)) := by
  have l := fst _ _ a (snd _ _ a u)
  have r := snd _ _ a (snd _ _ a v)
  refine ⟨fun t => evalD _ _ (u.1 t) (v.1 t),fun _ h => sq.value (u.2.1 _ h) (v.2.1 _ h),?_⟩
  intro i h
  have e := a.bit (g₀:=fun z => left V (α z)) (g₁:=fun z => right V (β z))
    l.1 r.1 l.2.2 r.2.2 l.2.1 r.2.1 sq.sigma h
  refine e.congr ?_
  intro t k
  change _ ↔ V.mem i (eval V D (α t) (β t))
  exact iff_of_eq (congrArg (V.mem i) (ev_map sq.univ.1
    (pair_of sq.prod (l.2.1 _ k) (r.2.1 _ k))).symm)
end Square
end Charts
end Interval
end IU1636.Relative
