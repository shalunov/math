import TestBalls1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Images
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {P A E F D₀ Z δ ν h i k t x y z w b a f β table : S.{u}}
  {g d : Raw.{u}} {H : Hosts V} {N : Clock O}
variable {C : ResultCode M V κ Rl} {clock : Clock (segment M ℵ₀)} {j : ℕ}

/-- All conclusions concern a single test token, chosen without an arity
or any table as input. The inner and outer radii refer to one gauge. -/
structure Window (C : ResultCode M V κ Rl) (H : Hosts V) (clock : Clock (segment M ℵ₀))
    (d : Raw.{u}) (h f E ν Z i a : S.{u}) (j : ℕ) : Prop where
  index : i ∈ segment M κ
  token : a ∈ segment M κ
  suitable : H.suitable C h d.e i a
  epsilon : rad clock 1 j ∈ V
  unit : rad clock 1 0 ∈ V
  inner : ∀ x y, pairSet x y ∈ E → small ν Z x (rad clock 1 j) → accepts f h a y
  outer : ∀ x y, pairSet x y ∈ E → accepts f h a y → small ν Z x (rad clock 1 0)

theorem selectTest (c : Frame V m) (s : MetricGuest V clock g δ Z)
    (wgt : Gauge V g δ Z ν) (q : TopEmbedding V g d E)
    (tests : cofinalTests C H J L Y f) (hh : h ∈ J)
    (entry : Normalize.Entry V (segment M κ) L Y h (d.indexed (segment M κ) β)) :
    ∃ i a j, Window C H clock d h f E ν Z i a j := by
  have l := entry.laws
  obtain ⟨_,_,⟨W,hw,e,t⟩,unit⟩ := outerBasic s wgt q l
  obtain ⟨i,hi,_,a,ha,good,_,_,inOp,k⟩ := tests _ hh _ entry W hw t
  obtain ⟨j,eps⟩ := innerBasic s wgt q l inOp
  have radIn (r : ℕ) : rad clock 1 r ∈ V :=
    c.pair (c.down C.omega (clock.mem 1)) (c.down C.omega (clock.mem r))
  refine ⟨i,a,j,hi,ha,good,radIn j,radIn 0,fun x y m p => ?_,fun x y m p => ?_⟩
  · exact (k y (typed q.inj.1 m).2).1 (eps x y m p)
  exact unit x y m ((l.inOpen e).mpr ((k y (typed q.inj.1 m).2).2 p))

namespace Window
variable (win : Window C H clock d h f E ν Z i a j)
include win

theorem marked (wt : Gauge V g δ Z ν) (img : pairSet x y ∈ E)
    (value : pairSet x t ∈ ν) (lt : rad clock 1 j ∈ t) : accepts f h a y :=
  win.inner x y img ((wt.value value).mpr lt)

theorem unmarked (wt : Gauge V g δ Z ν) (img : pairSet x y ∈ E)
    (value : pairSet x t ∈ ν) (ge : rad clock 1 0 ∉ t) : ¬accepts f h a y :=
  fun u => ge ((wt.value value).mp (win.outer x y img u))

theorem bit (wt : Gauge V g δ Z ν) (img : pairSet x y ∈ E)
    (value : pairSet x t ∈ ν) (yes : k ∈ b → rad clock 1 j ∈ t)
    (no : k ∉ b → rad clock 1 0 ∉ t) :
    k ∈ b ↔ accepts f h a y := by
  refine ⟨fun p => win.marked wt img value (yes p),fun p => ?_⟩
  by_contra u
  exact win.unmarked wt img value (no u) p

end Window

end IU1795.Ordinary.Images
end
