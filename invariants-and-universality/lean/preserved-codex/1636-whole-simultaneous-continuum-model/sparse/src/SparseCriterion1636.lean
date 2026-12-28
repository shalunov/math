import SparseCover1636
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

variable {Q' : Presentation V I} {R' : Presentation V Y}

def Supported (o : V.obj) (α : V.obj → V.obj) (c : Cover Q' Z A) :=
  ∀ t, V.mem t Z → ∀ i, V.mem i I → V.ev (α t) i ≠ o → Hits c t i

namespace Layout
variable (m' : Layout Q' P' o R')
include m'

theorem support (a : Family V Z A) (h : R'.Plot Z A α) :
    ∃ c : Cover Q' Z A, Supported o α c := by
  obtain ⟨_,_,⟨q⟩⟩ := (m'.criterion a).mp h
  obtain ⟨c,k⟩ := template q a
  refine ⟨c,?_⟩
  intro t u i v n
  have b := k _ u _ ((graph_pair (f:=α t) v (ev_mem (m'.map h u) v)).mpr ⟨n,rfl⟩)
  rwa [π₀_pair] at b

theorem from_cover (a : Family V Z A) (d : InternalFn V α)
    (r : ∀ t, V.mem t Z → V.mem (α t) Y) (c : Cover Q' Z A) (s : Supported o α c)
    (m : ∀ β, Q'.Plot Z A β → P'.Plot Z A (fun t => V.ev (α t) (β t))) :
    R'.Plot Z A α := by
  have k (j) := m _ (c.plot j)
  refine (m'.criterion a).mpr ⟨d,r,⟨⟨_,c.small,fun t => graphD _ _ _ _ (d t),
    fun j t => V.ev (α t) (c.val j t) ≠ o,
    fun j t => V.ordered (c.val j t) (V.ev (α t) (c.val j t)),
    fun j t => (DP.eq ((d t).ev (c.df j t)) (DF.const _ o)).neg,
    fun j t => (c.df j t).ordered ((d t).ev (c.df j t)),
    fun j _ => a.negate (P'.equal_plot a (k j) (P'.const a m'.default)),
    fun j _ => ordered _ _ a (c.plot j) (k j),?_⟩⟩⟩
  intro t h p
  constructor
  · intro b
    obtain ⟨i,x,u,v,rfl⟩ := (cross_spec _ _ _ _).mp (graph_iff.mp b).1
    obtain ⟨n,l⟩ := (graph_pair u v).mp b
    obtain ⟨j,y,e⟩ := s _ h i u (l.symm ▸ n)
    exact ⟨_,y,by rw [e,l];exact n,by rw [e,l]⟩
  rintro ⟨j,_,n,rfl⟩
  exact (graph_pair ((c.plot j).2.1 _ h) ((k j).2.1 _ h)).mpr ⟨n,rfl⟩
end Layout
end Sparse
end Interval
end IU1636.Relative
