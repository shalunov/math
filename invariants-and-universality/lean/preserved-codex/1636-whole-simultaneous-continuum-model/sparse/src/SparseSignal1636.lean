import SparseBound1636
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

namespace Listing
variable (q' : Listing P' Z A α)
include q'

theorem signal (a : Family V Z A) (s : Subsets V P'.K F) :
    Signal V Z A (domain P' (Base V F)) (fun t => code P' (Base V F) (α t)) := by
  have u : Signal V Z A (Base V F) (fun t => flags P' (Base V F) (α t)) := by
    intro i h
    have v := q'.occurs (ψ:=fun t y => unique P' (α t) i y) a
      (fun t y => uniqueD _ (q'.source t) (DF.const _ _) y)
      (fun _ g => q'.unique_hit s h a g)
    refine v.congr ?_
    intro t _
    rw [flags_iff P' h,present]
    exact exists_congr fun _ => ⟨And.right,fun j => ⟨j.1,j⟩⟩
  have v : Signal V Z A (cross V (Base V F) P'.K) (fun t => data P' (Base V F) (α t)) := by
    intro b m
    obtain ⟨i,k,h,p,rfl⟩ := (cross_spec V _ _ _).mp m
    have w := q'.occurs (ψ:=fun t y => unique P' (α t) i y ∧ V.mem k (P'.put y)) a
      (fun t y => (uniqueD _ (q'.source t) (DF.const _ _) y).both
        (DP.mem (DF.const _ _) (P'.encode y)))
      (fun _ g => a.both (q'.unique_hit s h a g) (g.2.2 k p))
    refine w.congr ?_
    intro t _
    change _ ↔ V.atPair (data P' (Base V F) (α t)) i k
    rw [data_iff P' h p,bit]
    exact exists_congr fun _ => ⟨And.right,fun j => ⟨j.1.1,j⟩⟩
  exact merge_signal a u v (fun _ _ => flags_mem _ _ _) (fun _ _ => data_mem _ _ _)

def lift (u : InternalFn V β) (e : ∀ t, V.mem t Z → α t = β t) :
    Listing P' Z A β :=
  ⟨q'.I,q'.small,u,q'.flag,q'.val,q'.test,q'.df,q'.active,q'.item,fun _ h _ => by
    rw [←e _ h];exact q'.iff _ h _⟩

end Listing
end Sparse
end Interval
end IU1636.Relative
