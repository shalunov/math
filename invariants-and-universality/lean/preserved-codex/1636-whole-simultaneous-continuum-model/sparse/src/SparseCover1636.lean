import SparseLayout1636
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

structure Cover (Q : Presentation V I) (Z A : V.obj) where
  J : V.obj
  small : V.AtMost J V.omega
  val : V.obj → V.obj → V.obj
  df : Binary V val
  plot : ∀ j, Q.Plot Z A (val j)

def Hits (c : Cover Q' Z A) (t i) := ∃ j, V.mem j c.J ∧ c.val j t = i

theorem empty_power (V : ZFCModel.{0}) (K : V.obj) : V.mem V.empty (V.power K) :=
  (V.laws.power_spec _ _).mpr fun _ h => (V.laws.empty_spec _ h).elim

theorem template (q' : Listing (pair Q' P') Z A α) (a : Family V Z A) :
    ∃ c : Cover Q' Z A, ∀ t, V.mem t Z → ∀ p, V.mem p (α t) → Hits c t (π₀ V p) := by
  let x := Q'.read V.empty
  have b := Q'.typed _ (empty_power V _)
  let v (j t) := if V.mem j q'.I then π₀ V (q'.val j t) else x
  have d : Binary V v := fun i t => branch (DP.mem i.up (DF.const _ _))
    (fieldDF V false (q'.df i t)) (DF.const _ _)
  have k (j) : Q'.Plot Z A (v j) := by
    by_cases g : V.mem j q'.I
    · simpa only [v,ite_eq_left g] using fst _ _ a (q'.item _ g)
    simpa only [v,ite_eq_right g,x] using Q'.const a b
  refine ⟨⟨_,q'.small,v,d,k⟩,?_⟩
  intro t h p l
  obtain ⟨i,j,_,rfl⟩ := (q'.iff _ h _).mp l
  exact ⟨_,j,show v i t = _ from ite_eq_left j⟩

namespace Cover
variable (c e : Cover Q' Z A)

def both : Cover Q' Z A where
  J := axes V c.J e.J
  small := product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _)
    (join_bound (omegaInf V) c.small e.small)
  val p t := if π₀ V p = V.empty then c.val (π₁ V p) t else e.val (π₁ V p) t
  df := fun p t => branch (DP.eq (fieldDF V false p.up) (DF.const _ _))
    (c.df (fieldDF V true p) t) (e.df (fieldDF V true p) t)
  plot := by
    intro p
    by_cases u : π₀ V p = V.empty
    · simpa only [ite_eq_left u] using c.plot (π₁ V p)
    simpa only [ite_eq_right u] using e.plot (π₁ V p)

theorem hits (h : Hits c t i ∨ Hits e t i) : Hits (c.both e) t i := by
  rcases h with ⟨j,b,u⟩|⟨j,b,u⟩
  · exact ⟨_,pair_mem (bit_zero V) (inc_left _ _ _ _ b),by simp only [both,π₀_pair,π₁_pair,ite_true,u]⟩
  exact ⟨_,pair_mem (bit_one V) (inc_right _ _ _ _ b),
    by simp only [both,π₀_pair,π₁_pair,ite_eq_right (Equations.tags_ne V).symm,u]⟩
end Cover
end Sparse
end Interval
end IU1636.Relative
