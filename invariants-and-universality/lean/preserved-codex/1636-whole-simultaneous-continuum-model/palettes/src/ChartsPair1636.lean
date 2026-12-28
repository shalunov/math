import ChartsSplit1636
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

variable (P' : Presentation V X) (Q' : Presentation V Y)

def pair : Presentation V (cross V X Y) where
  K := axes V P'.K Q'.K
  put x := merge V P'.K Q'.K (P'.put (π₀ V x)) (Q'.put (π₁ V x))
  read r := V.ordered (P'.read (column V P'.K V.empty r)) (Q'.read (column V Q'.K V.one r))
  low := product_low (cross_spec V _ _) (omegaInf V) (V.refl_bound _)
    (join_bound (omegaInf V) P'.low Q'.low)
  encode := fun a => mergeDF _ _ _ (P'.encode (fieldDF V false a)) (Q'.encode (fieldDF V true a))
  decode := fun a => (P'.decode (columnDF _ _ (DF.const _ _) a)).ordered
    (Q'.decode (columnDF _ _ (DF.const _ _) a))
  codes := fun _ _ => merge_mem _ _ _ _ _
  typed := fun _ _ => pair_mem (P'.typed _ (column_mem _ _ _ _)) (Q'.typed _ (column_mem _ _ _ _))
  left := by
    intro t h
    obtain ⟨x,y,a,b,rfl⟩ := (cross_spec V _ _ _).mp h
    simp only [π₀_pair,π₁_pair,merge_left _ _ (P'.codes _ a),merge_right _ _ (Q'.codes _ b),
      P'.left _ a,Q'.left _ b]
  norm := by
    intro Z A α a d _ h
    have u := columns P' (inc_left _ _ _) (bit_zero V) a d h
    have v := columns Q' (inc_right _ _ _) (bit_one V) a d h
    simp only [π₀_pair,π₁_pair]
    exact merge_signal a u.2.2 v.2.2 (fun _ w => P'.codes _ (u.2.1 _ w))
      (fun _ w => Q'.codes _ (v.2.1 _ w))

theorem ordered (a : Family V Z A) (x : P'.Plot Z A α) (y : Q'.Plot Z A β) :
    (pair P' Q').Plot Z A (fun z => V.ordered (α z) (β z)) := by
  refine ⟨fun h => (x.1 h).ordered (y.1 h),fun _ h => pair_mem (x.2.1 _ h) (y.2.1 _ h),?_⟩
  simp only [pair,π₀_pair,π₁_pair]
  exact merge_signal a x.2.2 y.2.2 (fun _ w => P'.codes _ (x.2.1 _ w))
    (fun _ w => Q'.codes _ (y.2.1 _ w))

theorem fst (a : Family V Z A) (z : (pair P' Q').Plot Z A α) :
    P'.Plot Z A (fun t => π₀ V (α t)) := by
  have u := columns P' (inc_left _ _ _) (bit_zero V) a
    (α:=fun t => (pair P' Q').put (α t)) (fun t => (pair P' Q').encode (z.1 t)) z.2.2
  apply plot_congr (β:=fun t => π₀ V (α t)) _ u (fun t => fieldDF V false (z.1 t))
  intro t h
  obtain ⟨x,y,b,c,e⟩ := (cross_spec V _ _ _).mp (z.2.1 _ h)
  simp only [e,pair,π₀_pair,π₁_pair,merge_left _ _ (P'.codes _ b),P'.left _ b]

theorem snd (a : Family V Z A) (z : (pair P' Q').Plot Z A α) :
    Q'.Plot Z A (fun t => π₁ V (α t)) := by
  have u := columns Q' (inc_right _ _ _) (bit_one V) a
    (α:=fun t => (pair P' Q').put (α t)) (fun t => (pair P' Q').encode (z.1 t)) z.2.2
  apply plot_congr (β:=fun t => π₁ V (α t)) _ u (fun t => fieldDF V true (z.1 t))
  intro t h
  obtain ⟨x,y,b,c,e⟩ := (cross_spec V _ _ _).mp (z.2.1 _ h)
  simp only [e,pair,π₀_pair,π₁_pair,merge_right _ _ (Q'.codes _ c),Q'.left _ c]
end Charts
end Interval
end IU1636.Relative
