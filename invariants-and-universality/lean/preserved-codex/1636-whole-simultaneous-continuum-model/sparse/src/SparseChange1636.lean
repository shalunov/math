import SparseExact1636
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

structure Encoding (V : ZFCModel.{0}) (Y X : V.obj) (α : V.obj → V.obj) where
  unpack : V.obj → V.obj
  df : InternalFn V α
  reverse : InternalFn V unpack
  maps : ∀ x, V.mem x Y → V.mem (α x) X
  returns : ∀ x, V.mem x X → V.mem (unpack x) Y
  left : ∀ x, V.mem x Y → unpack (α x) = x
  right : ∀ x, V.mem x X → α (unpack x) = x

theorem encoding (m : InternalFn V α) (a : ∀ x, V.mem x Y → V.mem (α x) X)
    (b : ∀ x y, V.mem x Y → V.mem y Y → α x = α y → x=y)
    (c : ∀ x, V.mem x X → ∃ y, V.mem y Y ∧ α y = x) :
    Nonempty (Encoding V Y X α) := by
  obtain ⟨R,r⟩ := V.defineRel X Y (fun x y => α y = x) (DP.eq (m (DF.here _)) DF.here1)
  obtain ⟨f,w,e⟩ := select r c
  have z (x) (u : V.mem x X) : α (V.ev f x) = x := by rw [ev_map w u,e _ u]
  exact ⟨⟨V.ev f,m,fun t => (DF.const _ _).ev t,a,fun _ h => ev_mem w h,
    fun _ h => b _ _ (ev_mem w (a _ h)) h (z _ (a _ h)),z⟩⟩

def change (P' : Presentation V X) (e : Encoding V Y X α) : Presentation V Y where
  K := P'.K
  put y := P'.put (α y)
  read b := e.unpack (P'.read b)
  low := P'.low
  encode := fun z => P'.encode (e.df z)
  decode := fun z => e.reverse (P'.decode z)
  codes := fun _ h => P'.codes _ (e.maps _ h)
  typed := fun _ h => e.returns _ (P'.typed _ h)
  left := by
    intro x h
    rw [P'.left _ (e.maps _ h),e.left _ h]
  norm := by
    intro Z A β a d l s
    exact (P'.norm a d l s).congr (fun _ h => congrArg P'.put (e.right _ (P'.typed _ (l _ h))).symm)

def subset (V : ZFCModel.{0}) (I X o : V.obj) :=
  sep V (Fin V (cross V I X)) (Valid V o)

theorem subset_iff : V.mem S (subset V I X o) ↔ V.mem S (Fin V (cross V I X)) ∧ Valid V o S :=
  sep_iff (validD _ _) _

theorem to_subset (e : V.mem o X) (m : ∀ f, V.mem f Y ↔ SparseMap V I X o f) :
    Nonempty (Encoding V Y (subset V I X o) (graph V I X o)) := by
  apply encoding (graphD _ _ _ _) (fun _ h => subset_iff.mpr ⟨graph_fin ((m _).mp h),graph_valid _ _ _ _⟩)
    (fun _ _ a b => graph_ext ((m _).mp a).1 ((m _).mp b).1)
  intro S h
  obtain ⟨p,q⟩ := subset_iff.mp h
  obtain ⟨f,g,k⟩ := valid_graph e p q
  exact ⟨_,(m _).mpr g,k⟩
end Sparse
end Interval
end IU1636.Relative
