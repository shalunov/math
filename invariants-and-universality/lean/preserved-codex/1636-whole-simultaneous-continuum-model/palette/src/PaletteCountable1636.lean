import FoldBorel1636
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
namespace Palette
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}

theorem countable_image (a : V.AtMost X V.omega) (P' : Presentation V Y)
    (f : InternalFn V α) (g : ∀ x, V.mem x X → V.mem (α x) Y) (R : V.obj)
    (e : ∀ y, V.mem y R ↔ ∃ x, V.mem x X ∧ α x = y) :
    acceptable P' R := by
  have u : V.sub R Y := by
    intro y h
    obtain ⟨x,b,rfl⟩ := (e _).mp h
    exact g x b
  refine ⟨u,?_⟩
  intro Z A β b k
  have r := b.some (L₀:=fun x t => α x = β t) a
    (fun x t => DP.eq (f x) (k.1 t)) (fun _ h => P'.equal_plot b (P'.const b (g _ h)) k)
  exact r.congr fun _ _ => (e _).symm

theorem present (a : V.AtMost X V.omega) (h : V.mem x X) : Nonempty (Presentation V X) := by
  have d : InternalFn V V.singleton := fun t => t.pair t
  have g (y) (b : V.mem y X) : V.mem (V.singleton y) (V.power X) :=
    (V.laws.power_spec _ _).mpr fun _ c => ((V.singleton_iff_mem _ _).mp c).symm ▸ b
  obtain ⟨R,e,_⟩ := image_family (φ:=V.singleton) d X
  have k (y z) (_ : V.mem y X) (_ : V.mem z X) (p : V.singleton y = V.singleton z) : y=z :=
    (V.singleton_iff_mem y z).mp (p ▸ (V.singleton_iff_mem y y).mpr rfl)
  obtain ⟨s⟩ := encoding (α:=V.singleton) d
    (fun _ b => (e _).mpr ⟨_,b,rfl⟩) k (fun _ b => (e _).mp b)
  exact ⟨change (Charts.restrict _ (countable_image a (Charts.cube V X a) d g _ e)
    ((e _).mpr ⟨_,h,rfl⟩)) s⟩
end Palette
end Interval
end IU1636.Relative
