import FiniteFormCurry1636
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
namespace FiniteForm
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}

open IU16410.Construct (small_closure image_iff)

theorem range {φ : V.obj → Point G} (d : InternalFn V (fun x => (φ x).v))
    (b : V.AtMost W V.omegaTwo) (a : Abelian G) :
    ∃ (H : GroupCode V) (r : Arrow H G), Abelian H ∧ V.AtMost H.carrier V.omegaTwo ∧
      Function.Injective r.val ∧ ∀ x, V.mem x W → r.val (Point.read H (φ x).v) = φ x := by
  obtain ⟨U,p,q⟩ := image_family (φ:=fun i => (φ i).v) d W
  have j : V.sub (join V (V.singleton G.id) U) G.carrier := by
    intro x y
    rcases (join_iff _ _ _ _).mp y with t | t
    · rw [(V.singleton_iff_mem _ _).mp t]
      exact G.unit_mem
    obtain ⟨_,_,rfl⟩ := (p x).mp t
    exact Point.mem _
  let μ x y := (Point.read G x * Point.read G y).v
  let ι (x _ : V.obj) := ((Point.read G x)⁻¹).v
  have f : Binary V μ := fun x y => ((DG.read x).mul (DG.read y)).val
  have g : Binary V ι := fun x _ => (DG.read x).inv.val
  obtain ⟨Y,_,r,k,l⟩ := small_closure f g j (inf_two V)
    (join_bound (inf_two V) (finite_low (V.finite_single _) (inf_two V))
      (IU16410.ZFCModel.trans q b))
  have h : Cyclic.Group (part G Y) := by
    refine ⟨partD _ _,r _ ((join_iff _ _ _ _).mpr
      (.inl ((V.singleton_iff_mem _ _).mpr rfl))),?_,?_⟩
    · intro x y a z
      apply k
      rw [IU16410.Construct.step,join_iff,join_iff]
      exact .inr (.inl ((image_iff f _).mpr ⟨(x*y).mem,x.v,y.v,a,z,by simp only [μ,Point.read_v]⟩))
    intro x a
    apply k
    rw [IU16410.Construct.step,join_iff,join_iff]
    exact .inr (.inr ((image_iff g _).mpr ⟨(x⁻¹).mem,x.v,x.v,a,a,by simp only [ι,Point.read_v]⟩))
  obtain ⟨H,⟨u⟩⟩ := Cosets.restrict h
  have z : V.sub H.carrier Y := fun x m => (u.image ⟨x,u.sub _ m⟩).mp m
  refine ⟨H,u.toArrow,fun x y => u.inj (by rw [u.times,u.times,a]),
    IU16410.ZFCModel.trans (sub_bound z) l,u.inj,fun x t => u.back ?_⟩
  exact r _ ((join_iff _ _ _ _).mpr (.inr ((p _).mpr ⟨x,t,rfl⟩)))

end FiniteForm
end Interval
end IU1636.Relative
