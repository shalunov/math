import HeisenbergRelative1636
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
namespace IntegralForms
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
open Stitch (Late)
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}

theorem basis (r : Restriction K' H) (s : Basis K' I) : Basis (whole H) I := by
  have b (x : Point H) : part H I x ↔ part G I (r.val x) := by
    unfold part
    rw [r.inc]
  have u : V.sub I H.carrier := fun x h =>
    (r.image ⟨x,s.1 _ h⟩).mpr (s.2.1 _ h)
  refine ⟨u,fun _ _ => True.intro,?_,?_⟩
  · intro x h n e
    have m : Included (Without (part H I) x)
        (fun y => Hull (Without (part G I) (r.val x)) (r.val y)) :=
      fun y i => Cyclic.seed ⟨(b _).mp i.1,fun d => i.2 (r.inj d)⟩
    have t := hull_le (Cosets.Arrow.pull r.toArrow
      (hull_group (withoutD (partD G I) (r.val x)))) m _ e
    apply r.inj
    rw [r.toArrow.pow,r.toArrow.one]
    apply s.2.2.1 _ ((b _).mp h)
    rw [←r.toArrow.pow]
    exact t
  intro x _
  have a : Included (part G I) (r.toArrow.image (Hull (part H I))) := by
    intro y i
    let z : Point H := ⟨y.v,u _ i⟩
    exact ⟨z,Cyclic.seed i,Point.ext (r.inc z)⟩
  obtain ⟨z,h,e⟩ := hull_le (r.toArrow.subgroup (hull_group (partD H I))) a _
    (s.2.2.2 _ (r.mem x))
  exact r.inj e ▸ h

theorem skew_on (r : Restriction K' H) (s : Basis K' I) (a : Abelian G) (d : Abelian D)
    (z : V.AtMost G.carrier V.omegaTwo) (b : Bilinear G G D) (e : ∀ x, b.val x x = 1) :
    ∃ w : Bilinear H H D, ∀ x y, w.val x y * (w.val y x)⁻¹ = b.val (r.val x) (r.val y) := by
  have g : Abelian H := by
    intro x y
    apply r.inj
    rw [r.times,r.times,a]
  exact alternate g d (basis r s) (IU16410.ZFCModel.trans (sub_bound r.sub) z)
    (Heisenberg.pull r.toArrow b) (fun _ => e _)

end IntegralForms
end Interval
end IU1636.Relative
