import HeisenbergGraph1636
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
namespace Heisenberg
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
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}

theorem retract (a : Abelian D) (v : Divisible D) (g : Abelian H)
    (q : Arrow D H) (i : Function.Injective q.val) :
    ∃ p : Arrow H D, ∀ x, p.val (q.val x) = x := by
  let F (x : Point H) (y : Point D) := q.val y = x
  have d : Formula F := fun u w => IU16410.DP.eqG (q.df w) u
  have t : Plane F := by
    refine ⟨q.one,?_,?_⟩
    · rintro _ _ _ _ rfl rfl
      exact q.times _ _
    rintro _ _ rfl
    exact q.inverse _
  obtain ⟨f,m,e⟩ := extend_graph g a v d t (fun _ h => i (h.trans q.one.symm))
  exact ⟨Arrow.ofMap m,fun x => Point.ext ((ev_map m.1 (q.val x).mem).symm.trans (e _ _ rfl))⟩

namespace Twist
variable (A' : Twist b')
theorem split (a : Abelian D) (v : Divisible D) (s : Central K') (m : Matched b' c') :
    ∃ p : Arrow A'.H D, (∀ x, p.val (A'.pair 1 x) = x) ∧
      ∀ x, K' x → p.val (A'.pair x (c'.val x)) = 1 := by
  have t := A'.diagonal c' a s m
  obtain ⟨H,_,⟨q⟩⟩ := t.normal.quotient
  let j := Summands.compose A'.includeOutput q.toArrow
  have i : Function.Injective j.val := by
    intro x y e
    have h : j.val (x*y⁻¹) = 1 := by rw [j.times,j.inverse,e,mul_inv_cancel]
    have f := (q.kernel (A'.pair 1 (x*y⁻¹))).mp h
    rw [A'.on_pair,Profiles.unit c' s.sub] at f
    exact mul_inv_eq_one.mp f.2
  obtain ⟨r,w⟩ := retract a v (q.swap t.small) j i
  refine ⟨Summands.compose q.toArrow r,w,?_⟩
  intro x h
  change r.val (q.val _) = _
  rw [(q.kernel _).mpr ((A'.on_pair _ _ _).mpr ⟨h,rfl⟩),r.one]
end Twist

structure Correction (b : Bilinear G G D) (c : Character K' D) where
  val : Point G → Point D
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {x : 𝒳 → Point G}, DG 𝒞 x → DG 𝒞 (fun z => val (x z))
  on_center : ∀ x, K' x → val x = c.val x
  times : ∀ x y, val (x*y) = val x * val y * b.val x y

end Heisenberg
end Interval
end IU1636.Relative
