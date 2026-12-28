import RationalEmbed1636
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
namespace Rational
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open TorsionPairs (Tor tor)
variable {B' : Sparse.Sum G I} {p' : Presentation V D.carrier} {i₁ i₂ i₃ : V.N}

theorem through (a : Abelian H) (d : Abelian D) (v : Divisible D)
    (p : Arrow G H) (q : Arrow G D) (u : ∀ x, p.val x=1 → q.val x=1) :
    ∃ r : Arrow H D, ∀ x, r.val (p.val x) = q.val x := by
  let R (x : Point H) (y : Point D) := ∃ z, p.val z = x ∧ q.val z = y
  have l : Formula R := by
    intro _ _ _ _ x y
    apply IU16410.DP.exG
    exact (IU16410.DP.eqG (p.df (DG.read (DF.here _))) x.up).both
      (IU16410.DP.eqG (q.df (DG.read (DF.here _))) y.up)
  have b : Plane R := by
    refine ⟨⟨1,p.one,q.one⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact ⟨x*y,p.times x y,q.times x y⟩
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨_,p.inverse x,q.inverse x⟩
  have s : Single R := by
    rintro _ ⟨z,h,rfl⟩
    exact u z h
  obtain ⟨_,m,h⟩ := extend_graph a d v l b s
  exact ⟨Arrow.ofMap m,fun x => Point.ext ((ev_map m.1 (p.val x).mem).symm.trans
    (h _ _ ⟨x,rfl,rfl⟩))⟩

def mult (g : Abelian G) (n : V.N) : Arrow G G where
  val x := power x n
  df t := internal_power t (DN.const _ _)
  times x y := Exponents.prod (g x y) _

theorem root (g : Abelian G) (c : Clear G) (d : Abelian D) (v : Divisible D)
    (p : Arrow G D) (n : V.N) (a : 0 < n) :
    ∃ q : Arrow G D, ∀ x, power (q.val x) n = p.val x := by
  obtain ⟨r,h⟩ := through g d v (mult g n) p
    (fun x z => (congrArg p.val (c _ ⟨_,a,z⟩)).trans p.one)
  exact ⟨r,fun x => (r.pow x n).symm.trans (h x)⟩
end Rational
end Interval
end IU1636.Relative
