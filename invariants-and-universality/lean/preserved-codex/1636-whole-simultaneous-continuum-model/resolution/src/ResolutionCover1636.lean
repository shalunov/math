import ResolutionFree1636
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
namespace Resolution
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
open TorsionPairs (All)
open Rational (Clear through div_sum proj powers kernel equalizer)
variable {B₁ : Sparse.Sum C.G I} {T₁ : Circle V} {B₂ : Sparse.Sum T₁.G I}
open Rational (Dual)
open BorelFunctions (idArrow)
variable {R₁ : Rational.Line V}

structure Cover (V : ZFCModel.{0}) where
  L : Rational.Line V
  F : GroupCode V
  small : V.AtMost F.carrier V.omega
  swap : Abelian F
  clear : Clear F
  K : GroupCode V
  ker : Point F → Prop
  r : Restriction ker K
  q : Cosets.Quot ker L.H
  lift : ∀ {D H : GroupCode V} {B : Point D → Prop}, Abelian D →
    ∀ q : Cosets.Quot B H, ∀ p : Arrow F H, ∃ f : Arrow F D, ∀ x, q.val (f.val x) = p.val x

theorem cover (V : ZFCModel.{0}) : Nonempty (Cover V) := by
  obtain ⟨L⟩ := Rational.line V
  obtain ⟨Z⟩ := integers V
  obtain ⟨F⟩ := direct_sum Z.swap L.H.carrier
  obtain ⟨p,h⟩ := free Z F L.swap (φ:=Point.read L.H) (fun i => (DG.read i).val)
  obtain ⟨K,⟨r⟩⟩ := Cosets.restrict (kernel p)
  let q : Cosets.Quot (fun x => p.val x = 1) L.H :=
    ⟨p,fun y => F.atom y.v Z.gen,fun y => F.atomD y.val (DG.const _ _),
      fun y => (h _ y.mem).trans (Point.read_v y),fun _ => Iff.rfl⟩
  exact ⟨⟨L,F.H,Summands.small F L.count Z.count,F.abelian,Rational.clear_sum F Z.clear,
    K,_,r,q,fun d t f => lift Z F d t f⟩⟩

namespace Cover
variable (R : Cover V)

theorem count : V.AtMost R.K.carrier V.omega :=
  IU16410.ZFCModel.trans (sub_bound R.r.sub) R.small

theorem comm : Abelian R.K := by
  intro x y
  apply R.r.inj
  rw [R.r.times,R.r.times,R.swap]

theorem back (x : Point R.K) : R.q.val (R.r.val x) = 1 :=
  (R.q.kernel _).mpr (R.r.mem x)

def reduce (x : Point R.F) := Point.read R.K (x * (R.q.sectionAt (R.q.val x))⁻¹).v

theorem reduceD {x : 𝒳 → Point R.F} (h : DG 𝒞 x) :
    DG 𝒞 (fun t => R.reduce (x t)) :=
  DG.read (h.mul (R.q.lift_df (R.q.df h)).inv).val

theorem reduce_eq (x : Point R.F) :
    R.r.val (R.reduce x) * R.q.sectionAt (R.q.val x) = x := by
  have k := (R.q.eq_iff _ _).mp (R.q.back (R.q.val x)).symm
  rw [reduce,R.r.back k,inv_mul_cancel_right]

def defect (x y : Point R.L.H) :=
  R.reduce (R.q.sectionAt x * R.q.sectionAt y)

theorem defect_eq (x y : Point R.L.H) :
    R.r.val (R.defect x y) * R.q.sectionAt (x*y) = R.q.sectionAt x * R.q.sectionAt y := by
  have h := R.reduce_eq (R.q.sectionAt x * R.q.sectionAt y)
  rwa [R.q.times,R.q.back,R.q.back] at h
end Cover
end Resolution
end Interval
end IU1636.Relative
