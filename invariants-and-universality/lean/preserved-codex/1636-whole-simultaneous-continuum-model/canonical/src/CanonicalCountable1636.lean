import CanonicalLanguage1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}

theorem rationals (L : Rational.Line V) : Rationals V.toSets L.H.carrier L.H.mul L.H.id L.H.inv := by
  refine ⟨abelian L.swap,L.count,div L.div,?_,_,L.mark.mem,
    fun e => L.ne (Point.ext e),?_⟩
  · intro x u i v p h
    let y : Point L.H := ⟨x,u⟩
    let n : V.N := ⟨i,v⟩
    exact congrArg Point.v (L.clear y ⟨n,positive v p,(Heisenberg.kills y n).mp h⟩)
  intro x u
  let y : Point L.H := ⟨x,u⟩
  obtain ⟨n,h,i,j,e⟩ := L.spans y
  exact ⟨_,_,_,_,_,_,n.nat,nonzero h,i.nat,j.nat,multiple y n,multiple L.mark i,
    multiple L.mark j,congrArg Point.v e⟩

theorem fractions (T : Circle V) : Fractions V.toSets T.G.carrier T.G.mul T.G.id T.G.inv := by
  refine ⟨abelian T.swap,T.count,div T.divisible,?_,?_⟩
  · intro x u
    let y : Point T.G := ⟨x,u⟩
    obtain ⟨n,h,e⟩ := Essential.all_circle T y
    exact ⟨_,n.nat,nonzero h,(Heisenberg.kills y n).mpr e⟩
  intro i a b
  let n : V.N := ⟨i,a⟩
  have h : 0 < n := positive a b
  let u := Cyclic.root T n h
  have t := T.exact_order n h
  refine ⟨_,u.mem,(Heisenberg.kills u n).mpr t.1,?_,?_⟩
  · intro j l k
    let m : V.N := ⟨j,V.omega_ord.1 _ a _ l⟩
    exact congrArg N.val (t.2 m l ((Heisenberg.kills u m).mp k))
  intro x p e
  let y : Point T.G := ⟨x,p⟩
  obtain ⟨j,s⟩ := Cyclic.all_roots T h ((Heisenberg.kills y n).mp e)
  refine ⟨_,j.nat,?_⟩
  have w := multiple u j
  change y = power u j at s
  rwa [←s] at w

end Canonical
end Interval
end IU1636.Relative
