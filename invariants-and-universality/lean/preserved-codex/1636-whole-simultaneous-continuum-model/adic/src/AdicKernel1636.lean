import AdicThreads1636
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
namespace Adic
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
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

variable (r : Restriction (Threads F C) H)

def Kernel (x : Point H) := ∀ i, Cong (F.val i) (atN C (r.val x) i) 1


theorem abelian (r : Restriction (Threads F C) H) (x y : Point H) : x*y = y*x := by
  apply r.inj
  rw [r.times,r.times,C.swap]

theorem kernel (g : Abelian G) : Normal (Kernel r) := by
  apply Essential.normal (abelian r)
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ x
    apply DP.allN
    exact congD (F.df (DN.read (DF.here _))) (C.df (r.df x.up) (DN.read (DF.here _)))
      (DG.const _ _)
  · intro i
    rw [r.toArrow.one,atN,C.one i.nat]
    exact Cong.refl _ _
  · intro x y a b i
    rw [r.times,atN,C.times i.nat]
    simpa only [mul_one] using Cong.times g (a i) (b i)
  intro x a i
  rw [r.toArrow.inverse,atN,C.inverse i.nat]
  simpa only [inv_one] using Cong.inverse g (a i)

theorem same (q : Cosets.Quot (Kernel r) D) (x y : Point H) :
    q.val x = q.val y ↔ ∀ i, Cong (F.val i) (atN C (r.val x) i) (atN C (r.val y) i) := by
  rw [q.eq_iff]
  unfold Kernel
  apply forall_congr'
  intro i
  rw [r.times,r.toArrow.inverse,atN,atN,atN,C.times i.nat,C.inverse i.nat]
  unfold Cong
  rw [inv_one,mul_one]

end Adic
end Interval
end IU1636.Relative
