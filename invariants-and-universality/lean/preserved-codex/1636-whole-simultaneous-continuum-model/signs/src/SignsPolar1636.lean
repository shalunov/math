import SignsReplace1636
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
namespace Signs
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}

def Alternating (C : Cube G V.omega) (r : V.N) (φ : Point C.H → Point D) :=
  ∀ x i j, i < j → j < r → atN C x i = atN C x j → φ x = 1

variable {φ : Point C.H → Point D}
theorem polar (h : Linear C n φ) (a : Alternating C r φ)
    (p : i < j) (q : j < r) (l : j ≤ n) (x : Point C.H) :
    φ x * φ (swap C x i j) = 1 := by
  let y (u v : Point G) := put C (put C x i u) j v
  let f (u v : Point G) := φ (y u v)
  have L (u v w) : f (u*v) w = f u w * f v w := by
    unfold f y
    rw [exchange C x p.ne,exchange C x p.ne,exchange C x p.ne]
    exact h.2 _ _ _ _ (p.le.trans l) (put_triple _ _ _ _ _)
  have R (u v w) : f u (v*w) = f u v * f u w :=
    h.2 _ _ _ _ l (put_triple C _ _ _ _)
  have zero (u) : f u u = 1 := a _ i j p q (by simp [y,read_put,p.ne])
  let u := atN C x i
  let v := atN C x j
  have e := zero (u*v)
  rw [L,R,R,zero,zero,one_mul,mul_one] at e
  have m : y u v = x := by unfold y u v;rw [kept,kept]
  have t : y v u = swap C x i j := switched C x p.ne
  unfold f at e
  rwa [m,t] at e

end Signs
end Interval
end IU1636.Relative
