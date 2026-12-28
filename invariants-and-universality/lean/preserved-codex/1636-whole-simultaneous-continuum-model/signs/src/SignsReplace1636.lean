import SignsLinear1636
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

variable (C : Cube G V.omega)

def put (x : Point C.H) (i : V.N) (u : Point G) :=
  assemble C (fun k => if k = i then u else atN C x k)

theorem put_seq (x : Point C.H) (i : V.N) (u : Point G) :
    SequenceD (fun k => if k = i then u else atN C x k) :=
  fun k => Profiles.branchDG (DP.eqN k.up (DN.const _ _))
    (DG.const _ _) (C.df (DG.const _ _) k)

theorem putD {x : 𝒳 → Point C.H} {i : 𝒳 → V.N} {u : 𝒳 → Point G} (a : DG 𝒞 x)
    (b : DN 𝒞 i) (c : DG 𝒞 u) : DG 𝒞 (fun t => put C (x t) (i t) (u t)) :=
  assembleD C (φ:=fun z k => if k = i z then u z else atN C (x z) k)
    (fun _ => put_seq C _ _ _) (fun k => Profiles.branchDG (DP.eqN k.up b.up.up.up)
      c.up.up (C.df a.up.up k))

theorem read_put (x : Point C.H) (i : V.N) (u : Point G) (k : V.N) :
    atN C (put C x i u) k = if k = i then u else atN C x k :=
  at_assemble C (put_seq C x i u) k

theorem kept (x : Point C.H) (i : V.N) : put C x i (atN C x i) = x := by
  apply ext
  intro k
  rw [read_put]
  split
  · subst k
    rfl
  rfl

theorem put_triple (x : Point C.H) (i : V.N) (u v : Point G) :
    Triple C n i (put C x i u) (put C x i v) (put C x i (u*v)) := by
  constructor
  · simp [read_put]
  intro j _ h
  simp [read_put,h]

theorem exchange (x : Point C.H) (a : i ≠ j) (u v : Point G) :
    put C (put C x i u) j v = put C (put C x j v) i u := by
  apply ext
  intro k
  by_cases t : k=i
  · simp [read_put,t,a]
  simp [read_put,t]

theorem switched (x : Point C.H) (a : i ≠ j) :
    put C (put C x i (atN C x j)) j (atN C x i) = swap C x i j := by
  apply ext
  intro k
  by_cases t : k=i
  · simp [read_put,read_swap,t,a,left]
  by_cases b : k=j
  · simp [read_put,read_swap,b,right]
  simp [read_put,read_swap,t,b,other t b]

end Signs
end Interval
end IU1636.Relative
