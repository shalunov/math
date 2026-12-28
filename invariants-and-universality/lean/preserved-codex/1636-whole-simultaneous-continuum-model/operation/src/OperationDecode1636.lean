import OperationInterpret1636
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
namespace Operation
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}
open Network (Machine profile size src op Args)
open Discrete (Total AbelianOn Bundle Placed StandardAbelian)
variable {N O L₀ Λ Θ Γ η ξ φ μ υ : V.obj}
variable {D : Machine V A b} {r : Realization (G:=D.B.H) D.PP}
variable {n : V.obj}

namespace Codec
variable (D : Machine V A b)

def one (a x i : V.obj) :=
  if V.mem i (size V b a).next.val
  then Point.read D.B.H (D.PP.read (V.ev x i)) else (1 : Point D.B.H)

theorem oneD {a x i : 𝒳 → V.obj} (u : DF 𝒞 a) (v : DF 𝒞 x) (l : DF 𝒞 i) :
    DG 𝒞 (fun t => one D (a t) (x t) (i t)) :=
  Profiles.branchDG (DP.mem l.up (DN.read ((DF.const _ b).ev u.up)).next)
    (DG.read (D.PP.decode (v.ev l))) (DG.const _ _)

def decode (a x : V.obj) := vec V V.omega (fun i => (one D a x i).v)

theorem internal (a x : V.obj) : InternalFn V (fun i => (one D a x i).v) :=
  fun l => (oneD D (DF.const _ _) (DF.const _ _) l).val

theorem decodeD : Binary V (decode D) := by
  intro _ _ a x u v
  exact vectorsDF (φ:=fun z i => (one D (a z) (x z) i).v)
    (fun _ => internal D _ _) (oneD D u.up.up v.up.up (DF.here _)).val

theorem at_decode (a x : V.obj) (l : V.mem i V.omega) :
    V.ev (decode D a x) i = (one D a x i).v :=
  Interval.read (X:=D.B.H.carrier) (α:=fun i => (one D a x i).v) (internal D a x)
    (fun _ _ => Point.mem _) l

theorem recover {u : Point D.B.H} (l : V.mem i (size V b a).next.val)
    (k : V.ev x i = D.PP.put u.v) : V.ev (decode D a x) i = u.v := by
  rw [at_decode D a x (V.omega_ord.1 _ (size V b a).next.nat _ l),one,
    ite_eq_left l,k,D.PP.left _ u.mem,Point.read_v]

def result (a x : V.obj) := D.PP.put (D.out a (decode D a x)).v
theorem resultD : Binary V (result D) := fun a x =>
  D.PP.encode (D.outD a (decodeD D a x)).val

theorem typed (r : Realization (G:=D.B.H) D.PP) (a x : V.obj) :
    V.mem (result D a x) r.R := (r.domain _).mpr ⟨_,Point.mem _,rfl⟩
end Codec

end Operation
end Interval
end IU1636.Relative
