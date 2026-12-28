import AdicMeasurable1636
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

abbrev chart (C : Cube G V.omega) (P : Presentation V G.carrier) :=
  P.array (V.refl_bound _) C.carrier

abbrev atN (C : Cube G V.omega) (x : Point C.H) (n : V.N) := C.get x n.val

def SequenceD (φ : V.N → Point G) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {k : 𝒳 → V.N}, DN 𝒞 k → DG 𝒞 (fun t => φ (k t))

def assemble (C : Cube G V.omega) (φ : V.N → Point G) :=
  Point.read C.H (vec V V.omega (fun i => (φ (N.read V i)).v))

theorem assembleD (C : Cube G V.omega) {φ : 𝒳 → V.N → Point G}
    (d : ∀ t, SequenceD (φ t))
    (h : ∀ {k : (𝒳 × V.obj) × V.obj → V.N}, DN (bindC (bindC 𝒞)) k →
      DG (bindC (bindC 𝒞)) (fun t => φ t.1.1 (k t))) :
    DG 𝒞 (fun t => assemble C (φ t)) :=
  DG.read (vectorsDF (φ:=fun t i => (φ t (N.read V i)).v)
    (fun t => fun i => (d t (DN.read i)).val) (h (DN.read (DF.here _))).val)

theorem at_assemble (C : Cube G V.omega) {φ : V.N → Point G}
    (d : SequenceD φ) (n : V.N) : atN C (assemble C φ) n = φ n := by
  let v := vec V V.omega (fun i => (φ (N.read V i)).v)
  have l : InternalFn V (fun i => (φ (N.read V i)).v) := fun i => (d (DN.read i)).val
  have m : V.Map v V.omega G.carrier := vector l (fun _ _ => Point.mem _)
  let z : Point C.H := ⟨v,(C.carrier _).mpr m⟩
  have e : assemble C φ = z := Point.read_v z
  apply Point.ext
  rw [e,atN,Cube.get,point_v (C.map z) n.nat]
  change V.ev v _ = _
  rw [ev_map m n.nat,value l n.nat,N.read_val]

theorem entry {x : V.obj → Point C.H} (a : Family V Z A)
    (h : Sample (chart C P₁) Z A x) (n : V.N) :
    Sample P₁ Z A (fun t => atN C (x t) n) :=
  TorsionPairs.entry a h n.nat

theorem samples {x : V.obj → Point C.H}
    (d : InternalFn V (fun t => (x t).v))
    (h : ∀ n, Sample P₁ Z A (fun t => atN C (x t) n)) :
    Sample (chart C P₁) Z A x := by
  apply P₁.assemble _ C.carrier d (fun _ _ => C.map _)
  intro i e
  exact plot_congr _ (h ⟨i,e⟩) (fun t => (d t).ev (DF.const _ _))
    (fun _ _ => point_v (C.map _) e)

end Adic
end Interval
end IU1636.Relative
