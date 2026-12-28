import ValuesMixed1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

variable (C : Cube G V.omega) (n : V.N)

def fill (x : V.obj) := Network.pack C (fun i => Point.read G (V.ev x i))

theorem fillD {x : 𝒳 → V.obj} (h : DF 𝒞 x) :
    DG 𝒞 (fun z => fill C (x z)) :=
  Network.packD C (φ:=fun z i => Point.read G (V.ev (x z) i))
    (fun _ {_ _ _} i => (DG.read ((DF.const _ _).ev i)).val)
    (DG.read (h.up.up.ev (DF.here _)))

theorem at_fill (x : V.obj) (i : V.N) :
    atN C (fill C x) i = Point.read G (V.ev x i.val) :=
  Network.at_pack C (φ:=fun i => Point.read G (V.ev x i))
    (fun i => (DG.read ((DF.const _ _).ev i)).val) i.nat

theorem truncate (x : Point C.H) :
    ∃ t, Word V G.carrier (repeatAt V n.next.val G.carrier) n.next.val t ∧
      ∀ i, i ≤ n → V.ev t i.val = (atN C x i).v := by
  obtain ⟨t,m,e⟩ := V.func n.next.val G.carrier (fun i => (C.get x i).v)
    (C.df (DG.const _ _) (DF.input V)).val (fun _ _ => Point.mem _)
  exact ⟨t,⟨m,fun _ l => (at_repeat G.carrier l).symm ▸ ev_mem m l⟩,
    fun _ h => e _ (N.lt_next_iff.mpr h)⟩

theorem form {φ : Point C.H → Point D} (l : Linear C n φ) :
    Form G.carrier (repeatAt V n.next.val G.carrier) (repeatAt V n.next.val G.mul)
      n.next.val (fun x => φ (fill C x)) := by
  intro i a x y z b c _ e
  let k : V.N := ⟨i,V.omega_ord.1 _ n.next.nat _ a⟩
  apply l.2 k _ _ _ (N.lt_next_iff.mp a)
  constructor
  · rw [at_fill,at_fill,at_fill]
    have t := e.1
    rw [at_repeat _ a] at t
    change Point.read G (V.ev z i) = _
    rw [t]
    let u : Point G := ⟨V.ev x i,ev_mem b.1 a⟩
    let v : Point G := ⟨V.ev y i,ev_mem c.1 a⟩
    change Point.read G (V.ev G.mul (V.ordered u.v v.v)) = Point.read G u.v * Point.read G v.v
    rw [←FiniteForm.atom_product,Point.read_v,Point.read_v,Point.read_v]
  intro j r t
  obtain ⟨p,q⟩ := e.2 j.val (N.lt_next_iff.mpr r) (fun h => t (N.ext h))
  rw [at_fill,at_fill,at_fill,←p,←q]
  exact ⟨rfl,rfl⟩

end Values
end Interval
end IU1636.Relative
