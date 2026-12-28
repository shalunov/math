import NetworkRecords1636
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
namespace Network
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

def pack (B : Cube G I) (φ : V.obj → Point G) :=
  Point.read B.H (vec V I (fun i => (φ i).v))

theorem packD (B : Cube G I) {φ : 𝒳 → V.obj → Point G}
    (u : ∀ t, InternalFn V (fun i => (φ t i).v))
    (h : DG (bindC (bindC 𝒞)) (fun z => φ z.1.1 z.2)) :
    DG 𝒞 (fun t => pack B (φ t)) :=
  DG.read (vectorsDF (φ:=fun t i => (φ t i).v) u h.val)

theorem at_pack (B : Cube G I) {φ : V.obj → Point G}
    (u : InternalFn V (fun i => (φ i).v)) (t : V.mem i I) :
    B.get (pack B φ) i = φ i := by
  let v := vec V I (fun i => (φ i).v)
  have m : V.Map v I G.carrier := vector u (fun _ _ => Point.mem _)
  let x : Point B.H := ⟨v,(B.carrier _).mpr m⟩
  have r : pack B φ = x := Point.read_v x
  apply Point.ext
  rw [r,Cube.get,point_v (B.map x) t]
  exact Interval.read (α:=fun i => (φ i).v) u (X:=G.carrier) (fun _ _ => Point.mem _) t

structure Machine (V : ZFCModel.{0}) (A b : V.obj) where
  T : Closure.Self V
  C : Cube T.H V.omega
  P : Paths V A
  B : Cube T.H P.W

theorem machine (u : V.AtMost A V.omega) (b : V.obj) (h : Displays V) :
    Nonempty (Machine V A b) := by
  obtain ⟨T⟩ := Closure.complete h
  obtain ⟨C⟩ := cube T.comm V.omega
  obtain ⟨P⟩ := Discrete.words (product_low (cross_spec V A V.omega)
    (omegaInf V) u (V.refl_bound _))
  obtain ⟨B⟩ := cube T.comm P.W
  exact ⟨⟨T,C,P,B⟩⟩

end Network
end Interval
end IU1636.Relative
