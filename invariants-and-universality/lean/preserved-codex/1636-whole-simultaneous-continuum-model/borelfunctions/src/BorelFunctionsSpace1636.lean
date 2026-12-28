import BorelFunctionsPull1636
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
namespace BorelFunctions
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
variable {C₂ : Cube D X} {t' : Point C₂.H}

def Borel (P : Presentation V X) (R : Presentation V D.carrier) (φ : V.obj → Point D) :=
  ∀ {Z A} {α : V.obj → V.obj}, Family V Z A → P.Plot Z A α →
    Sample R Z A (fun t => φ (α t))

structure Space (P : Presentation V X) (R : Presentation V D.carrier) where
  C : Cube D X
  H : GroupCode V
  r : Restriction (Good P R C) H

theorem space (P : Presentation V X) (d : Abelian D) (l : Law p') : Nonempty (Space P p') := by
  obtain ⟨C⟩ := cube d X
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (group P l C)
  exact ⟨⟨C,H,r⟩⟩

namespace Space
variable (S : Space P' p')

theorem swap : Abelian S.H := by
  intro x y
  apply S.r.inj
  rw [S.r.times,S.r.times,S.C.swap]

def val (x : Point S.H) := S.C.get (S.r.val x)

theorem df {x : 𝒳 → Point S.H} {u : 𝒳 → V.obj} (h : DG 𝒞 x) (t : DF 𝒞 u) :
    DG 𝒞 (fun z => S.val (x z) (u z)) := S.C.df (S.r.df h) t

theorem borel (x : Point S.H) : Borel P' p' (S.val x) :=
  fun a p => eval a p (S.r.mem x)

theorem proj (a : V.mem i X) : ∃ p : Arrow S.H D, ∀ x, p.val x = S.val x i :=
  ⟨⟨fun x => S.val x i,fun t => S.df t (DF.const _ _),
    fun _ _ => by rw [val,S.r.times,S.C.times a];rfl⟩,fun _ => rfl⟩

theorem times (a : V.mem i X) (x y : Point S.H) :
    S.val (x*y) i = S.val x i * S.val y i := by rw [val,S.r.times,S.C.times a];rfl

theorem one (a : V.mem i X) : S.val 1 i = 1 := by rw [val,S.r.toArrow.one,S.C.one a]
theorem pow (a : V.mem i X) (x : Point S.H) (n : V.N) :
    S.val (power x n) i = power (S.val x i) n := by
  rw [val,S.r.toArrow.pow,S.C.repeat_at a];rfl

theorem ext {x y : Point S.H} (h : ∀ i, V.mem i X → S.val x i = S.val y i) : x=y :=
  S.r.inj (S.C.ext h)

def put (φ : V.obj → Point D) := Point.read S.H (vec V X (fun i => (φ i).v))

variable {φ : V.obj → Point D}
theorem putD {φ : 𝒳 → V.obj → Point D} (d : ∀ z, InternalFn V (fun i => (φ z i).v))
    (h : DG (bindC (bindC 𝒞)) (fun t => φ t.1.1 t.2)) :
    DG 𝒞 (fun t => S.put (φ t)) :=
  DG.read (vectorsDF (φ:=fun t i => (φ t i).v) d h.val)

theorem at_put (d : InternalFn V (fun i => (φ i).v)) (b : Borel P' p' φ) (u : V.mem i X) :
    S.val (S.put φ) i = φ i := by
  have m := vector (X:=D.carrier) (I:=X) d (fun _ _ => Point.mem _)
  let x : Point S.C.H := ⟨_,(S.C.carrier _).mpr m⟩
  have e (j) (a : V.mem j X) : S.C.get x j = φ j := by
    apply Point.ext
    rw [Cube.get,point_v (S.C.map _) a,ev_map (S.C.map _) a]
    exact Interval.value d a
  have g : Good P' p' S.C x := by
    intro A h k
    exact (b (sigma.mp h) (base P' (sigma.mp h) k)).2.2.congr
      (fun _ t => by dsimp only [id];rw [e _ t])
  change S.C.get (S.r.val (Point.read _ x.v)) _ = _
  rw [S.r.back g,e _ u]
end Space
end BorelFunctions
end Interval
end IU1636.Relative
