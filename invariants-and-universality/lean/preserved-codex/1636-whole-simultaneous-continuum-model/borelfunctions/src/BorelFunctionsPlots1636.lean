import OneCircleRelative1636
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

def Sigma (V : ZFCModel.{0}) (Z A : V.obj) :=
  V.sub A (V.power Z) ∧ (∃ U, V.mem U A) ∧
    (∀ U, V.mem U A → ∃ B, V.mem B A ∧ ∀ x, V.mem x Z → (V.mem x B ↔ ¬V.mem x U)) ∧
    ∀ S, V.Map S V.omega A → ∃ B, V.mem B A ∧ ∀ x, V.mem x Z →
      (V.mem x B ↔ ∃ i, V.mem i V.omega ∧ V.mem x (V.ev S i))

theorem sigma : Sigma V Z A ↔ Family V Z A := by
  constructor
  · rintro ⟨s,h,b,u⟩
    refine ⟨s,h,b,?_⟩
    intro S m
    obtain ⟨B,e,t⟩ := u S m
    exact ⟨B,e,fun x i => (t x i).trans (exists_congr fun _ =>
      and_congr_right fun j => by rw [ev_map m j])⟩
  intro a
  refine ⟨a.sub,a.inhabited,a.neg,?_⟩
  intro S m
  obtain ⟨B,e,t⟩ := a.union S m
  exact ⟨B,e,fun x i => (t x i).trans (exists_congr fun _ =>
    and_congr_right fun j => by rw [ev_map m j])⟩

theorem sigmaD {a : 𝒳 → V.obj} (d : DF 𝒞 a) : DP 𝒞 (fun t => Sigma V Z (a t)) := by
  unfold Sigma
  repeat first | apply DP.sub | apply DP.graph | apply DP.both | apply DP.some | apply DP.every
               | apply DP.mem | apply DP.neg | apply DP.imp | apply DP.iff | apply DF.ev
               | exact d | exact d.up | exact d.up.up | apply DF.here | apply DF.const
               | apply DF.here1 | apply DF.here2 | apply DF.here3

theorem signalD {a : 𝒳 → V.obj} {φ : 𝒳 → V.obj → V.obj} (d : DF 𝒞 a)
    (h : ∀ {i}, DF (bindC (bindC (bindC 𝒞))) i →
      DF (bindC (bindC (bindC 𝒞))) (fun t => φ t.1.1.1 (i t))) :
    DP 𝒞 (fun t => Signal V Z (a t) K (φ t)) := by
  unfold Signal Event
  apply DP.every
  apply DP.imp (by cells1634)
  apply DP.some
  apply DP.both (DP.mem (DF.here _) d.up.up)
  apply DP.every
  apply DP.imp (by cells1634)
  exact (DP.mem (DF.here _) DF.here1).iff (DP.mem DF.here2 (h (DF.here _)))

def Good (P : Presentation V X) (R : Presentation V D.carrier)
    (C₂ : Cube D X) (x : Point C₂.H) :=
  ∀ A, Sigma V X A → Signal V X A P.K P.put →
    Signal V X A R.K (fun t => R.put (C₂.get x t).v)

theorem goodD : Definable (Good P' p' C₂) := by
  intro _ _ _ x
  apply DP.every
  apply DP.imp (sigmaD (DF.here _))
  apply DP.imp (signalD (DF.here _) (fun t => P'.encode t))
  exact signalD (DF.here _) (fun t => p'.encode (C₂.df x.up.up.up.up t).val)
end BorelFunctions
end Interval
end IU1636.Relative
