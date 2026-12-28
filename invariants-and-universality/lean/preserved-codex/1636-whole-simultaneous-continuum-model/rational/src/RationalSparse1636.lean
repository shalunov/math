import RationalLine1636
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
namespace Rational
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

variable (B' : Sparse.Sum G I)

def proj (a : V.mem i I) : Arrow B'.H G where
  val x := B'.get x i
  df d := B'.df d (DF.const _ _)
  times := B'.times a

theorem powers (a : V.mem i I) (x : Point B'.H) (n : V.N) :
    B'.get (power x n) i = power (B'.get x i) n := (proj B' a).pow _ _

theorem clear_sum (c : Clear G) : Clear B'.H := by
  intro x h
  exact B'.ext fun i u => (c _ (TorsionPairs.tor_map (proj B' u) h)).trans (B'.one u).symm

theorem div_sum (v : Divisible G) : Divisible B'.H := by
  intro n p x
  obtain ⟨f,m,h,e⟩ := choose_root v p
  obtain ⟨g,s,t⟩ := V.func I G.carrier (fun j => V.ev f (V.ev x.v j))
    (by cells1634) (fun _ u => ev_mem m (ev_mem (B'.map x) u))
  have k : V.sub (support V I G.id g) (support V I G.id x.v) := by
    intro j a
    obtain ⟨b,l⟩ := support_iff.mp a
    exact support_iff.mpr ⟨b,fun y => l (by rw [t _ b,y,e])⟩
  let y : Point B'.H := ⟨g,(B'.carrier _).mpr ⟨s,finite_sub k (B'.bound x)⟩⟩
  refine ⟨y,B'.ext fun j a => ?_⟩
  rw [powers _ a]
  change power (Point.read G (V.ev g j)) n = _
  rw [t _ a,←B'.at_val a,h]

theorem equalizer (p q : Arrow G H) :
    Cyclic.Group (fun x => p.val x = q.val x) := by
  refine ⟨fun t => IU16410.DP.eqG (p.df t) (q.df t),p.one.trans q.one.symm,?_,?_⟩
  · intro x y h k
    rw [p.times,q.times,h,k]
  intro x h
  rw [p.inverse,q.inverse,h]

theorem kernel (p : Arrow G H) : Cyclic.Group (fun x => p.val x = 1) := by
  refine ⟨fun t => IU16410.DP.eqG (p.df t) (DG.const _ _),p.one,?_,?_⟩
  · intro x y h k
    rw [p.times,h,k,one_mul]
  intro x h
  rw [p.inverse,h,inv_one]
end Rational
end Interval
end IU1636.Relative
