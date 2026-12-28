import BasicPrimitive1636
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
namespace Basic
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

theorem Primitive.period (a : Primitive K n x m) (g : Abelian G)
    (k : Cyclic.Group K) (p : Pure (whole G) K) : Periodic (Layer K m) x m := by
  obtain ⟨i,b⟩ := (layer g k m).period x
  have t := included k m x
  obtain ⟨j,r⟩ := b.2 m t
  obtain ⟨u,_⟩ := factor_nonzero a.pos r
  have e := (b.bound a.pos t).2
  suffices i = m by rwa [this] at b
  refine e.eq_or_lt.resolve_right ?_
  intro h
  have w : Layer K n (power x j) := a.early _ i u h
    (by rw [←Exponents.mul,mul_comm j i,←r,a.killed])
  obtain ⟨y,l⟩ := b.1
  have z : Layer K n (x*(power y j)⁻¹) := a.reduced g k p u h (by
    rw [prod (g _ _),Exponents.inv,←Exponents.mul,mul_comm j i,←r];exact l)
  have c := (layer g k n).times z (propagate g k a.prime a.outside w y)
  rw [inv_mul_cancel_right] at c
  exact a.outside c

theorem split (C : Circle V) (g : Abelian G) (k : Cyclic.Group K) (s : All G)
    (p : Pure (whole G) K) (h : PrimeLayer K n) :
    ∃ x, ¬K x ∧ ∃ q : Arrow G C.G, Separates (whole G) K x q := by
  obtain ⟨x,m,a⟩ := primitive k s h
  obtain ⟨q,b,d⟩ := character g C (layer g k m) (a.period g k p) a.pos
  refine ⟨x,fun t => a.outside (contains _ t),q,fun _ t => b _ (contains _ t),?_,?_⟩
  · intro i e
    rw [d] at e
    obtain ⟨j,rfl⟩ := (C.exact_order _ a.pos).mult a.pos e
    rw [Exponents.mul,a.killed,Exponents.unit]
  intro y _
  rw [d]
  exact all_roots C a.pos ((q.pow y m).symm.trans (b _ (included k m y)))
end Basic
end Interval
end IU1636.Relative
