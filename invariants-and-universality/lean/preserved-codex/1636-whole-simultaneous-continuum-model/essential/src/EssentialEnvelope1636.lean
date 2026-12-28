import EssentialEmbed1636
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
namespace Essential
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

theorem normal (g : Abelian G) (a : Cyclic.Group K') : Normal K' := by
  refine ⟨a,?_⟩
  intro x y h
  rw [g x y,mul_inv_cancel_right]
  exact h

theorem small (P : Presentation V X) : V.AtMost X (V.power V.omega) := by
  obtain ⟨f,m,e⟩ := V.func X (V.power P.K) P.put (P.encode (DF.input _)) P.codes
  refine IU16410.ZFCModel.trans ⟨f,m,?_⟩ (power_mono P.low)
  intro x y a b h
  have v := congrArg P.read ((e x a).symm.trans ((ev_map m a).trans
    (h.trans ((ev_map m b).symm.trans (e y b)))))
  rwa [P.left _ a,P.left _ b] at v

theorem envelope (g : Abelian G) (c : Clear G) (l : V.AtMost G.carrier (V.power V.omega)) :
    ∃ (H : GroupCode V) (p : Arrow G H), Abelian H ∧ Clear H ∧ Divisible H ∧
      V.AtMost H.carrier (V.power V.omega) ∧ Function.Injective p.val := by
  obtain ⟨D,d,v,h,r⟩ := universal_divisible V
  obtain ⟨_,u,w⟩ := r G g l
  let f := Arrow.ofMap u
  have i : Function.Injective f.val := fun x y e => Point.ext (w _ _ x.mem y.mem (congrArg Point.v e))
  obtain ⟨H,q,k,t,z⟩ := Rational.quotient d
  refine ⟨H,Summands.compose f q.toArrow,k,z,?_,IU16410.ZFCModel.trans t h,?_⟩
  · intro n e y
    obtain ⟨x,rfl⟩ := q.onto y
    obtain ⟨a,b⟩ := v n e x
    exact ⟨_,(q.toArrow.pow a n).symm.trans (congrArg q.val b)⟩
  intro x y e
  apply mul_inv_eq_one.mp
  apply c
  obtain ⟨n,b,u⟩ := (q.eq_iff _ _).mp e
  exact ⟨_,b,i (by rw [f.pow,f.times,f.inverse,f.one,u])⟩

structure Ambient (G : GroupCode V) where
  H : GroupCode V
  p : Arrow G H
  swap : Abelian H
  clear : Clear H
  div : Divisible H
  low : V.AtMost H.carrier (V.power V.omega)
  inj : Function.Injective p.val
  K : GroupCode V
  q : Cosets.Quot (p.image (whole G)) K
  comm : Abelian K
  bound : V.AtMost K.carrier (V.power V.omega)

theorem ambient (g : Abelian G) (c : Clear G) (l : V.AtMost G.carrier (V.power V.omega)) :
    Nonempty (Ambient G) := by
  obtain ⟨H,p,a,b,d,u,i⟩ := envelope g c l
  obtain ⟨K,t,⟨q⟩⟩ := (normal a (p.subgroup (all_group G))).quotient
  refine ⟨⟨H,p,a,b,d,u,i,K,q,?_,IU16410.ZFCModel.trans t u⟩⟩
  intro x y
  obtain ⟨x,rfl⟩ := q.onto x
  obtain ⟨y,rfl⟩ := q.onto y
  rw [←q.times,←q.times,a]
end Essential
end Interval
end IU1636.Relative
