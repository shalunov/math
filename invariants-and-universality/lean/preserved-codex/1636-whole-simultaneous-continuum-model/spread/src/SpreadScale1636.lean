import AdicRootContinuous1636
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
namespace Spread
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
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)
open AdicTor (depth depthD enough later divides)
open AdicTor (Base)
open Rational (Dual)
open Resolution (Cover)
variable {E : Cover V} {S : Base F} {Y : Dual E.K S.H}
open Resolution (Integers)
open Heisenberg (powers_measurable)
variable {Z' : Integers V} {L' : Rational.Line V} {W : Sparse.Sum Z'.G I}
variable {Q : Cosets.Quot (Tor (G:=G)) H}

theorem exists_scale (L : Rational.Line V) (h : Abelian H) (v : Divisible H) (x : Point H) :
    ∃ p : Arrow L.H H, p.val L.mark = x := by
  obtain ⟨Z⟩ := Resolution.integers V
  obtain ⟨r,a⟩ := Z.choose L.swap L.mark
  obtain ⟨t,b⟩ := Z.choose h x
  have s : Compatible L.mark x := by
    intro n e
    have l : n=0 := Classical.byContradiction fun i => L.ne (L.clear _ ⟨n,N.pos i,e⟩)
    rw [l,start]
  obtain ⟨p,j⟩ := Rational.through L.swap h v r t (by
    intro y e
    obtain ⟨i,j,k⟩ := Z.spans y
    have m := congrArg r.val k
    have u := congrArg t.val k
    simp only [delta,r.times,r.pow,r.inverse,a,e,one_mul,r.one] at m
    simp only [delta,t.times,t.pow,t.inverse,b,t.one] at u
    rw [mul_inv_eq_one.mpr (Summands.coincide s (mul_inv_eq_one.mp m)),mul_one] at u
    exact u)
  exact ⟨p,by rw [←a,j,b]⟩

theorem unique_scale (L : Rational.Line V) (h : Abelian H) (c : Clear H)
    (p q : Arrow L.H H) (e : p.val L.mark = q.val L.mark) (x : Point L.H) : p.val x = q.val x := by
  obtain ⟨n,b,i,j,k⟩ := L.spans x
  have a := congrArg p.val k
  have d := congrArg q.val k
  simp only [delta,p.times,p.pow,p.inverse,p.one,e,q.times,q.pow,q.inverse,q.one] at a d
  exact Rational.cancel h c b (mul_right_cancel (a.trans d.symm))

theorem quotient_div (S : Base F) (s : AdicRoot.Stages S.L S.d)
    (q : Cosets.Quot (Tor (G:=S.L.H)) H) : Divisible H := by
  intro n p y
  obtain ⟨x,rfl⟩ := q.onto y
  exact ⟨q.val (s.lift x n),by
    rw [←q.toArrow.pow,eq_comm,q.eq_iff]
    exact s.torsion S.finite_letters x p⟩

end Spread
end Interval
end IU1636.Relative
