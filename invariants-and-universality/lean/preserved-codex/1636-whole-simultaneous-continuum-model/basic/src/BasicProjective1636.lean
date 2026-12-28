import BasicSubgroup1636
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
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}

open Heisenberg (Exponent)

theorem exponent (q : Cosets.Quot (multiples G n) H) (x : Point H) : power x n = 1 := by
  obtain ⟨y,rfl⟩ := q.onto x
  rw [←q.toArrow.pow,q.kernel]
  exact ⟨y,rfl⟩

theorem preimage (q : Cosets.Quot (multiples G n) H) (g : Abelian G) (c : Clear G) (u : 0 < n)
    (b : Formula F) (h : Plane F) (a : ∀ x, Defined F x) (e : Exponent D n)
    (x : Point H) : ∃ y, F x y ∧ Compatible x y := by
  obtain ⟨i,p⟩ := (trivial H).period x
  obtain ⟨j,l⟩ := p.2 n (exponent q x)
  have t := (factor_nonzero u l).1
  obtain ⟨v,rfl⟩ := q.onto x
  have m : q.val (power v i) = 1 := (q.toArrow.pow v i).trans p.1
  obtain ⟨z,w⟩ := (q.kernel _).mp m
  rw [l,mul_comm i,Exponents.mul] at w
  have r : power (q.val z) j = q.val v :=
    (q.toArrow.pow _ _).symm.trans (congrArg q.val (Rational.cancel g c t w))
  obtain ⟨y,f⟩ := a (q.val z)
  refine ⟨power y j,r ▸ h.pow b f j,?_⟩
  intro k d
  obtain ⟨s,rfl⟩ := p.2 k d
  rw [Exponents.mul,←Exponents.mul y,mul_comm j,←l,e,Exponents.unit]

theorem projective (q : Cosets.Quot (multiples G n) H) (g : Abelian G) (c : Clear G) (u : 0 < n)
    (w : Abelian H) (d : Abelian D)
    (b : Formula F) (h : Plane F) (a : ∀ x, Defined F x) (e : Exponent D n) :
    ∃ p : Arrow H D, ∀ x, F x (p.val x) := by
  obtain ⟨I,v⟩ := bounded_group w u (exponent q)
  obtain ⟨f,_,r⟩ := Guest.family H.carrier
    (P:=fun i y => F (Point.read H i) y ∧ Compatible (Point.read H i) y)
    (by
      intro _ _ _ _ i x
      apply DP.both (b (DG.read i) x)
      apply DP.allN
      exact (IU16410.DP.eqG (internal_power (DG.read i.up) (DN.read (DF.here _)))
        (DG.const _ _)).imp (IU16410.DP.eqG (internal_power x.up (DN.read (DF.here _))) (DG.const _ _)))
    (fun i _ => preimage q g c u b h a e (Point.read H i))
  let φ (x : Point H) := Point.read D (V.ev f x.v)
  have t (x : Point H) : F x (φ x) ∧ Compatible x (φ x) := by
    have z := r _ x.mem
    rwa [Point.read_v] at z
  obtain ⟨p,o⟩ := Summands.assign w d v (φ:=φ)
    (fun x => DG.read ((DF.const _ _).ev x.val)) (fun _ _ => (t _).2)
  have l : Cyclic.Group (fun x => F x (p.val x)) := by
    refine ⟨fun x => b x (p.df x),by simp only [p.one];exact h.1,?_,?_⟩
    · intro x y s r
      rw [p.times]
      exact h.2.1 _ _ _ _ s r
    intro x s
    rw [p.inverse]
    exact h.2.2 _ _ s
  exact ⟨p,fun x => hull_le l (fun y k => by simp only [o y k];exact (t y).1) x (v.2.2.2 _ True.intro)⟩
end Basic
end Interval
end IU1636.Relative
