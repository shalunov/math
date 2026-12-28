import DerivationView1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

namespace View
variable {R' : Ring V} {φ : V.obj → V.obj → Point R'.G}
variable (c' : View R' Y d I μ φ)
include c'

theorem bracket : Derivation.Bracket V.toSets Y d (μ V.one) (μ V.empty) := by
  constructor
  · intro x a
    apply c'.ext (c'.mul a a) c'.zero
    intro i t
    rw [c'.atMul t a a,c'.atZero t,R'.self]
  intro x y z a b c
  refine ⟨?_,?_,?_⟩
  · apply c'.ext (c'.mul a (c'.add b c)) (c'.add (c'.mul a b) (c'.mul a c))
    intro i t
    rw [c'.atMul t a (c'.add b c),c'.atAdd t b c,c'.atAdd t (c'.mul a b) (c'.mul a c),
      c'.atMul t a b,c'.atMul t a c,R'.addR]
  · apply c'.ext (c'.mul (c'.add a b) c) (c'.add (c'.mul a c) (c'.mul b c))
    intro i t
    rw [c'.atMul t (c'.add a b) c,c'.atAdd t a b,c'.atAdd t (c'.mul a c) (c'.mul b c),
      c'.atMul t a c,c'.atMul t b c,R'.addL]
  apply c'.ext (c'.mul a (c'.mul b c)) (c'.add (c'.mul (c'.mul a b) c) (c'.mul b (c'.mul a c)))
  intro i t
  rw [c'.atMul t a (c'.mul b c),c'.atMul t b c,
    c'.atAdd t (c'.mul (c'.mul a b) c) (c'.mul b (c'.mul a c)),
    c'.atMul t (c'.mul a b) c,c'.atMul t b (c'.mul a c),c'.atMul t a b,c'.atMul t a c,R'.jacobi]

theorem present :
    ∃ P J N, Derivation.Lie V.toSets Y P d J N ∧ Represents V Y P (μ V.one) ∧
      Represents V Y N (μ V.empty) ∧ ∀ x, V.mem x Y → V.app J x = μ V.two x x := by
  obtain ⟨P,p⟩ := tabulate (binary c'.tern V.one) c'.add
  obtain ⟨N,n⟩ := tabulate (binary c'.tern V.empty) c'.mul
  obtain ⟨J,j,r⟩ := V.func Y Y (fun x => μ V.two x x)
    (binary c'.tern V.two (DF.input V) (DF.input V)) (fun _ t => c'.inv t t)
  have e (x) (a : V.mem x Y) := (ev_map j a).symm.trans (r _ a)
  have g : Conjugation.GroupOn V.toSets Y P d J := by
    refine ⟨p.table,j,c'.zero,((p.semi ⟨_,c'.zero⟩).mpr c'.add_assoc).2.2,?_,?_⟩
    · intro x h
      rw [p.same c'.zero h,p.same h c'.zero,c'.add_comm c'.zero h,c'.add_zero h]
      exact ⟨rfl,rfl⟩
    intro x h
    rw [e _ h,p.same (c'.inv h h) h,p.same h (c'.inv h h),c'.add_comm (c'.inv h h) h,c'.add_inv h]
    exact ⟨rfl,rfl⟩
  refine ⟨P,J,N,⟨g,?_,n.table,?_,?_⟩,p,n,e⟩
  · intro x y a b
    rw [p.same a b,p.same b a,c'.add_comm a b]
  · intro x a
    rw [n.same a a,c'.bracket.1 _ a]
  intro x y z a b c
  rw [p.same b c,p.same a b,n.same b c,n.same a b,n.same a c,
    n.same a (c'.add b c),n.same (c'.add a b) c,
    p.same (c'.mul a b) (c'.mul a c),p.same (c'.mul a c) (c'.mul b c),
    n.same a (c'.mul b c),n.same (c'.mul a b) c,n.same b (c'.mul a c),
    p.same (c'.mul (c'.mul a b) c) (c'.mul b (c'.mul a c))]
  exact c'.bracket.2 _ _ _ a b c

end View
end Derivation
end Interval
end IU1636.Relative
