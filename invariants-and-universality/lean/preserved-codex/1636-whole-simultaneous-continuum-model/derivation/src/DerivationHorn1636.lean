import DerivationRing1636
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

abbrev bracket (V : ZFCModel.{0}) (H x y : V.obj) := V.ev (res V H) (V.ordered x y)

def checks (V : ZFCModel.{0}) : TestsAt V where
  tuples H := eight V (hard V H)
  zero H x y := bracket V H (c₀ V y) (P₀ V x) = arg V H
  one H y z := bracket V H (c₀ V y) (Z₁ V z) = W₀ V z ∧ bracket V H (c₀ V y) (U₀ V z) = arg V H
  test H x z d := bracket V H (P₀ V x) (U₀ V d) = bracket V H (Z₁ V z) (U₀ V d) ∧
    bracket V H (W₀ V z) (U₀ V d) ≠ arg V H
  dom := by
    intro _ _ _ h
    exact sqDF V (sqDF V (sqDF V (hardDF V h)))
  d0 := by
    intro _ _ _ _ _ h x y
    exact DP.eq ((resDF V h).ev ((softDF V (fieldDF V true y)).ordered (hardDF V (fieldDF V false x))))
      (argDF V h)
  d1 := by
    intro _ _ _ _ _ h y z
    have l := resDF V h
    have a := softDF V (fieldDF V true y)
    have b := fieldDF V false z
    have k := hardDF V (fieldDF V true z)
    exact (DP.eq (l.ev (a.ordered (argDF V b))) (resDF V b)).both
      (DP.eq (l.ev (a.ordered k)) (argDF V h))
  d2 := by
    intro _ _ _ _ _ _ h x z d
    have l := resDF V h
    have p := hardDF V (fieldDF V false x)
    have q := argDF V (fieldDF V false z)
    have r := resDF V (fieldDF V false z)
    have w := hardDF V (fieldDF V true d)
    exact (DP.eq (l.ev (p.ordered w)) (l.ev (q.ordered w))).both
      (DP.eq (l.ev (r.ordered w)) (argDF V h)).neg

namespace Ring
variable (S' : Ring V)

theorem read (a : V.mem x S'.space) (b : V.mem y S'.space) :
    bracket V S'.code x y = (S'.br ⟨x,a⟩ ⟨y,b⟩).v := by
  simp only [bracket,code,res,datum,π₁_pair]
  exact ev_map (table_map.mp S'.table) (pair_mem a b)

theorem excludes : (checks V).Excludes S'.code := by
  intro x y z d hx hy hz hd a b c e
  simp only [checks,code,datum,hard,π₀_pair] at hx hy hz hd
  have p := first (first (first hx))
  have m := second (first (second hy))
  have q := first (second (first hz))
  have r := second (second (first hz))
  have w := first (first (second hd))
  have t : arg V S'.code = S'.G.id := by simp only [arg,code,datum,π₀_pair,π₁_pair]
  simp only [checks] at a b c e
  rw [S'.read m p,t] at a
  rw [S'.read m q] at b
  rw [S'.read m w,t] at c
  rw [S'.read p w,S'.read q w,S'.read r w,t] at e
  exact e.2 (congrArg Point.v (S'.derivation (p:=⟨_,p⟩) (q:=⟨_,q⟩) (r:=⟨_,r⟩) (d:=⟨_,m⟩)
    (w:=⟨_,w⟩) (Point.ext a) (Point.ext b.1) (Point.ext c.2) (Point.ext e.1)))
end Ring

end Derivation
end Interval
end IU1636.Relative
