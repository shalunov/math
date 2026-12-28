import DerivationLanguage1636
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

/-- Point's multiplicative notation represents addition on the reduct G.
In particular (1 : Point G) denotes the zero of this Lie ring. -/
structure Ring (V : ZFCModel.{0}) where
  G : GroupCode V
  M : V.obj
  comm : ∀ x y, V.mem x G.carrier → V.mem y G.carrier → G.prod x y = G.prod y x
  table : Table V.toSets G.carrier M
  laws : Bracket V.toSets G.carrier G.id G.prod (V.productAt M)

namespace Ring
variable (S' : Ring V)

abbrev space := S'.G.carrier
abbrev code := datum V S'.space S'.G.mul S'.G.id S'.M

theorem lie : Derivation.Lie V.toSets S'.space S'.G.mul S'.G.id S'.G.inv S'.M :=
  ⟨Conjugation.native S'.G,S'.comm,S'.table,S'.laws⟩

def br (x y : Point S'.G) : Point S'.G :=
  ⟨V.productAt S'.M x.v y.v,field_closed S'.table x.mem y.mem⟩

theorem self (x : Point S'.G) : S'.br x x = 1 := Point.ext (S'.laws.1 _ x.mem)

theorem addR (x y z : Point S'.G) : S'.br x (y*z) = S'.br x y * S'.br x z :=
  Point.ext (S'.laws.2 _ _ _ x.mem y.mem z.mem).1
theorem addL (x y z : Point S'.G) : S'.br (x*y) z = S'.br x z * S'.br y z :=
  Point.ext (S'.laws.2 _ _ _ x.mem y.mem z.mem).2.1
theorem jacobi (x y z : Point S'.G) :
    S'.br x (S'.br y z) = S'.br (S'.br x y) z * S'.br y (S'.br x z) :=
  Point.ext (S'.laws.2 _ _ _ x.mem y.mem z.mem).2.2
theorem zeroL (x : Point S'.G) : S'.br 1 x = 1 := by
  have a := S'.addL 1 1 x
  rw [one_mul] at a
  exact mul_left_cancel (a.symm.trans (mul_one _).symm)
theorem zeroR (x : Point S'.G) : S'.br x 1 = 1 := by
  have a := S'.addR x 1 1
  rw [one_mul] at a
  exact mul_left_cancel (a.symm.trans (mul_one _).symm)

theorem anti (x y : Point S'.G) : S'.br x y * S'.br y x = 1 := by
  have e := S'.self (x*y)
  rw [S'.addL,S'.addR,S'.addR,S'.self,S'.self,one_mul,mul_one] at e
  exact e

theorem reverse (q w : Point S'.G) (n : S'.br (S'.br q w) w ≠ 1) :
    S'.br (S'.br w q) w ≠ 1 := by
  intro e
  apply n
  have r := S'.addL (S'.br q w) (S'.br w q) w
  rw [S'.anti,S'.zeroL,e,mul_one] at r
  exact r.symm

theorem derivation {p q r d w : Point S'.G} (u : S'.br d p = 1) (v : S'.br d q = r)
    (t : S'.br d w = 1) (e : S'.br p w = S'.br q w) : S'.br r w = 1 := by
  have h := congrArg (S'.br d) e
  rw [S'.jacobi d p w,S'.jacobi d q w,u,v,t,S'.zeroL,S'.zeroR,S'.zeroR,mul_one,mul_one] at h
  exact h.symm
end Ring

def ringOf {P : V.obj} (h : Derivation.Lie V.toSets X P o I M) : Ring V :=
  ⟨Conjugation.group h.1,M,h.2.1,h.2.2.1,h.2.2.2⟩

end Derivation
end Interval
end IU1636.Relative
