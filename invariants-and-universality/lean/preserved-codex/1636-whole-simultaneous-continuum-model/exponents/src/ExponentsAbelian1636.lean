import ExponentsCircle1636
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
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

def Abelian (G : GroupCode V) := ∀ a b : Point G, a*b = b*a

structure Addition (V : ZFCModel.{0}) (X o : V.obj) (μ : V.obj → V.obj → V.obj) : Prop where
  internal : Binary V μ
  closed : OnSet V X μ
  assoc : Assoc V X μ
  swap : ∀ ⦃x y⦄, V.mem x X → V.mem y X → μ x y = μ y x
  mem : V.mem o X
  zero : ∀ ⦃x⦄, V.mem x X → μ x o = x
  neg : ∀ ⦃x⦄, V.mem x X → ∃ y, V.mem y X ∧ μ x y = o

variable {μ : V.obj → V.obj → V.obj}

theorem Addition.table (h : Addition V X o μ) :
    ∃ M I, Conjugation.GroupOn V.toSets X M o I ∧ Represents V X M μ := by
  obtain ⟨M,m⟩ := tabulate h.internal h.closed
  obtain ⟨r,a⟩ := V.defineRel X X (fun x y => μ x y = o)
    (DP.eq (h.internal DF.here1 (DF.here _)) (DF.const _ _))
  obtain ⟨I,i,t⟩ := select a (fun _ e => h.neg e)
  refine ⟨M,I,⟨m.table,i,h.mem,?_,?_,?_⟩,m⟩
  · intro x y z u v w
    rw [m.same u v,m.same v w,m.same (h.closed u v) w,m.same u (h.closed v w),h.assoc u v w]
  · intro x u
    rw [m.same h.mem u,m.same u h.mem,h.swap h.mem u,h.zero u]
    exact ⟨rfl,rfl⟩
  intro x u
  have w := (i.2 _ u).1
  rw [m.same w u,m.same u w,h.swap w u]
  exact ⟨t x u,t x u⟩

theorem Addition.comm (h : Addition V X o μ)
    (u : Conjugation.GroupOn V.toSets X M o I) (m : Represents V X M μ) :
    Abelian (Conjugation.group u) := by
  intro x y
  apply Point.ext
  exact (m.same x.mem y.mem).trans ((h.swap x.mem y.mem).trans (m.same y.mem x.mem).symm)

namespace Chart
variable (C : Chart V)

def sum (x y : V.obj) :=
  fraction (topN V (V.ev C.I x) * botN V (V.ev C.I y) +
    topN V (V.ev C.I y) * botN V (V.ev C.I x)) (botN V (V.ev C.I x) * botN V (V.ev C.I y))

theorem sumD : Binary V C.sum := by
  intro _ _ a b u v
  have h := (DF.const _ C.I).ev u
  have g := (DF.const _ C.I).ev v
  exact fractionD (((topD h).mul (botD g)).add ((topD g).mul (botD h)))
    ((botD h).mul (botD g))

theorem swap (x y : V.obj) : C.sum x y = C.sum y x := by
  unfold sum
  rw [add_comm,mul_comm (botN V (V.ev C.I x))]

theorem sumEq {a b p q : V.N} (hp : 0 < p) (hq : 0 < q) :
    C.sum (fraction a p) (fraction b q) = fraction (a*q+b*p) (p*q) := by
  have dx := bot_pos V (V.ev C.I (fraction a p))
  have dy := bot_pos V (V.ev C.I (fraction b q))
  have xx := (same dx hp).mp (C.read (C.mem a _ hp))
  have yy := (same dy hq).mp (C.read (C.mem b _ hq))
  apply (same (mul_pos dx dy) (mul_pos hp hq)).mpr
  apply Cross.trans (xx.plus _ _) _ (mul_pos hp dy)
  rw [add_comm,mul_comm p,add_comm (a*q),mul_comm p]
  exact yy.plus _ _

theorem cases {P : V.obj → Prop} (h : V.mem x C.U)
    (f : ∀ a p : V.N, 0 < p → P (fraction a p)) : P x := by
  rw [←C.read h]
  exact f _ _ (bot_pos _ _)

end Chart

end Exponents
end Interval
end IU1636.Relative
