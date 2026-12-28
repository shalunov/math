import ExponentsAbelian1636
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

theorem multiple_zero (a p : V.N) (hp : 0 < p) : fraction (a*p) p = fraction (0 : V.N) 1 := by
  apply (same hp zero_lt_one).mpr
  refine ⟨0,a,?_⟩
  simp

namespace Chart
variable (C : Chart V)

theorem sumCommon {a b p : V.N} (hp : 0 < p) :
    C.sum (fraction a p) (fraction b p) = fraction (a+b) p := by
  rw [C.sumEq hp hp]
  apply (same (mul_pos hp hp) hp).mpr
  exact Cross.exact_value (by rw [←add_mul,mul_assoc])

theorem elem (u : V.mem x C.U) : ∃ a p : V.N, 0 < p ∧ x = fraction a p :=
  ⟨_,_,bot_pos _ _,(C.read u).symm⟩

theorem addition : Addition V C.U (fraction (0 : V.N) 1) C.sum := by
  refine ⟨C.sumD,fun _ _ _ _ => C.mem _ _ (mul_pos (bot_pos _ _) (bot_pos _ _)),?_,
    fun _ _ _ _ => C.swap _ _,C.mem _ _ zero_lt_one,?_,?_⟩
  · intro x y z u v w
    obtain ⟨a,p,hp,rfl⟩ := C.elem u
    obtain ⟨b,q,hq,rfl⟩ := C.elem v
    obtain ⟨c,r,hr,rfl⟩ := C.elem w
    rw [C.sumEq hp hq,C.sumEq hq hr,C.sumEq (mul_pos hp hq) hr,C.sumEq hp (mul_pos hq hr)]
    rw [add_mul,add_mul,mul_assoc,add_assoc]
    congr 1
    · apply congrArg (fun t => a * (q * r) + t)
      congr 1 <;> ac_rfl
    · exact mul_assoc _ _ _
  · intro x u
    obtain ⟨a,p,hp,rfl⟩ := C.elem u
    rw [C.sumEq hp zero_lt_one,mul_one,zero_mul,add_zero,mul_one]
  intro x u
  obtain ⟨a,p,hp,rfl⟩ := C.elem u
  obtain ⟨k,rfl⟩ := (N.pred p).resolve_left hp.ne'
  refine ⟨_,C.mem (a*k) _ hp,?_⟩
  rw [C.sumCommon hp,add_comm,←N.mulS,multiple_zero _ _ hp]
end Chart

structure Circle (V : ZFCModel.{0}) where
  G : GroupCode V
  count : V.AtMost G.carrier V.omega
  swap : Abelian G
  unit : G.id = fraction (0 : V.N) 1
  mem : ∀ (a p : V.N), 0 < p → V.mem (fraction a p) G.carrier
  repr : ∀ x : Point G, ∃ a p : V.N, 0 < p ∧ x.v = fraction a p
  plus : ∀ (a b p : V.N), 0 < p →
    G.prod (fraction a p) (fraction b p) = fraction (a+b) p

theorem circle (V : ZFCModel.{0}) : Nonempty (Circle V) := by
  obtain ⟨C⟩ := chart V
  obtain ⟨M,I,h,m⟩ := C.addition.table
  refine ⟨Conjugation.group h,C.count,C.addition.comm h m,rfl,C.mem,?_,?_⟩
  · intro x
    exact ⟨_,_,bot_pos _ _,(C.read x.mem).symm⟩
  intro a b p hp
  exact (m.same (C.mem a p hp) (C.mem b p hp)).trans (C.sumCommon hp)

namespace Circle
variable (T : Circle V)
def mark (a p : V.N) (h : 0 < p) : Point T.G := ⟨_,T.mem a p h⟩

theorem zero (p : V.N) (hp : 0 < p) : T.mark 0 p hp = 1 := by
  apply Point.ext
  exact ((same hp zero_lt_one).mpr (Cross.exact_value (by rw [zero_mul,zero_mul]))).trans T.unit.symm

theorem plus_mark (a b p : V.N) (h : 0 < p) :
    T.mark a p h * T.mark b p h = T.mark (a+b) p h := Point.ext (T.plus _ _ _ h)

theorem repeat_mark (a p : V.N) (h : 0 < p) (n : V.N) :
    power (T.mark a p h) n = T.mark (a*n) p h := by
  refine N.ind (P:=fun i => power (T.mark a p h) i = T.mark (a*i) p h) ?_ ?_ ?_ n
  · apply IU16410.DP.eqG
    · expo1636
    exact fractionD ((DN.const _ a).mul (DN.read (DF.input V))) (DN.const _ p)
  · rw [start,mul_zero,T.zero]
  intro i ih
  rw [step,ih,T.plus_mark,N.mulS]
end Circle

end Exponents
end Interval
end IU1636.Relative
