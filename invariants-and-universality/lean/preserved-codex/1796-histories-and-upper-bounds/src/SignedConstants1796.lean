import PrincipalArithmetic1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {S f m L A z : M.obj}

theorem unit_sum (M : ZFCModel.{0}) :
    (unitRadius M).sum (unitRadius M) (twoRadius M) := by
  obtain ⟨D,p⟩ := M.cartesian M.one M.one
  obtain ⟨T,r⟩ := M.cartesian M.two M.one
  have e := singleton_product_cardinal p
  have v := finite_of_le (small_of_equinum e) (unitRadius M).numNat
  obtain ⟨X,_,k⟩ := finite_tagged_sum v v
  have t : Tagged M M.one M.one T := by
    intro i
    rw [r]
    constructor
    · rintro ⟨a,b,h,j,rfl⟩
      rcases (M.mem_succ _ _).mp h with g|rfl
      · exact .inl ⟨_,j,by rw [one_index g]⟩
      exact .inr ⟨_,j,rfl⟩
    rintro (⟨_,q,rfl⟩|⟨_,q,rfl⟩)
    · exact ⟨_,_,(M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))),q,rfl⟩
    exact ⟨_,_,(M.mem_succ _ _).mpr (.inr rfl),q,rfl⟩
  obtain ⟨_,j⟩ := M.cartesian M.one M.two
  exact ⟨D,D,X,D,p,p,k,p,equinum_transitive (tagged_equinum k t e e)
    (equinum_transitive (flip_card r j) (singleton_product_cardinal j)),e⟩

theorem Principal.constants {T U} {u v : MagnitudeCut s} (p : Tables M s.Q T U)
    (h : Principal (reciprocal (twoRadius M)) u) (k : Principal (twoRadius M) v) :
    (1 : MagnitudeCut s)+1 = v ∧ u+u = 1 := by
  have i := Principal.one s
  have e := (i.add i (unit_sum M)).equal k (radius_self _) (radius_self _)
  obtain ⟨r,j⟩ := times_exists (reciprocal (twoRadius M)) (twoRadius M)
  have g := (h.mul p k j).equal i j.unit_cancel.2 j.unit_cancel.1
  rw [← e,Lean.Grind.Semiring.left_distrib,Lean.Grind.Semiring.mul_one] at g
  exact ⟨e,g⟩

theorem RealLine.exponent (o : RealLine s S f m L) (abs : Magnitude M S s.R A)
    (t : MagnitudeCut s) (hz : M.mem z S)
    (lt : M.atPair L (positiveCode t) z) (ne : z ≠ positiveCode t) :
    M.mem (M.app A z) s.R ∧ M.sub (M.app A z) t.obj ∧ M.app A z ≠ t.obj ∧
    z = M.ordered M.empty (M.app A z) := by
  obtain ⟨b,rfl⟩ := (o.order.2 _ _ ((positive_rep t).mem o.signed) hz).mp lt
  rw [o.pos_add] at ne hz ⊢
  have h := abs.2 _ _ _ hz (show positiveCode (t+b) = M.ordered M.empty (t+b).obj from rfl)
  rw [h]
  exact ⟨(t+b).valid,val_left _ _,fun k => ne (congrArg positiveCode (MagnitudeCut.unique k)),rfl⟩

end IU1796.History
