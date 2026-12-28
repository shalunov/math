import BalanceNull1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

abbrev impulse (a : V.obj) (p : Point G) : Seq G := fun i => Quad.marked (spike a p i)

namespace Letters
variable (s : Letters G)
theorem unmarked {x y : Point G} (h : x = s.b ∧ y = s.c ∨ x = s.b*s.b ∧ y = s.c*s.c) :
    Quad.Fit s (Quad.placed s.basePair (s.br x y)) := by
  have u := s.once s.b s.c
  have v := s.repeated s.b s.c
  have l := s.pair s.b s.c
  refine ⟨l,s.pair _ _,l,s.pair _ _,u,v,?_,?_,rfl,?_,fun _ => rfl⟩
  · change s.br (s.br x y) s.b = 1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact u
    rw [s.twice,s.product _ (s.add l l).1,s.product _ l.1,u,mul_one,mul_one]
  · change s.br (s.br x y) s.c = 1
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v
    rw [s.twice,s.product _ (s.add l l).1,s.product _ l.1,v,mul_one,mul_one]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact s.same_square.symm

theorem clean {x y : Seq G} (h : ∀ i, V.mem i V.omegaTwo →
    (x i = Quad.placed s.b s.b ∧ y i = Quad.placed s.c s.c) ∨
    (x i = Quad.placed s.b (s.b*s.b) ∧ y i = Quad.placed s.c (s.c*s.c))) :
    Null s (action s x y) := by
  constructor
  · intro i hi
    unfold action
    rcases h i hi with ⟨p,q⟩|⟨p,q⟩
    · rw [p,q]; exact s.unmarked (x:=s.b) (y:=s.c) (.inl ⟨rfl,rfl⟩)
    rw [p,q]; exact s.unmarked (x:=s.b*s.b) (y:=s.c*s.c) (.inr ⟨rfl,rfl⟩)
  apply (quiet (s.central s.z_unit)).congr
  intro i hi
  unfold totals action
  rcases h i hi with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q] <;> simp only [Quad.total,mul_inv_cancel,one_mul]

theorem move_mark (a : V.mem i V.omegaTwo) (b : V.mem j V.omegaTwo)
    {x : Point G} (p : s.Layer x) (k : s.br x s.a = 1) :
    Null s (impulse i x * (impulse j x)⁻¹) := by
  have u := s.central s.z_unit
  have l (t r : V.obj) : Quad.Fit s (impulse t x r) := by
    by_cases m : t = r
    · rw [impulse,spike,ite_eq_left m]
      exact ⟨p,u,u,u,s.zero _,s.zero _,s.zero _,s.zero _,k.trans (s.zero _).symm,rfl,fun _ => rfl⟩
    rw [impulse,spike,ite_eq_right m]
    exact Quad.Fit.unit s
  refine ⟨fun w _ => (l i w).mul (l j w).inv,(s.plane.diff a b p).congr ?_⟩
  intro w _
  change _ = ((impulse i x w)*(impulse j x w)⁻¹).total
  rw [(l i w).total_mul (l j w).inv,(l j w).total_inv]
  simp only [Quad.total,inv_one,mul_one]

abbrev discrepancy := s.br s.markB s.c * s.br s.b s.markC

theorem marked (a : V.mem i V.omegaTwo) : ¬ Null s (impulse i s.discrepancy) := by
  intro h
  apply detect (s.central s.z_unit) (s.add (s.pair s.markB s.c) (s.pair s.b s.markC)) s.observed a
  apply h.2.congr
  intro j _
  simp only [totals,Quad.total,inv_one,mul_one]
end Letters

end Balance
end Interval
end IU1636.Relative
