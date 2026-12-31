import Directed.Positions
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

set_option maxHeartbeats 120000
namespace Design
variable {d : Design M} {I : M.obj} {s₀ : Seed M} {F : Obs M}

theorem tuple_upper (v : d.Valid s₀) (e : d.root s₀ = R) (l : TLe P s₀.base)
    (p : degree (join s₀.base (join P R)) = degree T) :
    degree s₀.tuple = degree (join T s₀.chart) := by
  subst R
  refine Eq.trans ?_ (join_eq_degree p (rfl : degree s₀.chart = _))
  apply (degree_eq _ _).mpr
  have a := implement_le v.1
  have b := implement_le v.2.1
  exact ⟨join_le ((join_l _ _).trans (join_l _ _))
    (join_le (b.trans (((join_r _ _).trans (join_r _ _)).trans (join_l _ _))) (join_r _ _)),
    join_le (join_le (join_l _ _) (join_le (l.trans (join_l _ _))
      (a.trans ((join_l _ _).trans (join_r _ _))))) ((join_r _ _).trans (join_r _ _))⟩

theorem Good.fiber (h : High J P C) (p : TLe C B) (q : inFiber J B (join P R) T (entry M I i))
    (w : d.Good J F R (d.batch I R Z i)) (k) :
    inFiber J B (join P R) (join T (Program.readout Z d.bits)) (d.retained I R Z i k) := by
  obtain ⟨l,e,_⟩ := w.retains k
  let a := d.batch I R Z i
  have u : TLe P a.base := h.1.trans (p.trans q.1)
  have t := tuple_upper (s₀:=a) w.2.1 w.2.2.1 u q.2.2
  refine ⟨q.1.trans l,e.trans q.2.1,?_⟩
  have rootEq : degree (join P R) = degree (join P (d.root a)) :=
    congrArg (fun x => degree (join P x)) w.2.2.1.symm
  refine (join_eq_degree (rfl : degree (d.retained I R Z i k) = _) rootEq).trans ?_
  refine Eq.trans ?_ t
  rw [retained]
  split
  · rw [saved_left]
    exact Chart.left_upper w.2.1 u _
  rw [saved_right]
  exact (Classical.choice w.1).right_upper w.2.1 u _

end Design
end Directed
