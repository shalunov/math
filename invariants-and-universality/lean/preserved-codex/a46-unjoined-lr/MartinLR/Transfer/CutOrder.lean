import MartinLR.Transfer.Persistence
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

theorem landing_order
    (h : i'≤J.last k)
    (u : Schedule.Before ((J.board k).depth i') ((J.board k).left i')
      (Flow.level c q) (Flow.cell c q i))
    (v : Schedule.Before (Flow.level c q) (Flow.cell c q j)
      ((J.board k).depth j') ((J.board k).left j'))
    (l : i<j) : i'<j' := by
  apply (split_lt _ _).resolve_right
  intro a
  have r : Schedule.Before ((J.board k).depth j') ((J.board k).left j')
      ((J.board k).depth i') ((J.board k).left i') := by
    rcases a with e|b
    · subst j'; exact earlier_eq _ _
    exact earlier_trans (stretch_mono _ (le_of_lt (IU823FO.next _)))
      (((J.known h).2.2.2.2.2 _ b).1)
  exact nlt (earlier_trans v (earlier_trans r u))
    (stretch_lt _ (Sle.mp (split_before _ _ _ _ l)))

theorem keeps_children (p : Branches J k c x t a)
    (h : Active C c x i) (g : Active C c x j) (l : i<j) (r : N M) : Kept r (a i) (a j) := by
  obtain ⟨i',q,u,m,b,_,v⟩ := landing J (p i h).2
  obtain ⟨j',q',u',m',b',v',_⟩ := landing J (p j g).2
  rw [branchDepth,branchLeft] at v v'
  have y := ((J.known q').2.2.2.2.2 i' (landing_order J q v v' l)).2.2
  have w := monotone C u u' (by
    rw [counter,ite_eq_right (fun e => nz (m.symm.trans e)),counter,ite_eq_right (fun e => nz (m'.symm.trans e))]
    exact y) r
  rw [data,ite_eq_right (fun e => nz (m.symm.trans e)),data,ite_eq_right (fun e => nz (m'.symm.trans e))] at w
  exact ⟨(unchanged r b').1 ∘ w.1 ∘ (unchanged r b.symm).1,
    (unchanged r b').2 ∘ w.2 ∘ (unchanged r b.symm).2⟩

def lower (C : Course M) (c y : N M) := pred (lo (pred (C.δ (Walk.key c y))))
def upper (C : Course M) (c y : N M) := hi (pred (C.δ (Walk.key c y)))

theorem picked (l : Cut.Limit C.K (cutOf c)) (y : N M) :
    Cut.Pick C.K (cutOf c) (look (ledger y)) (lo (ledger y)) (lower C c y) ∧
    Cut.below C.K (cutOf c) (upper C c y) ∧ Cut.Last C.K (S (upper C c y)) (lower C c y) := by
  rcases C.impl.dispatch.get c y with h|⟨_,p,_⟩|⟨_,ρ,ξ,u,v,g,q⟩
  · exact ((dispatch_limit l y).1 h.2).elim
  · exact (Cut.no_both p l).elim
  simp only [lower,upper,q,pred_s,lo_cp,hi_cp]
  exact ⟨u,v,g⟩

theorem upper_le (l : Cut.Limit C.K (cutOf c)) (p : ∀ r, saved r x → saved r y) :
    upper C c x=upper C c y ∨ Hyp.Lt C.K (upper C c x) (upper C c y) := by
  obtain ⟨a,_,b⟩ := picked l x
  obtain ⟨s,_,e⟩ := picked l y
  have m : ¬Hyp.Lt C.K (lower C c y) (lower C c x) := by
    intro z
    apply a.2 _ z
    refine ⟨s.1.1,s.1.2.1,fun i h g => ?_⟩
    obtain ⟨j,k,u⟩ := p _ ⟨i,h,rfl⟩
    rw [←u] at g ⊢
    exact s.1.2.2 _ k g
  apply (or_assoc.mpr (Cut.linear C.order _ _)).resolve_right
  intro z
  apply b.2 _ (Cut.before.mpr z)
  rcases (or_assoc.mpr (Cut.linear C.order _ _)).resolve_right m with d|d
  · rw [d];exact Cut.before.mp e.1
  exact Cut.lt_trans C.order d (Cut.before.mp e.1)

theorem ordered (l : Cut.Limit C.K (cutOf c)) (p : Branches J k c x t a)
    (h : Active C c x i) (g : Active C c x j) (b : i≤j) :
    upper C c (a i)=upper C c (a j) ∨ Hyp.Lt C.K (upper C c (a i)) (upper C c (a j)) := by
  rcases b with rfl|b
  · exact .inl rfl
  exact upper_le l (fun r => (keeps_children J p h g b r).1)

end Book
end Visits
end MartinLR.Transfer

