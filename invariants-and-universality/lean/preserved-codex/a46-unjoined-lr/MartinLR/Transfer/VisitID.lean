import MartinLR.Transfer.Counter
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
namespace Visits
variable {K X w U Z D : Real M} {e i j z k t x v r : N M} {C : Course M} {a b : Fn M}

def Visit (J : Journal C U e) (i k j : N M) :=
  lo (C.O.run (atRoot J k) j)=1 ∧ counter (C.O.run (atRoot J k) j)=i

theorem active (C : Course M) : C.O.Effective C.o := C.run

theorem root_count (J : Journal C U e) (k : N M) :
    counter (atRoot J k) = lo (J.states k) := by
  rw [atRoot,visit_count,Board.initial,prepare,lo_cp]
  rfl

theorem absorbed (C : Course M) (x t : N M) : C.O.run (done x 0) t = done x 0 := by
  apply IU823FO.D.ind (r:=fun t => C.O.run (done x 0) t = done x 0) _ _ _ t
  · exact (Ops.runD (active C) (Num.const _) (Num.norm (V.root M))).eq (Num.const _)
  · exact Ops.start (active C) _
  intro n ih
  rw [Ops.more (active C),ih,Ops.done_eq,Ops.pop,lo_zero,ite_eq_right (Ne.symm nz)]

theorem visit_exists (J : Journal C (join w X) e) (p : 0<i) :
    ∃ k j, Visit J i k j := by
  obtain ⟨k,b,q⟩ := Machine.least (P:=fun k => i<lo (J.states k))
    ((Num.const i).lt ((FnV.fixed J.statesPC.left.1).call (Num.norm (V.root M))))
    ⟨i,Sle.mp (J.increments i)⟩
  rcases casesN k with rfl|⟨k,rfl⟩
  · rw [Journal.states,series_zero J.compiled C.active.power,Walk.origin,lo_cp] at b
    exact (nlt (Sle.mpr p) b).elim
  obtain ⟨n,d⟩ : ∃ n, C.O.run (atRoot J k) n=done (J.output k) 0 := J.runs _ _
  refine ⟨k,find C (x:=atRoot J k) (t:=n) ?_ ?_⟩
  · rw [root_count]
    exact (total _ _).resolve_right (q k (next _))
  rw [d,done_count]
  rwa [J.next,finish,lo_cp] at b

variable {J : Journal C (join w X) e} {a b : N M}

theorem Visit.low (h : Visit J i k j) : lo (J.states k) ≤ i := by
  have u := increase C (atRoot J k) (zle j)
  rwa [Ops.start (active C),root_count,h.2] at u

theorem Visit.later (h : Visit J i k j) (l : j<a) : i < counter (C.O.run (atRoot J k) a) := by
  have u := increase C (atRoot J k) (Sle.mpr l)
  rw [Ops.more (active C),change,ite_eq_left h.1,h.2] at u
  exact Sle.mp u

theorem Visit.high (h : Visit J i k j) : i < lo (J.states (S k)) := by
  obtain ⟨n,d⟩ : ∃ n, C.O.run (atRoot J k) n=done (J.output k) 0 := J.runs _ _
  rcases total n j with l|l
  · obtain ⟨u,hj⟩ := apart l
    have t := h.1
    rw [show j=n+u from hj,Ops.follow (active C),d,absorbed,done,lo_cp] at t
    exact (nz t.symm).elim
  have v := h.later l
  rw [d,done_count] at v
  rwa [J.next,finish,lo_cp]

theorem Visit.before (h : Visit J i k j) (g : Visit J t a b) (l : k<a) : i<t :=
  tll h.high (ll (Cut.growing (f:=fun i => lo (J.states i)) J.statesPC.left.1
    (fun x _ => le_of_lt (llt (J.start_grade x) (J.ends_grade x))) (refl _) (Sle.mpr l)) g.low)

theorem Visit.unique (h : Visit J i k j) (g : Visit J i a b) : k=a ∧ j=b := by
  have u : k=a := by
    rcases total k a with (r|r)|r
    · exact r
    · exact (nlt (refl _) (h.before g r)).elim
    exact (nlt (refl _) (g.before h r)).elim
  subst a
  refine ⟨rfl,?_⟩
  rcases total j b with (r|r)|r
  · exact r
  · exact (nlt (Or.inl g.2) (h.later r)).elim
  exact (nlt (Or.inl h.2) (g.later r)).elim

end Visits
end MartinLR.Transfer
