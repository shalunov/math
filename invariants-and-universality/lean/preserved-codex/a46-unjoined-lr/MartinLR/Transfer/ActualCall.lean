import MartinLR.Transfer.LeafSuccess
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
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

def AtCall (k c x t : N M) :=
  C.O.Reaches (atRoot J k) (visit c x t) ∧
  Deep C.K (J.board k).baseDepth (J.board k).exp (J.board k).ht c ∧
  Walk.addr c ≤ Cubical.rank C.Z (dep c) ∧
  (J.board k).Prior (dep c) (Walk.addr c) x (C.P.go (visit c x t))

theorem root_call (k : N M) : AtCall J k (J.board k).top (J.board k).initial 0 :=
  ⟨⟨0,Ops.start C.run _⟩,(J.board k).rootDeep,.inl (root_ends (J.atRoot _) _),
    (J.board k).startHere⟩

theorem callD {I V B : Γ → N M} (k : N M) (c : Num A I) (x : Num A V) (t : Num A B) :
    IU823FO.D A (fun z => AtCall J k (I z) (V z) (B z)) := by
  have w := (Num.const (1:N M)).cp (c.cp (x.cp t))
  exact (Ops.reachesD C.run (Num.const _) w).and ((deepD _ _ _ _ c).and
    ((c.hi.hi.hi.lo.le (rankD (RV.const _) c.hi.hi.lo)).and
      ((J.board k).priorD c.hi.hi.lo c.hi.hi.hi.lo x ((FnV.fixed C.active.go.1).call w))))

theorem call_bound (v : AtCall J k c x t) :
    lo (J.states k) ≤ lo x ∧ lo x < lo (J.states (S k)) := by
  obtain ⟨_,r⟩ := v.1
  exact ⟨(asVisit J r).low,(asVisit J r).high⟩

theorem leaf_position (v : AtCall J k c x t) (l : C.δ (Walk.key c x)=0) :
    ∃ i, i≤J.last k ∧ (J.board k).V i=visit c x t ∧ cutOf c=S 0 := by
  obtain ⟨_,_,_,i,h,p⟩ := v
  rw [C.haltVisit l] at h
  have a : i ≤ J.last k := (total _ _).resolve_right
    (fun b => ne_of_lt (p.2.2.2 _ b).2.1 (J.transcript k).1.2.1)
  refine ⟨i,a,h,?_⟩
  rcases C.impl.dispatch.get c x with g|⟨_,_,u⟩|⟨_,_,_,_,_,_,u⟩
  · exact g.1
  · exact (sn _ (u.symm.trans l)).elim
  exact (sn _ (u.symm.trans l)).elim

theorem no_leaf (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t)
    (s : ∀ i, i ≤ J.last k → Journal.SucceedsAt C.K D (J.observer H u a y) ((J.board k).idAt i))
    (f : Fails J (J.observer H u a y) D T k c) : C.δ (Walk.key c x) ≠ 0 := by
  intro l
  obtain ⟨i,b,p,z⟩ := leaf_position J v l
  have g : labelAt J k i=c := (Board.data_fields p).2.2.2.2
  rw [←g] at f z
  exact leaves J H u a y b z (s i b) T f

theorem next_call (v : AtCall J k c x t)
    (b : C.δ (Walk.key c x)≠0) (d : lo (pred (C.δ (Walk.key c x)))=0) :
    AtCall J k (Walk.child c (lo x) (C.δ (Walk.key c x))) (Walk.advance x) t := by
  obtain ⟨⟨j,w⟩,g,q,h⟩ := v
  have sm := C.impl.next.step C.goStep (visitTick _ _ _ c x t)
  rw [Replay.descend,ite_eq_right b,ite_eq_left d] at sm
  rw [sm] at h
  have l : Cut.Last C.K (cutOf c) (hi (pred (C.δ (Walk.key c x)))) := by
    rcases C.impl.dispatch.get c x with u|⟨_,p,e⟩|⟨_,_,_,_,_,_,e⟩
    · exact (b u.2).elim
    · rw [e,pred_s,hi_cp];exact p
    rw [e,pred_s,lo_cp] at d
    exact (sn _ d).elim
  refine ⟨⟨_,down J w b d⟩,g.child C.order l _,?_,?_⟩
  · simpa only [Walk.child,Walk.node,Walk.addr,dep,lo_cp,hi_cp] using q
  have a := Board.forward (earlier_eq _ _) (advancing x) h
  simpa only [Walk.child,Walk.node,Walk.addr,dep,lo_cp,hi_cp] using a

end Visits
end MartinLR.Transfer
