import MartinLR.Transfer.VisitRoot
import MartinLR.Transfer.ExcludeFirst

/-! The effective alternative derived from the actual ordinal scheduler. -/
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

def Down (D T : Real M) (k : N M) :=
  ∀ j c x t, entry J k j=visit c x t →
    C.δ (Walk.key c x)≠0 → lo (pred (C.δ (Walk.key c x)))=0 →
    Fails J O D T k c →
      let u := Walk.child c (lo x) (C.δ (Walk.key c x))
      entry J k (S j)=visit u (Walk.advance x) t ∧ Fails J O D T k u

def Late (D T : Real M) :=
  ∃ b, ∀ k, b ≤ k → Fails J O D T k (J.board k).top ∧ Down J O D T k ∧
    ∀ i, i ≤ J.last k → Journal.SucceedsAt C.K D O ((J.board k).idAt i)

theorem down (a : entry J k j=visit c x t) (b : C.δ (Walk.key c x)≠0)
    (d : lo (pred (C.δ (Walk.key c x)))=0) :
    entry J k (S j)=visit (Walk.child c (lo x) (C.δ (Walk.key c x))) (Walk.advance x) t := by
  unfold entry at *
  rw [Ops.more (active C),a,Ops.visit_eq,Ops.enter]
  have e : C.O.dispatch=C.δ := rfl
  rw [e,ite_eq_right b,ite_eq_left d]

theorem tail (s : J.Scheduled C.K D T O) (l : ¬∀ n, ∃ i, n<i ∧ Problem J O D T i) :
    Late J O D T := by
  obtain ⟨b,q⟩ := late_roots J O s
  obtain ⟨n,p⟩ := not_forall.mp l
  refine ⟨b+n,fun k v => ?_⟩
  have g := q k (ll (leP _ _) (ll v (le_of_lt (IU823FO.next _))))
  refine ⟨g.1,?_,g.2⟩
  intro j c x t a e d f
  refine ⟨down J a e d,?_⟩
  apply Classical.byContradiction
  intro u
  exact p ⟨lo x,llt (ll (leQ _ _) v) (Sle.mp (ll (J.increments k) (asVisit J a).low)),
    k,j,c,x,t,a,rfl,e,d,f,u⟩

theorem alternatives (y : C.o=IU823FO.bit Y) (s : J.Scheduled C.K D T O) :
    (∃ p, Finite.Implements Y p (report J O) ∧
      ∀ n, ∃ i, n<i ∧ Reports.Defect (Hierarchy.order C.order) (report J O) D T i) ∨ Late J O D T := by
  by_cases h : ∀ n, ∃ i, n<i ∧ Problem J O D T i
  · have v := reportPC J O y
    rw [y] at v
    obtain ⟨p,d⟩ := Finite.compile v
    refine .inl ⟨p,d,fun n => ?_⟩
    obtain ⟨i,l,g⟩ := h n
    exact ⟨i,l,problem_defect J O y g⟩
  exact .inr (tail J O s h)

end Visits
end MartinLR.Transfer
