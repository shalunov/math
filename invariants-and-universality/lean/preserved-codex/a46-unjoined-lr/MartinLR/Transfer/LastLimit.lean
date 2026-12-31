import MartinLR.Transfer.FailurePredicate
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

variable {P : N M → Prop} (y : C.o=IU823FO.bit Y)

def AtLimit (P : N M → Prop) (D T : Real M) (k c x t : N M) :=
  AtCall J k c x t ∧ Processed P t ∧ Cut.Limit C.K (cutOf c) ∧ Fails J O D T k c ∧
    ∀ j, live C.Z (dep c) (Walk.addr c) (Flow.block c (lo x)) j →
      ∃ z, lo x < lo z ∧ AtCall J k (branchAt C c (lo x) j z) z (stackAt C c (lo x) j z t) ∧
        (¬P (cp (lo x) j) → ¬Fails J O D T k (branchAt C c (lo x) j z)) ∧
        ∀ z', lo x < lo z' → AtCall J k (branchAt C c (lo x) j z') z' (stackAt C c (lo x) j z' t) →
          ¬P (cp (lo x) j) → ¬Fails J O D T k (branchAt C c (lo x) j z')

theorem last_limit (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (p : LocalPred M P) (h : Fails J (J.observer H u a y) D T k (J.board k).top)
    (d : Down J (J.observer H u a y) D T k)
    (s : ∀ i, i≤J.last k → Journal.SucceedsAt C.K D (J.observer H u a y) ((J.board k).idAt i)) :
    ∃ c x t, AtLimit J (J.observer H u a y) P D T k c x t := by
  obtain ⟨_,⟨c,x,t,rfl,v,z,f⟩,m⟩ := last_bad J _ y p h
  have b := no_leaf J H u a y v s f
  have e : lo (pred (C.δ (Walk.key c x))) ≠ 0 := by
    intro g
    obtain ⟨j,r⟩ := v.1
    have q := d j c x t r b g f
    exact m _ (IU823FO.next (lo x)) ⟨_,_,_,lo_cp _ _,next_call J v b g,z,q.2⟩
  have l : Cut.Limit C.K (cutOf c) := by
    rcases C.impl.dispatch.get c x with v|⟨_,_,a⟩|u
    · exact (b v.2).elim
    · rw [a,pred_s,lo_cp] at e
      exact (e rfl).elim
    exact u.1
  refine ⟨c,x,t,v,z,l,f,fun j r => ?_⟩
  obtain ⟨y,q,g⟩ := child_call J v l r
  exact ⟨y,q,g,fun a e => m _ q ⟨_,_,_,rfl,g,(child_processed C _ _).mpr ⟨a,z⟩,e⟩,
    fun _ q' g' a e => m _ q' ⟨_,_,_,rfl,g',(child_processed C _ _).mpr ⟨a,z⟩,e⟩⟩

theorem late_limits (H : Catalogue w) (u : TLe (join w X) Y) (a : TLe A₀ Y)
    (h : Late J (J.observer H u a y) D T) :
    ∃ b, ∀ k, b≤k → ∀ P, LocalPred M P →
      ∃ c x t, AtLimit J (J.observer H u a y) P D T k c x t := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,fun k v P p => ?_⟩
  obtain ⟨r,q,s⟩ := h k v
  exact last_limit J y H u a p r q s

end Visits
end MartinLR.Transfer
