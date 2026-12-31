import MartinLR.Transfer.Hierarchy
import MartinLR.Transfer.FirstAlternative

/-! The first-alternative receiver for a closed family selected
before the base oracle. The reports and candidate guess programs
may be chosen after the first minimization. -/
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


open MartinLR.Hyp
open Pool Hierarchy

variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}

theorem affine_receiver (ad : AD M) (h : Full K) (d : InModel G) (c : Compact G) :
    ∃ base, ∀ x, TLe base x →
      (∀ r, ∃ a t, Marks.Minimum (joined K) (G x r) (join a t) ∧
        MartinLof (join x r) (join a t)) →
      ∃ a, RandomMinimum x a ∧ degree (join x a) = degree (jump x) ∧
        (∃ t, Marks.RandomMark x (joined K) (join a t)) ∧
        ∀ k, Computes (bit (join x a)) k → SignStream.Increasing k →
          ∃ z, MartinLof (join x a) z ∧ ∀ f, Inside f → Positive (fun r =>
            ¬RR.Internal.Joint.JointOpen x 0 r ∧
            MartinLof (join (join x a) z) r ∧ MartinLof (join (join x a) r) z ∧
            RandomMinimum (join x r) a ∧
            degree (join (join x a) r) = degree (jump (join x r)) ∧
            ∃ y, Marks.Minimum (joined K) (G x r) (join a y) ∧
              MartinLof (join x r) (join a y) ∧ MartinLof (join (join x a) r) y ∧
              Affine.graph k r z y ∧ Codes.Eventually (order h) k f r y) := by
  let o := order h
  obtain ⟨b,l⟩ := first_minimization o.rows d c
  obtain ⟨b',l'⟩ := above_code d c
  refine ⟨join b b',fun x u g => ?_⟩
  have m (r) : ∃ a t, Marked o.rows G x r a t := by
    obtain ⟨a,t,q⟩ := g r
    exact ⟨a,t,(marked h).mpr q⟩
  obtain ⟨a,w,r,j,v,_,s⟩ := l x ((join_l _ _).trans u) m
  obtain ⟨t,f,_,i,y,_⟩ := global_mark h (l' x ((join_r _ _).trans u)) w m
  refine ⟨a,r,j,⟨t,f⟩,fun k p b => ?_⟩
  obtain ⟨z,u',g'⟩ := Codes.first_alternative ad o p b v ⟨i,t,y⟩ (by
    intro r e
    obtain ⟨_,l,_,t,_,q,w⟩ := s r e
    exact ⟨l,t,q,w⟩)
  refine ⟨z,u',fun f v => ?_⟩
  obtain ⟨n,l⟩ := g' f v
  refine ⟨n,fun thin => l ?_⟩
  apply thin.sub
  rintro r ⟨u,v,y,q,w,e,b⟩
  obtain ⟨r',_,d,t,p,a',_⟩ := s r ⟨y,q.1⟩
  obtain rfl := a'.unique q
  exact ⟨q.1.2,u,v,r',d,t,((marked h).mp p).1,p.2.2,w,e,b⟩

end MartinLR.Transfer
