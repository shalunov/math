import MartinLR.Transfer.ReportSlots

/-! Successor calls with a single finite menu at each slot. Both
the true stream and its computation may depend on the attaining tape. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Reports
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e : N M} {T : Real M} {E : Real M → Prop}

open MartinLR.Hyp Pool Hierarchy
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}

def Stops (o : BitOrder M) (x a F r y : Real M) (e : N M) :=
  ∀ g, Implements (join (join x a) r) e g → ∀ m, Minimum (join x r) m →
    MartinLof (join F r) m → ∀ D, TLe D (join F r) →
      ∃ b, ∀ i, b<i → ¬Defect o g D y i

theorem finite_on_positive (ad : AD M) (h : Full K) (d : InModel G) (c : Compact G) :
    ∃ base, ∀ x, TLe base x →
      (∀ r, ∃ a t, Marks.Minimum (joined K) (G x r) (join a t) ∧
        MartinLof (join x r) (join a t)) →
      ∃ a, Least (FirstRows G x) a ∧ RandomMinimum x a ∧ degree (join x a) = degree (jump x) ∧
        (∃ t, Marks.RandomMark x (joined K) (join a t)) ∧
        ∀ e, Total (join x a) (Pool.Domain (Suffix G x a)) e →
          ∃ z, MartinLof (join x a) z ∧ ∀ F, TLe x F → Positive (fun r =>
            ¬Joint.JointOpen x 0 r ∧
            MartinLof (join (join x a) z) r ∧ MartinLof (join (join x a) r) z ∧
            RandomMinimum (join x r) a ∧
            degree (join (join x a) r) = degree (jump (join x r)) ∧
            ∃ y, Marks.Minimum (joined K) (G x r) (join a y) ∧
              MartinLof (join x r) (join a y) ∧ MartinLof (join (join x a) r) y ∧
              Stops (order h) x a F r y e) := by
  let o := order h
  obtain ⟨b,l⟩ := first_minimization o.rows d c
  obtain ⟨b',l'⟩ := above_code d c
  refine ⟨join b b',fun x u g => ?_⟩
  have m (r) : ∃ a t, Marked o.rows G x r a t := by
    obtain ⟨a,t,q⟩ := g r
    exact ⟨a,t,(marked h).mpr q⟩
  obtain ⟨a,w,r,j,v,_,s⟩ := l x ((join_l _ _).trans u) m
  obtain ⟨t,f,_,i,y,_⟩ := global_mark h (l' x ((join_r _ _).trans u)) w m
  refine ⟨a,w,r,j,⟨t,f⟩,fun e p => ?_⟩
  obtain ⟨L⟩ := slots ad ((degree_eq _ _).mp j).2 (domain_class v) p
  obtain ⟨z,u',g'⟩ := Codes.first_alternative ad o L.posPC L.posInc v ⟨i,t,y⟩ (by
    intro r e
    obtain ⟨_,l,_,t,_,q,w⟩ := s r e
    exact ⟨l,t,q,w⟩)
  refine ⟨z,u',fun F high => ?_⟩
  obtain ⟨n,l⟩ := g' _ (L.internal F)
  refine ⟨S n,fun thin => l ?_⟩
  apply (thin.either (L.null _)).sub
  rintro r ⟨u,v,y,q,w,_,b⟩
  by_cases c : Settling.late x L.clock r
  · exact .inr c
  obtain ⟨r',_,d,t,p,a',_⟩ := s r ⟨y,q.1⟩
  obtain rfl := a'.unique q
  exact .inl ⟨q.1.2,u,v,r',d,t,((marked h).mp p).1,p.2.2,w,
    fun _ k _ m g _ f => L.finite ⟨t,q.1⟩ k c m high g f b⟩

end Reports
end MartinLR.Transfer
