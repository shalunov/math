import MartinLR.Transfer.FiniteDefects

/-! First-alternative impossibility after selection. The report index is
fixed, but all stream witnesses and representatives are pointwise. -/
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

def Frequent (h : Full K) (G : FirstJump.AttainmentInternal.Graph M)
    (F : Real M → M.obj) (x r : Real M) (e : N M) :=
  ∃ a t g A D, Marks.Minimum (joined K) (G x r) (join a t) ∧
    MartinLof (join x r) (join a t) ∧ Implements (join (join x a) r) e g ∧
    F (join x r) = degree A ∧ TLe D A ∧
    ∀ b, ∃ i, b<i ∧ Defect (order h) g D t i

theorem exclude_first (ad : AD M) (h : Full K) (d : InModel G) (c : Compact G) :
    ∃ base, ∀ x, TLe base x →
      ∀ (F : Real M → M.obj) f, TLe x f →
      (∀ j, Thin (fun r => F (join x r) ≠ degree (join f r)) j) →
      (∀ r, ∃ m, Minimum (join x r) m) →
      (∀ r, Preserves F (join x r)) →
      ∀ e, ¬∀ r, Frequent h G F x r e := by
  obtain ⟨base,u⟩ := finite_on_positive ad h d c
  refine ⟨base,fun x bx F f xf adj mn prs e all => ?_⟩
  obtain ⟨a,w,_,_,_,b⟩ := u x bx (fun r => by
    obtain ⟨a,t,_,_,_,m,s,_⟩ := all r
    exact ⟨a,t,m,s⟩)
  have tot : Total (join x a) (Pool.Domain (Suffix G x a)) e := by
    rintro r ⟨t,p,v⟩
    obtain ⟨a',t',g,_,_,q,_,j,_⟩ := all r
    have l : Least (fun z => ∃ y, G x r (join z y)) a :=
      ⟨⟨t,p⟩,fun n y ⟨z,h'⟩ => w.2 n y ⟨r,z,h',v⟩⟩
    obtain rfl := ((together h).mp q).1.unique l
    exact ⟨g,j⟩
  obtain ⟨_,_,p⟩ := b e tot
  obtain ⟨n,z⟩ := p f xf
  apply z
  apply (adj n).sub
  rintro r ⟨_,_,_,_,_,y,m,_,_,q⟩ l
  obtain ⟨a',t,g,A,D,j,_,v,fa,tle,u⟩ := all r
  have e₁ := (together h).mp m
  have e₂ := (together h).mp j
  obtain rfl := e₂.1.unique e₁.1
  obtain rfl := e₂.2.unique e₁.2
  obtain ⟨m,b⟩ := mn r
  have dc := tle.trans (((degree_eq _ _).mp (fa.symm.trans l)).1)
  obtain ⟨k,o⟩ := q g v m b (prs r _ l m b) D dc
  obtain ⟨i,p,g⟩ := u k
  exact o i p g

end Reports
end MartinLR.Transfer
