import MartinLR.Transfer.SelectedSlots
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
open Visits.Book.Slots.Forecast.Numeric
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

namespace Selection
variable {I H J : Γ → N M} {R S₀ T' U' : Γ → Real M} {W : Γ → Fn M}
variable {h : Full K} {z₀ : Real M} {q : N M} {Y : Real M}

variable {g β : Real M → Real M} {p l : N M}

variable {r₀ : Real M} {E₀ : Real M → Prop} {e₀ : N M}
variable (L : Slots x d E₀ e₀)

open Visits.Book.Slots
def Rows (h : Full K) (phase : Prop) (G : FirstJump.AttainmentInternal.Graph M)
    (F : Real M → M.obj) (x a : Real M) (L : Slots x (join x a) E₀ e₀) :=
  ∀ r, Pool.Domain (Suffix G x a) r →
    ∃ t A D, (order h).rows.Minimum (Suffix G x a r) t ∧ F (join x r)=degree A ∧ TLe D A ∧
      Part h phase (join (join x a) r) D t (Visits.Book.Slots.Joint.stamp L r)

variable {φ : Prop} {a₀ f₀ : Real M}

theorem rows (ad : AD M) (h : Full K)
    (L : Slots x (join x a₀) E₀ e₀)
    (v : JointClass (join x a₀) (Suffix G x a₀))
    (y : ∃ r, Pool.Domain (Suffix G x a₀) r)
    (s : ∀ r, Pool.Domain (Suffix G x a₀) r → MartinLof (join x a₀) r ∧
      ∃ t, (order h).rows.Minimum (Suffix G x a₀ r) t ∧ MartinLof (join (join x a₀) r) t)
    (valid : ∀ r, Pool.Domain (Suffix G x a₀) r → Matches L r (Visits.Book.Slots.Joint.stamp L r))
    (k : TLe K (join x a₀)) (xf : TLe x f₀)
    (adj : ∀ j, Thin (fun r => F (join x r) ≠ degree (join f₀ r)) j)
    (mn : ∀ r, ∃ m, Minimum (join x r) m)
    (prs : ∀ r, Preserves F (join x r)) :
    ¬Rows h φ G F x a₀ L := by
  intro found
  let E := Pool.Domain (Suffix G x a₀)
  let o := (order h).rows
  by_cases phase : φ
  · obtain ⟨z,_,g⟩ := Codes.first_alternative ad (order h) L.posPC L.posInc v y s
    obtain ⟨n,p⟩ := g _ (L.internal f₀)
    apply p
    apply ((adj (S n)).either (L.null (S n))).sub
    rintro U ⟨_,_,t,m,_,_,q⟩
    by_cases b : Settling.late x L.clock U
    · exact .inr b
    left
    intro e
    obtain ⟨t',A,D,p',v',d,h'⟩ := found U ⟨t,m.1⟩
    obtain rfl := p'.unique m
    have l := d.trans ((degree_eq _ _).mp (v'.symm.trans e)).1
    obtain ⟨m₀,j⟩ := mn U
    obtain ⟨i,w⟩ := finite L (a:=Visits.Book.Slots.Joint.stamp L U)
      (valid U ⟨t',m.1⟩) b j xf (prs U _ e m₀ j) l q
    · rw [Part,ite_eq_left phase] at h'
      obtain ⟨r,g,p⟩ := h' i
      exact w r g p
  have z (r) (l : E r) : StrictAtRandom o (join (join x a₀) r) (Visits.Book.Slots.Joint.graph L K r) ∧
      Inverse.Cost (Visits.Book.Slots.Joint.graph L K r) 1 := by
    obtain ⟨_,_,_,_,_,_,u⟩ := found r l
    rw [Part,ite_eq_right phase] at u
    obtain ⟨c,f,_⟩ := u.1 _ (Visits.Book.Slots.Joint.signIn L r)
    exact ⟨f _,c⟩
  obtain ⟨r,_,_,_,price,at_r⟩ :=
    second_minimization o v (Visits.Book.Slots.Joint.effective L k) y s
      (fun i b => (z i b).1) (fun i b => ⟨1,(z i b).2⟩)
  obtain ⟨n,p⟩ := positive_clean ad price (fun j => (adj (S j)).either (L.null (S j)))
    (Forecast.bets L K r f₀ Signs.wager) (Forecast.bets L K r f₀ Signs.predict)
  apply p
  apply Shift.empty_price
  rintro U ⟨u,b,g⟩
  obtain ⟨_,ur,t,p,r₀,a'⟩ := at_r U u
  obtain ⟨t',A,D,p',q,le,d₀⟩ := found U ⟨t,p.1⟩
  obtain rfl := p'.unique p
  have eq : F (join x U)=degree (join f₀ U) :=
    not_not.mp fun h' => b (.inl h')
  have l := le.trans ((degree_eq _ _).mp (q.symm.trans eq)).1
  obtain ⟨m,j⟩ := mn U
  obtain ⟨i,k',a₁⟩ := L.guesses U (fun h => b (.inr h)) m f₀ D j xf (prs U _ eq m j) l
  rw [Part,ite_eq_right phase] at d₀
  exact g (Forecast.Numeric.exceptional L h d₀.1 a' ur a₁ d₀.2)
end Selection
end Reports
end MartinLR.Transfer
