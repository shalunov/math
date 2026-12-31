import MartinLR.Transfer.SelectedRows
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1500000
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

variable {φ : Prop} {a₀ : Real M}

theorem part_up (a : Part h φ Y D T f) (v : TLe x Y) :
    Part h φ x D T f := by
  by_cases p : φ
  · rw [Part,ite_eq_left p] at a ⊢
    exact a
  rw [Part,ite_eq_right p] at a ⊢
  exact ⟨a.1,fun s c => a.2 _ (Computes.trans v c)⟩

theorem rearrange (v : TLe (join x r) (g (join x r))) :
    TLe (join (join x a₀) r) (oracle g x a₀ r) := by
  have t := v.trans (join_l _ a₀)
  exact join_le (join_le ((join_l _ _).trans t) (join_r _ _)) ((join_r _ _).trans t)

theorem exclude_at (ad : AD M) (h : Full K) (p : Field (fun t => (g t).v))
    (c : Prefix g) (φ : Prop) (i : N M) :
    ∃ base, ∀ x, TLe base x →
      ∀ (F : Real M → M.obj) f, TLe x f →
      (∀ j, Thin (fun r => F (join x r) ≠ degree (join f r)) j) →
      (∀ r, ∃ m, Minimum (join x r) m) →
      (∀ r, Preserves F (join x r)) →
      (∀ r, degree (join x r) = degree (g (join x r))) →
      ¬∀ r, ∃ A, F (join x r) = degree A ∧ Collection h φ i (g (join x r)) A := by
  let o := (order h).rows
  let G := MarkGraph g (lo i)
  obtain ⟨base,u⟩ := first_minimization o (inModel p (lo i)) (compact c _)
  refine ⟨join base (join K (source g)),fun x bx F f xf adj mn prs same all => ?_⟩
  have m (r) : ∃ a t, Marked o G x r a t := by
    obtain ⟨_,_,a,t,_,q,j,_⟩ := all r
    exact ⟨a,t,(marked h).mpr ⟨q,random_lower ((degree_eq _ _).mp (same r)).1 j⟩⟩
  obtain ⟨a,w,_,j,v,_,s⟩ := u x ((join_l _ _).trans bx) m
  let E := Pool.Domain (Suffix G x a)
  let β := oracle g x a
  have k : TLe K (join x a) := ((join_l _ _).trans ((join_r _ _).trans bx)).trans (join_l _ _)
  have source' : TLe (source g) x := (join_r _ _).trans ((join_r _ _).trans bx)
  have found (r : Real M) (u : E r) :
      ∃ t A D, o.Minimum (Suffix G x a r) t ∧ F (join x r)=degree A ∧ TLe D A ∧
        ∃ a', Implements (β r) (hi i) a' ∧ Part h φ (join (join x a) r) D t a' := by
    obtain ⟨A,l,a',t,D,q,_,b,f,_,g₀,y⟩ := all r
    obtain ⟨t₀,p,e⟩ := u
    have m : Least (fun z => ∃ y, G x r (join z y)) a :=
      ⟨⟨t₀,p⟩,fun n y ⟨z,h'⟩ => w.2 n y ⟨r,z,h',e⟩⟩
    obtain rfl := ((together h).mp q).1.unique m
    have p' := ((together h).mp q).2
    exact ⟨t,A,D,⟨⟨p'.1,e⟩,fun z u => p'.2 z u.1⟩,l,b,f,g₀,
      part_up y (rearrange ((degree_eq _ _).mp (same r)).1)⟩
  have tot : Total β E (hi i) := by
    intro r p
    obtain ⟨_,_,_,_,_,_,a',l,_⟩ := found r p
    exact ⟨a',l⟩
  obtain ⟨i₀,t,y⟩ := w.1
  have y' : E i₀ := ⟨t,y⟩
  obtain ⟨_,L,reports⟩ := slots ad ((degree_eq _ _).mp j).2 (reader p c source' a) (domain_class v) tot y'
  apply rows (φ:=φ) ad h L v ⟨i₀,y'⟩ _ _ k xf adj mn prs
  · intro r l
    obtain ⟨t',A,D,m,d,b,a',p,r'⟩ := found r l
    rw [←exact_stamp L (reports _ l _ p)] at r'
    exact ⟨t',A,D,m,d,b,r'⟩
  · intro r l
    obtain ⟨_,a,_,t,_,b,r'⟩ := s r l
    exact ⟨a,t,b,r'⟩
  intro r l
  obtain ⟨_,_,_,_,_,_,a',p,_⟩ := found r l
  have q := reports _ l _ p
  rw [exact_stamp L q]
  exact q
end Selection
end Reports
end MartinLR.Transfer
