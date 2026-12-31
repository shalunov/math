import MartinLR.Transfer.NumericConsumer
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
open MartinLR.Grid Schedule Schedule.Replay
open Visits.Book.Slots
variable {K : Real M} {G : FirstJump.AttainmentInternal.Graph M}
variable {F : Real M → M.obj} {D d u v A₀ : Real M}

open Visits.Book.Slots.Forecast.Numeric
def Ledger (h : Full K) (d : Real M) (e : N M) (D T : Real M) :=
  ∃ a, Implements d e a ∧ Tested h a ∧ Scores K d D T a

def Recorded (h : Full K) (G : FirstJump.AttainmentInternal.Graph M)
    (F : Real M → M.obj) (x r : Real M) (e : N M) :=
  ∃ a t A D, Marks.Minimum (joined K) (G x r) (join a t) ∧
    MartinLof (join x r) (join a t) ∧ F (join x r)=degree A ∧ TLe D A ∧
    Ledger h (join (join x a) r) e D t

variable {h : Full K}

theorem Ledger.total (l : Ledger h d e D T) : ∃ a, Implements d e a := by
  obtain ⟨a,f,_⟩ := l;exact ⟨a,f⟩

theorem Ledger.get (a : Ledger h (join d r) e D T) (L : Slots x d E e) (p : E r) :
    Tested h (Visits.Book.Slots.Joint.stamp L r) ∧ Scores K (join d r) D T (Visits.Book.Slots.Joint.stamp L r) := by
  obtain ⟨f,w,t⟩ := a
  rw [Visits.Book.Slots.Joint.correct L p w];exact t

theorem Ledger.properties (a : Ledger h (join d r) e D T) (L : Slots x d E e) (p : E r) :
    StrictAtRandom (order h).rows (join d r) (Visits.Book.Slots.Joint.graph L K r) ∧
    Inverse.Cost (Visits.Book.Slots.Joint.graph L K r) 1 := by
  obtain ⟨c,s,_⟩ := (a.get L p).1 _ (Visits.Book.Slots.Joint.signIn L r)
  exact ⟨s _,c⟩

theorem exclude_recorded (ad : AD M) (h : Full K) (d : InModel G) (c : Compact G) :
    ∃ base, ∀ x, TLe base x →
      ∀ (F : Real M → M.obj) f, TLe x f →
      (∀ j, Thin (fun r => F (join x r) ≠ degree (join f r)) j) →
      (∀ r, ∃ m, Minimum (join x r) m) →
      (∀ r, Preserves F (join x r)) →
      ∀ e, ¬∀ r, Recorded h G F x r e := by
  let o := (order h).rows
  obtain ⟨base,u⟩ := first_minimization o d c
  refine ⟨join base K,fun x bx F f xf adj mn prs e all => ?_⟩
  have m (r) : ∃ a t, Marked o G x r a t := by
    obtain ⟨a,t,_,_,q,j,_⟩ := all r
    exact ⟨a,t,(marked h).mpr ⟨q,j⟩⟩
  obtain ⟨a,w,_,j,v,_,s⟩ := u x ((join_l _ _).trans bx) m
  let E := Pool.Domain (Suffix G x a)
  have k : TLe K (join x a) := ((join_r _ _).trans bx).trans (join_l _ _)
  have found (r : Real M) (u : E r) :
      ∃ t A D, o.Minimum (Suffix G x a r) t ∧ F (join x r)=degree A ∧ TLe D A ∧
        Ledger h (join (join x a) r) e D t := by
    obtain ⟨a',t,A,D,q,_,g,b,y⟩ := all r
    obtain ⟨t₀,p,e⟩ := u
    have l : Least (fun z => ∃ y, G x r (join z y)) a :=
      ⟨⟨t₀,p⟩,fun n y ⟨z,h'⟩ => w.2 n y ⟨r,z,h',e⟩⟩
    obtain rfl := ((together h).mp q).1.unique l
    have p' := ((together h).mp q).2
    exact ⟨t,A,D,⟨⟨p'.1,e⟩,fun z u => p'.2 z u.1⟩,g,b,y⟩
  have tot : Total (join x a) E e := by
    intro r p
    obtain ⟨_,_,_,_,_,_,u⟩ := found r p
    exact u.total
  obtain ⟨L⟩ := slots ad ((degree_eq _ _).mp j).2 (domain_class v) tot
  have z (r) (l : E r) : StrictAtRandom o (join (join x a) r) (Visits.Book.Slots.Joint.graph L K r) ∧
      Inverse.Cost (Visits.Book.Slots.Joint.graph L K r) 1 := by
    obtain ⟨t,A,D,_,_,_,u⟩ := found r l
    exact u.properties L l
  obtain ⟨i,t,y⟩ := w.1
  obtain ⟨r,_,_,_,price,at_r⟩ :=
    second_minimization o v (Visits.Book.Slots.Joint.effective L k) ⟨i,t,y⟩ (by
      intro r l
      obtain ⟨_,a,_,t,_,b,r'⟩ := s r l
      exact ⟨a,t,b,r'⟩)
      (fun i b => (z i b).1) (fun i b => ⟨1,(z i b).2⟩)
  obtain ⟨n,p⟩ := positive_clean ad price (fun j => (adj (S j)).either (L.null (S j)))
    (Forecast.bets L K r f Signs.wager) (Forecast.bets L K r f Signs.predict)
  apply p
  apply Shift.empty_price
  rintro U ⟨u,b,g⟩
  obtain ⟨_,ur,t,p,r₀,a'⟩ := at_r U u
  have v₀ : E U := ⟨t,p.1⟩
  obtain ⟨t',A,D,p',q,le,d₀⟩ := found U v₀
  obtain rfl := p'.unique p
  have eq : F (join x U)=degree (join f U) :=
    not_not.mp fun h' => b (.inl h')
  have l := le.trans ((degree_eq _ _).mp (q.symm.trans eq)).1
  obtain ⟨m,j⟩ := mn U
  obtain ⟨i,k',a₁⟩ := L.guesses U (fun h => b (.inr h)) m f D j xf (prs U _ eq m j) l
  obtain ⟨test,scores⟩ := d₀.get L v₀
  exact g (Forecast.Numeric.exceptional L h test a' ur a₁ scores)
end Reports
end MartinLR.Transfer
