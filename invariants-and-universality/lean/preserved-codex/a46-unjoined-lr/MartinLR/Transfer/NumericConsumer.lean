import MartinLR.Transfer.NumericProducer
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1600000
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

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
namespace Numeric
variable {P : N M → Prop} {W V₀ : Γ → Fn M}

variable (h : Full K) (test : Tested h (Joint.stamp L U))
variable (actual : Joint.graph L K U R T) (rand : MartinLof Z R)
variable (right : ∀ m, n≤m → Agree (guess L F p m (Cyl U (L.pos m))) D (L.len m))
include test actual rand

theorem reveals :
    Offer L K R F p name (Cyl U i) d ↔ ∃ m, L.pos m=i ∧
      live (Joint.ticket L U T m) ∧ tagOf (hi (Joint.ticket L U T m))=name ∧
      Possible K R (guess L F p m (Cyl U i)) (hi (Joint.ticket L U T m)) d := by
  have j := (test _ (Joint.signIn L U)).2.2 _ _ _ rand actual
  constructor
  · rintro ⟨m,b,Y,t,h⟩
    rw [Cyl,lo_tab] at b
    obtain ⟨u,s⟩ := before L b U
    have w := (j m).2 _ (exchange t u s)
    refine ⟨m,b,?_⟩
    dsimp only at h
    rw [u m (refl _),w] at h
    exact h
  rintro ⟨m,b,h⟩
  obtain ⟨u,s⟩ := before L b U
  refine ⟨m,by rw [Cyl,lo_tab,b],T,exchange (j m).1
      (fun j t => (u j t).symm) (fun j t => (s j t).symm),?_⟩
  dsimp only
  rw [u m (refl _),(j m).2 _ (j m).1]
  exact h

include right
theorem point {payment : Prop} (l : n≤m)
    (u : ReadyAt K D T (Joint.stamp L U) (Joint.sign L U) name m payment) :
    score (betAt L R F U p name m K) (Joint.sign L U m) payment := by
  obtain ⟨a,b,c,g,t⟩ := u
  obtain ⟨d,j⟩ := possible h g R (guess L F p m (Cyl U (L.pos m)))
  have w (d) := reveals (d:=d) L h test actual rand (F:=F) (p:=p) (i:=L.pos m) (name:=name)
  obtain ⟨m',l',_,_,v⟩ := ((w _).mp
    (accepts_bid L (TLe.refl K) ⟨d,(w d).mpr ⟨m,rfl,a,b,j⟩⟩))
  obtain rfl := position_unique L l'
  exact t _ _ _ _ rand (actual.1 _ a) ((right _ l).mono (ll c (Joint.small L _ _))) v

theorem win (u : Draw K D T (Joint.stamp L U) (Joint.sign L U) name s n) :
    let f := bid L K R F p name
    Prediction.Win (Signs.watch Signs.wager f) (Signs.watch Signs.predict f) (Prediction.quota s) U := by
  intro f
  obtain ⟨q,w,b,l,c,r⟩ := u
  let t := fun i => L.pos (q+i)
  have ti : Inside t := graph_exists
    ((FnV.fixed L.posPC.1).call ((Num.const q).add (Num.norm (IU823FO.V.root M))))
  have fi : Inside f := bidIn L (TLe.refl K) _ _ _ _
  have z (i) (g : i<Schedule.lanes s) :=
    point L h test actual rand right (ll (le_of_lt b) (leP _ _)) (c _ g)
  apply Signs.win (n:=Schedule.lanes s) fi ti (fun i _ => L.posInc _ _ (strictR _ (IU823FO.next i)))
  · intro i g
    obtain ⟨a,b,w,_⟩ := z i g
    exact ⟨a,b,w⟩
  · intro i _ d
    apply idle
    rintro ⟨a,w⟩
    obtain ⟨m,b,h,t,_⟩ := (reveals L h test actual rand).mp w
    obtain ⟨j,l,e⟩ := r m h t
    exact d _ l (by change i=L.pos (q+j);rw [e,b])
  apply ll l
  apply (tally_card (earnsD w) _).subset (tally_card (Signs.paidD fi ti U) _)
  exact fun i g => ⟨(z i g.2).2.2.2 g.1,g.2⟩

theorem exceptional (u : Scores K (join d₁ U) D T (Joint.stamp L U)) :
    Prediction.Exceptional (bets L K R F Signs.wager) (bets L K R F Signs.predict) U := by
  refine ⟨p,?_⟩
  intro i
  obtain ⟨q,r,g,j,d,a,w,b,t,l,c,s⟩ := u _ (Joint.signAt L U) (i+n)
  refine ⟨q,llt (leP _ _) d,r,g,j,a,?_⟩
  rw [read_bets L Signs.wagerD (TLe.refl K),read_bets L Signs.predictD (TLe.refl K)]
  exact win L h test actual rand right ⟨w,b,llt (leQ _ _) t,l,c,s⟩
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
