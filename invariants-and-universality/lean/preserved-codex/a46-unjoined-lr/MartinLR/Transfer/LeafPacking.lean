import MartinLR.Transfer.ChildSum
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

variable {q l d z' : N M}

variable {s p n : N M}

def pos (s d a : N M) := a * Schedule.Clock.units s d

theorem pos_next (s d a : N M) : pos s d (S a)=pos s d a+Schedule.Clock.units s d :=
  timesS _ _

theorem pos_le (h : d≤s) (g : p≤s) (u : Schedule.Before d i p j) : pos s d i ≤ pos s p j := by
  rw [Schedule.Before,←CDF.Steps.scale,←CDF.Steps.scale] at u
  apply dropL (mul_pos (pow_pos d) (pow_pos p))
  unfold pos
  rw [show pow d * pow p * (i * Schedule.Clock.units s d) =
          i*pow p*(pow d*Schedule.Clock.units s d) by grind,
      show pow d * pow p * (j * Schedule.Clock.units s p) =
          j*pow d*(pow p*Schedule.Clock.units s p) by grind,
      Schedule.Clock.units_eq h,Schedule.Clock.units_eq g]
  exact mul_rle u _

def packAt (k c n : N M) :=
  sigma n (share J k c)=0 ∨
    ∃ j, j<n ∧ Within c ((J.board k).depth j) ((J.board k).left j) ∧
      pos (J.resolution k) (dep c) (Walk.addr c) + sigma n (share J k c) ≤
        pos (J.resolution k) ((J.board k).depth j) (S ((J.board k).left j))

theorem packD (k c : N M) : LocalPred M (packAt J k c) := by
  intro Γ A N' n
  let j := Num.norm (V.last A)
  let a := (FnV.fixed (J.board k).aPC.1).call j
  let d := (FnV.fixed (J.board k).dPC.1).call j
  let w := sigmaD (F:=fun _ => share J k c) n ((FnV.fixed (shareIn J k c)).call j)
  apply (w.eq (Num.const _)).or
  apply IU823FO.D.exN
  apply (j.lt n.up).and
  apply IU823FO.D.and ((Board.beforeD (Num.const _) (Num.const _) d a).and
    (Board.beforeD d a.s (Num.const _) (Num.const _)))
  exact ((Num.const _).add w.up).le (timesD a.s (powD ((Num.const _).cut d)))

theorem packed (w : dep c ≤ J.resolution k) (h : n ≤ J.last k) : packAt J k c n := by
  apply IU823FO.D.ind (r:=fun n => n ≤ J.last k → packAt J k c n)
    (((Num.norm (V.root M)).le (Num.const _)).imp (packD J _ _ (Num.norm (V.root M))))
    (fun _ => .inl (sigma0 (shareIn J k c))) _ n h
  intro i ih g
  have l := le_of_lt (Sle.mp g)
  have v := ih l
  unfold packAt
  rw [sigmaS (shareIn J k c)]
  by_cases u : Within c ((J.board k).depth i) ((J.board k).left i)
  · rw [show share J k c i=J.amount k i from ite_eq_left u]
    refine .inr ⟨i,IU823FO.next _,u,?_⟩
    let a := pos (J.resolution k) (dep c) (Walk.addr c)
    have z : a + sigma i (share J k c) ≤ pos (J.resolution k) ((J.board k).depth i) ((J.board k).left i) := by
      rcases v with b|⟨j,p,_,b⟩
      · rw [b,←plus_eq,p0]
        exact pos_le w (J.width l) u.1
      exact ll b (pos_le (J.width (ll (le_of_lt p) l)) (J.width l) (((J.known l).2.2.2.2.2 _ p).1))
    rw [pos_next,plus_eq,show a+(sigma i (share J k c)+J.amount k i)=
      a+sigma i (share J k c)+J.amount k i by grind]
    exact add_bound z (refl _)
  rw [show share J k c i=0 from ite_eq_right u,p0]
  rcases v with b|⟨j,p,d,b⟩
  · exact .inl b
  exact .inr ⟨j,tll p (le_of_lt (IU823FO.next _)),d,b⟩

theorem packed_size (w : dep c ≤ J.resolution k) :
    sigma (J.last k) (share J k c) ≤ size J k c := by
  rcases packed J w (refl _) with e|⟨i,l,h,r⟩
  · rw [e]; exact zle _
  have a := ll r (pos_le (J.width (le_of_lt l)) w h.2)
  rw [pos_next] at a
  exact drop_add a

end Visits
end MartinLR.Transfer
