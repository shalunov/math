import MartinLR.Transfer.Advance

/-! A report at a sign slot is indexed by the strict tape prefix. It
contains the sampled parent, the two guessed prefixes, the crossing
threshold and the two ordinary-or-blank outputs at the fixed input.
Threshold zero is reserved for literal copies. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Listing.Lottery.Shift.Energy
namespace Signs
variable {w i k j a b c d u v : N M} {x : Real M}
  {I : Γ → N M}

def record (a b c k u v : N M) := cp a (cp b (cp c (cp k (cp u v))))
def sampled (w : N M) := lo w
def prior (w : N M) := lo (hi w)
def target (w : N M) := lo (hi (hi w))
def threshold (w : N M) := lo (hi (hi (hi w)))
def pos (w : N M) := lo (hi (hi (hi (hi w))))
def neg (w : N M) := hi (hi (hi (hi (hi w))))
def actual (w i : N M) := if i=1 then pos w else neg w
def event (w a : N M) := 0<a ∧ a≤threshold w
def comparison (w : N M) := ¬ (event w (pos w) ↔ event w (neg w))
def wager (w : N M) := sampled w=prior w ∧ 0<sampled w ∧ comparison w
def predict (w : N M) := event w (target w) ↔ event w (pos w)
def count (w a i : N M) :=
  a=0 ∨ sampled w=a ∧ ((threshold w=0 ∧ actual w i=0) ∨ comparison w)

theorem wagerD : LocalPred M wager := fun w =>
  (w.lo.eq w.hi.lo).and (((Num.const _).lt w.lo).and
    (((((Num.const _).lt w.hi.hi.hi.hi.lo).and
      (w.hi.hi.hi.hi.lo.le w.hi.hi.hi.lo)).iff
      (((Num.const _).lt w.hi.hi.hi.hi.hi).and
      (w.hi.hi.hi.hi.hi.le w.hi.hi.hi.lo))).neg))
theorem predictD : LocalPred M predict := fun w =>
  (((Num.const _).lt w.hi.hi.lo).and (w.hi.hi.lo.le w.hi.hi.hi.lo)).iff
    (((Num.const _).lt w.hi.hi.hi.hi.lo).and (w.hi.hi.hi.hi.lo.le w.hi.hi.hi.lo))

theorem hit (g : sampled w=prior w → actual w i=target w) (z : wager w) :
    predict w ↔ i=1 := by
  have y := g z.1
  unfold predict
  rw [←y,actual]
  by_cases t : i=1
  · rw [ite_eq_left t]; exact iff_of_true Iff.rfl t
  rw [ite_eq_right t]
  exact iff_of_false (fun e => z.2.2 e.symm) t

theorem makes (p : 0<prior w) (m : 0<target w)
    (g : sampled w=prior w → actual w i=target w)
    (r : count w (prior w) i) : wager w := by
  rcases r with e|⟨a,(_|t)⟩
  · exact (ne_of_lt p e.symm).elim
  · rename_i t
    exact (ne_of_lt m (t.2.symm.trans (g a))).elim
  exact ⟨a,a.symm ▸ p,t⟩


def flag (P : N M → Prop) (f : Fn M) (i : N M) := if P (f i) then (1:N M) else 0
def watch (P : N M → Prop) (f : Fn M) := tape (flag P f)
def atBit (f : Fn M) (x : Real M) (i : N M) := f (Cyl x i)

theorem watch_act {P : N M → Prop} {f : Fn M} (p : LocalPred M P)
    (h : Inside f) (x : Real M) (i : N M) :
    Prediction.act (watch P f) x i = if P (atBit f x i) then (1:N M) else 0 := by
  have d : Inside (flag P f) := graph_exists
    (Num.cond (p ((FnV.fixed h).call (Num.norm (V.root M)))) (Num.const _) (Num.const _))
  rw [Prediction.act,watch,d.bit_tape,flag,atBit]
  split <;> simp [IU823FO.bool,(ne_of_lt (show (0:N M)<1 from next 0)).symm]

theorem act_one {f : Fn M} (h : Inside f) :
    Prediction.act (watch wager f) x i = 1 ↔ wager (atBit f x i) := by
  rw [watch_act wagerD h]
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (ne_of_lt (show (0:N M)<1 from next 0)) (by assumption)

theorem correct {f : Fn M} (h : Inside f)
    (g : sampled (atBit f x i)=prior (atBit f x i) →
      actual (atBit f x i) (bit x i)=target (atBit f x i))
    (u : Prediction.act (watch wager f) x i=1) :
    bit x i=Prediction.act (watch predict f) x i := by
  rw [watch_act predictD h,hit g ((act_one h).mp u)]
  rcases Prediction.two x i with p|p
  · rw [p,ite_eq_right (ne_of_lt (show (0:N M)<1 from next 0))]
  rw [p,ite_eq_left rfl]

end Signs
end MartinLR.Transfer

