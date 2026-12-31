import MartinLR.Passage.Density
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {H : Reports M} {P : Return M} {G : Process M} {c₀ : Coins m}
variable {r : Real M} {k₀ d₀ : N M} {U : Process M}

theorem twenty_times (x y : N M) : times (twenty x) y = twenty (times x y) := by
  simp only [twenty,ten,eight,ev,add_times]
theorem twenty_one (x : N M) : times (twenty 1) x = twenty x := by
  rw [twenty_times,times_comm 1,times_one]
theorem right_shift (x y k : N M) : times x (stretch y k) = stretch (times x y) k := by
  rw [times_comm,times_shift,times_comm]
theorem denom (c : Coins m) (z k : N M) :
    times m (stretch z k) = stretch z (plus k c.width) := by
  have v := times_size c 0
  rw [zp,stretch_zero] at v
  rw [←congrArg (fun j => times j (stretch z k)) v,power_left,stretch_assoc]

def stopRanks (c : Coins m) (P : Return M) (G : Process M) (B : Real M) (t : N M) :=
  halted c (payout P G B c.width t) (limitTime P t)
def spent (c : Coins m) (P : Return M) (G : Process M) (B : Real M) (t : N M)
    (L : Real M → Table M) :=
  partialSum (charged (stopRanks c P G B t) (weights L t)) t

theorem Sampled.spentD (d : Sampled B X P G c₀ C t) (v : Observer X L e) :
    Scalar (charged (stopRanks c₀ P G B t) (weights L t)) :=
  chargeD (haltedD _ (payoutD P d.code B _ _) (limitTimeD P t)) (v.measurable t)

theorem Sampled.spentW (d : Sampled B X P G c₀ C t) (v : Observer X L e) :
    Window c₀.width (spent c₀ P G B t L) := by
  intro x y h
  apply sigma_eq (tapeIn (d.spentD v) x) (tapeIn (d.spentD v) y)
  intro i l
  have s := P.stop c₀ (le_of_lt l) d.large
  have z := s.adapted _ x y (h.mono (s.ends x)) rfl
  change limitTime P t i y = limitTime P t i x at z
  have p : L x i t = L y i t := v.prior t i x y (h.mono (le_of_lt (tll l d.large)))
  unfold atTape charged weights stopRanks halted Weighted.stopped
  rw [p,z,cw c₀ _ _ x y (h.mono (s.ends x))]

theorem Sampled.spent_small (d : Sampled B X P G c₀ C t) (v : Observer X L e) (l : N M) :
    Thin (fun r => times m (stretch (pow (plus (stretch C (S e)) l)) t) <
      spent c₀ P G B t L r) l := by
  have z := d.stopped v
  rw [denom c₀ (stretch C (S e))] at z
  simp only [denom c₀ _ t]
  exact markov_coins c₀ (Scalar.row (sumD (d.spentD v)) t) (d.spentW v) z l

theorem Empirical.term (a : Empirical B H G c₀ t n) (d : Sampled B X P G c₀ C t)
    (z : n < t) (h : Reading.leftIn B k₀ r) (s : ¬ever c₀ k₀ (leaks c₀ B k₀) r) :
    times m (padded (earlyB H P k₀ t) t n r) ≤
      stretch (twenty (stopRanks c₀ P G B t n r)) (ev t) := by
  unfold padded scale earlyB
  split
  · rename_i l
    have b := a.read d l.2 (safe_density h s (ll l.1 (P.after _ _ l.2.1)) (ll l.2.2 d.large))
    rw [finalB,ite_eq_left l.2.1,power_left,←stretch_assoc]
    obtain ⟨j,v⟩ := apart (le_of_lt z)
    rw [show plus (ev n) (ev (IU823FO.cut t n)) = ev t from by
      rw [v,cut_plus,ev,ev,ev,add_swap],right_shift]
    exact stretch_mono _ b
  rw [times_zero,times_zero]
  exact zle _

theorem Sampled.protect (d : Sampled B X P G c₀ C t) (a : Tables H)
    (q : ∀ n, n < t → Empirical B H G c₀ t n) (v : Observer X L e)
    (h : Reading.leftIn B k₀ r) (s : ¬ever c₀ k₀ (leaks c₀ B k₀) r)
    (b : spent c₀ P G B t L r ≤ times m (stretch d₀ t)) :
    bill (earlyB H P k₀ t) L t t r ≤ stretch (twenty d₀) (precision t t) := by
  apply cancel_cube c₀
  apply ll (b:=stretch (times (twenty 1) (spent c₀ P G B t L r)) (ev t))
  · have j := chargedIn (rowCodes.atTime (a.earlyBD P k₀) t) v t t r
    have g : Inside (fun i => charged (stopRanks c₀ P G B t) (weights L t) i r) := tapeIn (d.spentD v) r
    change times m (sigma t _) ≤ stretch (times (twenty 1) (sigma t _)) (ev t)
    rw [←sigma_times _ j,←sigma_times _ g,←sigma_scale _ (mult_in g _)]
    apply sigma_mono (mult_in j _) (scale_inside _ (mult_in g _))
    intro i l
    unfold charged
    rw [Grid.chain,Grid.chain (twenty 1),twenty_one,←times_shift]
    exact Grid.scaled_mono ((q i l).term d l h s) _
  apply ll (stretch_mono _ (left_mono _ b))
  rw [Grid.chain,times_comm (twenty 1) m,←Grid.chain,twenty_one,stretch_twenty,
    right_shift,right_shift,price_target,stretch_swap (times m _)]
  exact refl _

end MartinLR.Weighted
