import FirstJump.Transfer.Internal.Limits

/-! Computable strict binary rounding by bounded internal counting. At stage n the denominator is 2^n. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal.Cubical
noncomputable section
namespace FirstJump.Transfer.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {a b f x : Fn M} {z r y U V : Real M} {i j k m n w : N M}

open RR.Internal.Rounding
variable {p d q t : N M}

def validTick (a b : Fn M) (n k : N M) :=
  times (b n) (S k) < stretch (a n) n
def rounded (a b : Fn M) (n : N M) :=
  tally (validTick a b n) (pow n)

theorem rounded_pc (u : Computes f a) (v : Computes f b) : Computes f (rounded a b) :=
  tallyPC (T:=validTick a b)
    (Check.lt (multPC (v.ap ident.left) ident.right.succ) (shiftPC (u.ap ident.left) ident.left))
    (shiftPC (kon 1) ident)

theorem rounded_card (a b : Fn M) (n : N M) :
    Card (fun k => validTick a b n k ∧ k < pow n) (rounded a b n) :=
  tally_card (P:=validTick a b n)
    (fun k => (timesD (Num.const _) k.s).lt (Num.const _)) _

theorem le_rounded (l : d ≤ pow n) (t : times (b n) d < stretch (a n) n) :
    d ≤ rounded a b n := by
  apply (card_initial d).subset (rounded_card a b n)
  intro k q
  refine ⟨?_,tll q l⟩
  unfold validTick
  rw [times_comm] at t ⊢
  exact llt (times_mono (Sle.mpr q) _) t

theorem rounded_strict (s : d ≤ rounded a b n) (p : 0 < d) :
    times (b n) d < stretch (a n) n := by
  rcases casesN d with rfl|⟨j,rfl⟩
  · exact (ir _ p).elim
  apply (total _ _).resolve_left
  intro g
  have q : rounded a b n ≤ j := by
    apply (rounded_card a b n).subset (card_initial j)
    intro k u
    apply (total _ _).resolve_left
    intro r
    have c : S j ≤ S k := Sle.mpr (ltS.mpr r)
    have l := times_mono c (b n)
    rw [times_comm (S j),times_comm (S k)] at l
    exact nlt (ll g l) u.1
  exact ir _ (tll (Sle.mp s) q)

theorem cut_later (h : 0 < b j) (l : times (b j) (a i) ≤ times (b i) (a j))
    (p : times (b i) d < stretch (a i) m) : times (b j) d < stretch (a j) m := by
  have c := RR.Internal.Energy.strict_times p h
  rw [times_scale,mult_assoc,times_comm d,← mult_assoc,times_comm (b i) (b j),
    times_comm (a i)] at c
  have q := tll c (stretch_mono m l)
  rw [times_comm (b i) (a j),← times_scale] at q
  apply (total _ _).resolve_left
  intro t
  apply nlt _ q
  rw [mult_assoc,times_comm (b i) d,← mult_assoc]
  exact times_mono t _

theorem dyadic_below (t : stretch d i < stretch (rank z i) m) :
    d ≤ rank z m := by
  have l := tll t (rankLower z i m)
  rw [comm i m] at l
  exact (rankLe _ _ _ _).mp (le_of_lt l)

end FirstJump.Transfer.Internal
