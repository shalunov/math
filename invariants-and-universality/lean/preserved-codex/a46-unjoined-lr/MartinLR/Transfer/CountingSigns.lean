import MartinLR.Transfer.Signs
import MartinLR.Transfer.CDF

/-! Match the number of actual interval counts to the number of bets
on an arbitrary increasing subsequence of tape positions. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Signs
open Prediction
variable {f k : Fn M} {x : Real M} {n m i : N M}
  {P : N M → Prop} {I J : Γ → N M}

def paid (f k : Fn M) (x : Real M) (j : N M) :=
  let w := atBit f x (k j)
  count w (prior w) (bit x (k j))

theorem countedD (w : Num A I) (i : Num A J) :
    D A (fun z => count (I z) (prior (I z)) (J z)) := by
  let a := w.hi.hi.hi.hi.lo
  let b := w.hi.hi.hi.hi.hi
  let k := w.hi.hi.hi.lo
  let c := Num.cond (i.eq (Num.const (1:N M))) a b
  let pos := ((Num.const (0:N M)).lt a).and (a.le k)
  let neg := ((Num.const (0:N M)).lt b).and (b.le k)
  exact (w.hi.lo.eq (Num.const _)).or ((w.lo.eq w.hi.lo).and
    (((k.eq (Num.const _)).and (c.eq (Num.const _))).or (pos.iff neg).neg))

theorem paidD (d : Inside f) (h : Inside k) (x : Real M) :
    LocalPred M (paid f k x) :=
  fun j => countedD ((FnV.fixed d).call (cylD (RV.const _) ((FnV.fixed h).call j)))
    (bitD (RV.const _) ((FnV.fixed h).call j))

theorem bet_count (p x : Real M) (v : LocalPred M P) (u : Inside k)
    (inc : ∀ j, j<n → k j < k (S j)) (a : ∀ j, j<n → P j → act p x (k j)=1) :
    tally P n ≤ bets p x (k n) := by
  let T := fun j => if P j then (1:N M) else 0
  have t : Inside T := graph_exists (Num.cond (v (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have y := actIn p x
  rw [←Energy.tally_eq]
  apply D.ind (r:=fun i => i≤n → sigma i T ≤ sigma (k i) (act p x)) _ _ _ n (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((sigmaD i (FnV.fixed t)).le
      (sigmaD ((FnV.fixed u).call i) (FnV.fixed y)))
  · rw [sigma0 t]; exact fun _ => zle _
  intro i h l
  have b := Sle.mp l
  apply ll _ (CDF.prefix_le y (Sle.mpr (inc _ b)))
  rw [sigmaS t,sigmaS y]
  apply sum_mono (h (le_of_lt b))
  by_cases e : P i
  · rw [a _ b e,show T i=1 from ite_eq_left e]; exact refl _
  rw [show T i=0 from ite_eq_right e]
  exact zle _

theorem win (d : Inside f) (u : Inside k) (inc : ∀ j, j<n → k j < k (S j))
    (live : ∀ j, j<n →
      let w := atBit f x (k j)
      0<prior w ∧ 0<target w ∧
      (sampled w=prior w → actual w (bit x (k j))=target w))
    (outside : ∀ i, i<k n → (∀ j, j<n → i ≠ k j) → atBit f x i=0)
    (many : m≤tally (paid f k x) n) :
    Win (watch wager f) (watch predict f) m x := by
  have y (j) (b : j<n) (a : paid f k x j) :
      act (watch wager f) x (k j)=1 := by
    obtain ⟨p,q,z⟩ := live j b
    exact (act_one d).mpr (makes p q z a)
  have g := bet_count (watch wager f) x (paidD d u x) u inc y
  refine ⟨k n,k n,zle _,refl _,?_,?_⟩
  · rw [bets,sigma0 (actIn _ _),zp]
    exact ll many g
  intro i _ b a
  by_cases p : ∃ j, j<n ∧ i=k j
  · obtain ⟨j,v,rfl⟩ := p
    exact correct d (live j v).2.2 a
  have z := (act_one d).mp a
  rw [outside _ b (fun j l e => p ⟨j,l,e⟩)] at z
  have s := z.2.1
  rw [sampled,lo_zero] at s
  exact (ir _ s).elim

end Signs
end MartinLR.Transfer

