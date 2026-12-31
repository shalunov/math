import MartinLR.Grid.Tick
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp
variable {δ res : Fn M} {μ : N M}

def ReadyVisit (f : Fn M) (β : N M) := ∀ a x t, Halts f (visit (cp β a) x t)
theorem readyD (u : Inside f) : LocalPred M (ReadyVisit f) := by
  intro Γ A I i
  let a := Num.norm (V.last A)
  let x := Num.norm (V.last A.up)
  let t := Num.norm (V.last A.up.up)
  apply D.allN
  apply D.allN
  apply D.allN
  exact haltsD u ((Num.const _).cp ((i.up.up.up.cp a.up.up).cp (x.up.cp t)))

theorem visits (h : Full K) (v : Dispatch K δ) (u : Inside (tick δ res μ)) (c x t : N M) :
    Halts (tick δ res μ) (visit c x t) := by
  have w (β) : ReadyVisit (tick δ res μ) β := by
    apply Cut.induction h (readyD u)
    intro b ih a y z
    let C := cp b a
    let r := δ (Walk.key C y)
    have ans : Cut.Answer K b (lo (ledger y)) (ledger y) r := by
      have p := v.get C y
      rw [show cutOf C = b from lo_cp _ _] at p
      exact p
    by_cases e : r = 0
    · apply halt u
      rw [visitTick,descend,ite_eq_left e]
    apply prepend u (visitTick _ _ _ _ _ _)
    rw [descend,ite_eq_right e]
    have z' := ih _ (Cut.smaller ans e)
    split
    · exact z' _ _ _
    next l =>
      let B := frame C (lo y) 0
      let W := Walk.advance y
      have eq : δ (Walk.key (lo B) W) = r := by
        simp only [r,Walk.key,ledger,W,B,frame,Walk.advance,lo_cp,hi_cp]
      change Halts _ (enterPart δ B W z)
      rw [enterPart,eq]
      exact z' _ _ _
  have g := w (lo c) (hi c) x t
  rwa [full_pair] at g

theorem hiBound (x : N M) : hi x ≤ x := by
  have a := cpR (lo x) (hi x)
  rwa [full_pair] at a

theorem popBound (e : lo t = 1) : hi (hi (hi t)) < t := by
  have g : hi t < plus (lo t) (hi t) := by
    rw [e,comm,show (1 : N M) = S 0 from rfl,ps,p0];exact next _
  have a : hi t < cp (lo t) (hi t) := tll g (ll (leT _) (leP _ _))
  rw [full_pair] at a
  exact llt (ll (hiBound _) (hiBound _)) a

theorem rises (h : Full K) (v : Dispatch K δ) (u : Inside (tick δ res μ)) (x t : N M) :
    Halts (tick δ res μ) (done x t) := by
  apply D.ind (r:=fun n => ∀ t, t < n → ∀ x, Halts (tick δ res μ) (done x t))
    _ _ _ (S t) t (next _) x
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    let y := Num.norm (V.last (base M).up)
    exact D.allN ((j.lt i.up).imp (D.allN (haltsD u ((Num.const _).cp (y.cp j.up)))))
  · exact fun _ l => False.elim (lt0 _ l)
  intro n ih a q y
  by_cases b : lo a = 1
  · apply prepend u (doneTick _ _ _ _ _)
    rw [rise,ite_eq_left b,resumeAt]
    split
    · exact visits h v u _ _ _
    exact ih _ (tll (popBound b) (ltS.mp q)) _
  apply halt u
  rw [doneTick,rise,ite_eq_right b]

theorem navigator (h : Full K) (v : Dispatch K δ) (a : Computes o δ) (b : Computes o res) (μ : N M) :
    ∃ F, Computes o F ∧ Search (tick δ res μ) F := by
  have u := tickPC a b μ
  apply search u
  intro x
  by_cases t : lo x = 1
  · have e : visit (lo (hi x)) (lo (hi (hi x))) (hi (hi (hi x))) = x := by
      rw [visit,←t,full_pair,full_pair,full_pair]
    rw [←e]
    exact visits h v u.1 _ _ _
  by_cases s : lo x = 0
  · have e : done (lo (hi x)) (hi (hi x)) = x := by
      rw [done,←s,full_pair,full_pair]
    rw [←e]
    exact rises h v u.1 _ _
  exact halt u.1 (by rw [tick,ite_eq_right t,ite_eq_right s])
end Schedule.Replay
end MartinLR.Grid
