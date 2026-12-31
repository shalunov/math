import MartinLR.Grid.Control
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 290000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

namespace Copies
variable {o' : Fn M} {v : N M}
variable (cpz : Copies f g f' g' n)
include cpz
theorem left (h : Used f v n) : leftAt f v = leftAt f' v := cpz.times _ h.1 h.2
theorem right (h : Closed f v n) : rightAt f v = rightAt f' v := cpz.times _ h.2.1 h.2.2

theorem length (h : Used f v n) : sizeAt f v = sizeAt f' v := by
  change Schedule.length _ _ _ _ (leftAt f v) = Schedule.length _ _ _ _ (leftAt f' v)
  rw [cpz.left h]

theorem final (P : Engine M) (h : Used f v n) (k : N M) :
    P.finalAt f k v = P.finalAt f' k v := by
  rw [finalAt,finalAt,endAt,endAt,cpz.length h]

theorem step (P : Engine M) (h : Closed f v n) :
    P.continueAt f g v = P.continueAt f' g' v := by
  rw [continueAt,continueAt,←cpz.length h.1,←cpz.right h]
  simp only [storeLeaf,effects,ite_eq_right h.2.1,cpz.sets _ h.2.2]

variable (u : Ready o P f g) (u' : Ready o' P f' g')
include u u'

theorem points (h : P.Times f g p k j n)
    (same : P.history f g p k = P.history f' g' p' k) (l : i ≤ j) :
    P.point f g p k i = P.point f' g' p' k i := by
  apply D.ind (r:=fun i => i ≤ j → P.point f g p k i = P.point f' g' p' k i) _ _ _ i l
  · let a := Num.norm (V.root M)
    exact (a.le (Num.const _)).imp ((u.pointD (Num.const _) (Num.const _) a).eq
      (u'.pointD (Num.const _) (Num.const _) a))
  · intro _
    rw [u.zeroP,u'.zeroP,same]
  intro i ih t
  rw [u.nextP,u'.nextP,cpz.step P (h.2 i (Sle.mp t)),ih (le_of_lt (Sle.mp t))]

theorem histories (h : P.Route f g p k n) (b : ∀ i, i < k → look p i = look p' i) (l : i ≤ k) :
    P.history f g p i = P.history f' g' p' i := by
  apply D.ind (r:=fun i => i ≤ k → P.history f g p i = P.history f' g' p' i) _ _ _ i l
  · let a := Num.norm (V.root M)
    exact (a.le (Num.const _)).imp ((u.historyD (Num.const _) a).eq (u'.historyD (Num.const _) a))
  · intro _
    rw [u.zeroH,u'.zeroH]
  intro i ih t
  have y := Sle.mp t
  have r := cpz.points u u' (h _ y) (ih (le_of_lt y)) (refl _)
  rw [u.nextH,u'.nextH,cpz.final P (h _ y).1,r,b i y]

theorem atPoint (h : P.Within f g p k j n) (b : ∀ i, i < k → look p i = look p' i)
    (l : i ≤ j) : P.point f g p k i = P.point f' g' p' k i :=
  cpz.points u u' h.2 (cpz.histories u u' h.1 b (refl _)) l

theorem atPrior (h : P.Route f g p k n) (b : ∀ i, i < k → look p i = look p' i)
    (l : i < k) (m : t ≤ look p i) : P.point f g p i t = P.point f' g' p' i t :=
  cpz.points u u' (h _ l) (cpz.histories u u' h b (le_of_lt l)) m
end Copies

theorem Times.shorten (h : P.Times f g p k j n) (l : i ≤ j) :
    P.Times f g p k i n := by
  refine ⟨?_,fun b v => h.2 b (tll v l)⟩
  rcases l with rfl|t
  · exact h.1
  exact (h.2 i t).1

theorem Effective.copies (u : Effective P w e) (b : Agree X Y n) (l : n ≤ t) (s : N M) (l0 : n ≤ s) :
    Copies (P.query (Cyl X s)) (source P.descriptions (Cyl X s))
      (P.query (Cyl Y t)) (source P.descriptions (Cyl Y t)) n := by
  have z : Agree X (sample (Cyl X s)) s := agreeCyl (sample_mem _)
  have y : Agree Y (sample (Cyl Y t)) t := agreeCyl (sample_mem _)
  constructor
  · intro i
    rw [←full_pair i]
    intro p q
    have a := (probe_spec (u.first X s (lo i) (hi i))).1 p
    exact ((probe_spec (u.first Y t (lo i) (hi i))).2 _
      ((first_local b q w).mp a.1) (ll q l)).symm
  intro r h m a
  exact full_same u.table (X:=sample (Cyl X s)) (Y:=sample (Cyl Y t))
      (s:=r) (fun i hi => ((z i (tll hi (ll h l0))).symm.trans
        ((b i (tll hi h)).trans (y i (tll hi (ll h l)))))) m a
end Engine
end Schedule.Replay
end MartinLR.Grid
