import MartinLR.Grid.Copy
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

def Earlier (u v : N M) := Before (dAt u) (S (aAt u)) (dAt v) (aAt v)
def Ordered (P : Engine M) (f g : Fn M) (p k j : N M) :=
  ∀ i, i < j → Earlier (P.point f g p k i) (P.point f g p k j)

def Contains (v u d : N M) :=
  dAt u ≤ d ∧ number (dAt u) (wordAt v) = aAt u
def Lineage (P : Engine M) (f g : Fn M) (p k v d : N M) :=
  ∀ i, i < k → P.Ordered f g p i (look p i) ∧ Contains v (P.point f g p i (look p i)) d

def Shape (P : Engine M) (f g : Fn M) (p k j : N M) :=
  let v := P.point f g p k j
  let d := depthAt (P.history f g p k)
  aAt v < pow (dAt v) ∧ d+P.exponent k ≤ dAt v ∧
    P.Ordered f g p k j ∧ P.Lineage f g p k v d
def Good (P : Engine M) (f g : Fn M) (p k j s : N M) :=
  let v := P.point f g p k j
  let n := sizeAt f v
  n ≤ s ∧ dAt v ≤ s ∧ P.Within f g p k j n ∧ P.Shape f g p k j ∧
    ∀ i, i < j → sizeAt f (P.point f g p k i) ≤ n

def Pass (P : Engine M) (f g : Fn M) (p k j s : N M) :=
  p < s ∧ j < s ∧ Reader.previous k p = p ∧ ∀ i, i < S j → P.Good f g p k i s

def answer (P : Engine M) (f g : Fn M) (p k j : N M) :=
  let v := P.point f g p k j
  cp 1 (cp (depthAt (P.history f g p k)) (cp (wordAt v) (cp (sizeAt f v) (S (aAt v)))))

def record (P : Engine M) (b p k j s : N M) :=
  let f := P.query b
  let g := source P.descriptions b
  if P.Pass f g p k j s then P.answer f g p k j else 0

def reader (P : Engine M) (i : N M) :=
  P.record (lo i) (lo (hi (hi (hi i)))) (lo (hi i)) (hi (hi (hi (hi i)))) (lo (hi (hi i)))

theorem read (X : Real M) (P : Engine M) (k s p j : N M) :
    Reader.read P.reader X k s p j = P.record (Cyl X s) p k j s := by
  simp only [Reader.read,reader,Reader.index,lo_cp,hi_cp]

theorem present (X : Real M) (P : Engine M) (k s p j : N M) :
    Reader.present (Reader.read P.reader X k s p j) ↔
    P.Pass (P.query (Cyl X s)) (source P.descriptions (Cyl X s)) p k j s := by
  rw [read,record]
  split
  next h => exact iff_of_true (lo_cp _ _) h
  next h => exact iff_of_false (fun z => nlt (show (1:N M) ≤ 0 by rw [←z]; exact lo_le _) one_pos) h

theorem answerEq (z : Reader.present (Reader.read P.reader X k s p j)) :
    Reader.read P.reader X k s p j =
      P.answer (P.query (Cyl X s)) (source P.descriptions (Cyl X s)) p k j := by
  rw [read,record,ite_eq_left ((present _ _ _ _ _ _).mp z)]

theorem Ordered.mono (h : P.Ordered f g p k j)
    (a : ∀ i, i ≤ j → P.point f g p k i = P.point f' g' p k i) :
    P.Ordered f' g' p k j := by
  intro i l
  rw [←a i (le_of_lt l),←a j (refl _)]
  exact h i l

namespace Copies
variable {o' : Fn M} (z' : Copies f g f' g' n) (u : Ready o P f g) (u' : Ready o' P f' g')
include z' u u'

theorem answer_same (a : P.Within f g p k j n) :
    P.answer f g p k j = P.answer f' g' p k j := by
  have h := z'.histories u u' (p':=p) a.1 (fun _ _ => rfl) (refl _)
  have y := z'.atPoint u u' (p':=p) a (fun _ _ => rfl) (refl _)
  simp only [answer,←h,←y,z'.length a.2.1]

theorem keepsTimes (a : P.Times f g p k j n)
    (h : P.history f g p k = P.history f' g' p k) : P.Times f' g' p k j n := by
  constructor
  · unfold Used
    rw [←z'.points u u' a h (refl _),←z'.left a.1]
    exact a.1
  intro i l
  have t := a.2 _ l
  unfold Closed Used
  rw [←z'.points u u' a h (le_of_lt l),←z'.left t.1,←z'.right t]
  exact t

theorem carries (a : P.Within f g p k j n) :
    P.Within f' g' p k j n := by
  have h {i} := z'.histories u u' (i:=i) (p':=p) a.1 (fun _ _ => rfl)
  exact ⟨fun i l => z'.keepsTimes u u' (a.1 _ l) (h (le_of_lt l)),
    z'.keepsTimes u u' a.2 (h (refl _))⟩

theorem shape (a : P.Within f g p k j n) (b : P.Shape f g p k j) :
    P.Shape f' g' p k j := by
  have h := z'.histories u u' (p':=p) a.1 (fun _ _ => rfl) (refl _)
  have y {i} := z'.atPoint u u' (i:=i) (p':=p) a (fun _ _ => rfl)
  have m {i t} := z'.atPrior u u' (i:=i) (t:=t) (p':=p) a.1 (fun _ _ => rfl)
  obtain ⟨d,r,o,l⟩ := b
  simp only [Shape,←y (refl _),←h]
  refine ⟨d,r,o.mono (fun _ => y),fun i t => ?_⟩
  rw [←m t (refl _)]
  exact ⟨(l i t).1.mono (fun _ => m t),(l i t).2⟩
end Copies
end Engine
end Schedule.Replay
end MartinLR.Grid
