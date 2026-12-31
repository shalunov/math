import MartinLR.Grid.Play
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

structure Journal (C : Course M) (U : Real M) (e : N M) where
  F : Fn M
  compiled : Computes C.o F
  crossed : Guarded U C.Z e C.f
  rankPC : Computes C.o (IU823FO.bit C.Z)
  runs : ∀ c x, C.O.Reaches (visit c x 0) (done (F (cp c x)) 0)

namespace Journal
variable (J : Journal C U e)

def states := series J.F C.P.exponent
def board (k : N M) : Board C := ⟨k,J.states k⟩
def output (k) := J.F (cp (J.board k).top (J.board k).initial)
def row (k j) := (J.board k).V j

theorem statesPC : Computes C.o J.states := seriesPC J.compiled C.active.power
theorem rowPC (k : Computes C.o B) (j : Computes C.o V) :
    Computes C.o (fun z => J.row (B z) (V z)) :=
  C.active.cursorPC' k (J.statesPC.ap k) j

theorem atRoot (k) : Ends C.Z (recent (J.states k)) :=
  ends_all C.order C.run C.impl.dispatch J.compiled C.active.power J.runs k
theorem next (k) : J.states (S k) = finish k (J.output k) :=
  series_s J.compiled C.active.power k

def IsEnd (k j : N M) :=
  (J.board k).Terminal j ∧
  ∀ i, i < j → (J.board k).left i < rank C.Z ((J.board k).depth i)

theorem endPC : Check C.o (fun z => J.IsEnd (lo z) (hi z)) := by
  have a := J.rowPC ident.left ident.right
  apply Check.both (Check.eq a.right.left.right.right.right.left
    (Walk.rankPC J.rankPC a.right.left.right.right.left))
  apply checkEvery _ ident.right
  have b := J.rowPC ident.left.left ident.right
  exact Check.lt b.right.left.right.right.right.left (Walk.rankPC J.rankPC b.right.left.right.right.left)

theorem exists_end (k) : ∃ j, J.IsEnd k j := by
  obtain ⟨j,h,_⟩ := (J.board k).play J.crossed (J.atRoot k) (J.runs _ _)
  exact ⟨j,h.2.1,fun _ t => (h.2.2 _ t).2⟩

def last := (choose_check (P:=J.IsEnd) J.endPC J.exists_end).choose
theorem lastPC : Computes C.o J.last := (choose_check (P:=J.IsEnd) J.endPC J.exists_end).choose_spec.1

theorem transcript (k) :
    let D := J.board k
    let j := J.last k
    D.Last j ∧ C.P.endAt C.f (D.V j) = done (J.output k) 0 ∧
      recent (J.output k) = nodeAt (D.V j) ∧ previous (J.output k) = D.len j ∧ D.idAt j < lo (J.output k) := by
  obtain ⟨j,h,t⟩ := (J.board k).play J.crossed (J.atRoot k) (J.runs _ _)
  have a : J.IsEnd k (J.last k) := (choose_check (P:=J.IsEnd) J.endPC J.exists_end).choose_spec.2 k
  have v : J.last k = j := by
    rcases total (J.last k) j with (r|r)|r
    · exact r
    · exact False.elim (ne_of_lt (h.2.2 _ r).2 a.1)
    exact False.elim (ne_of_lt (a.2 _ r) h.2.1)
  rw [v]
  exact ⟨h,t⟩

theorem known (l : i ≤ J.last k) : (J.board k).Listed i := (J.transcript k).1.known l
theorem history (p k : N M) (y : ∀ i, i < k → look p i = J.last i)
    (l : j ≤ k) : C.P.history C.f C.g p j = J.states j := by
  apply D.ind (r:=fun i => i ≤ k → C.P.history C.f C.g p i = J.states i) _ _ _ j l
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp ((C.active.historyD (Num.const _) i).eq
      ((FnV.fixed J.statesPC.1).call i))
  · intro _
    rw [C.active.zeroH,states,series_zero J.compiled C.active.power]
  intro i ih t
  have x := Sle.mp t
  rw [C.active.nextH,y i x,Engine.point,ih (le_of_lt x),J.next]
  change C.P.finalAt C.f i ((J.board i).V (J.last i)) = _
  rw [finalAt,(J.transcript i).2.1,done,hi_cp,lo_cp]

def choices (k) := tab k J.last
theorem choices_at (l : i < k) : look (J.choices k) i = J.last i := look_tab J.lastPC.1 l
theorem canonical (k) : Reader.previous k (J.choices k) = J.choices k :=
  tab_mono_eq (Lottery.look_in _) J.lastPC.1 (fun _ q => J.choices_at q)
theorem points (l : i ≤ k) (j) :
    C.P.point C.f C.g (J.choices k) i j = (J.board i).V j := by
  rw [Engine.point,J.history _ k (fun _ => J.choices_at) l];rfl
end Journal
end Schedule.Replay
end MartinLR.Grid
