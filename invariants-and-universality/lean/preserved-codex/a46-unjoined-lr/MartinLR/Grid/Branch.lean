import MartinLR.Grid.Flow
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 400000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Flow
variable {L : Flow C}

def block (c i : N M) := (childPlan i (Walk.exponent c) (Walk.height c)).bits
def cell (c i j : N M) := boundary (addr c) (block c i) j
def level (c i : N M) := dep c + block c i

def Current (L : Flow C) (c i j x t : N M) :=
  L.prior (level c i) (cell c i j) x (C.resumePos (frame c i j) x t)

theorem active (Z : Real M) (c i j : N M) :
    (Walk.index (frame c i j) < pow (Walk.bits (frame c i j)) ∧
      gate Z (frame c i j) = 1) ↔ live Z (dep c) (addr c) (block c i) j := by
  rw [gate_live]
  simp only [frame,Walk.bits,Walk.index,block,lo_cp,hi_cp]

theorem branch (d : Deep C.K L.p L.r L.h c) (l : Cut.Limit C.K (cutOf c))
    (ih : ∀ j, Cut.below C.K (cutOf c) j → L.Calls (S j))
    (h : live C.Z (dep c) (addr c) (block c i) j) (v : L.Current c i j x t) :
    ∃ y, C.O.Reaches (process (frame c i j) x t) (process (frame c i (S j)) y t) ∧
      (cell c i j < rank C.Z (level c i) → L.Current c i (S j) y t) ∧
      (cell c i j = rank C.Z (level c i) → L.final y (C.P.endTree (done y t))) := by
  let B := frame c i j
  let u := C.δ (Walk.key (lo B) x)
  let a := Walk.part B u
  let z := Walk.push B u t
  have e := (active _ _ _ _).mpr h
  have begin : C.O.Reaches (process B x t) (visit a x z) := by
    apply Ops.one C.run
    have h' : Walk.index B < pow (Walk.bits B) ∧
        (machine C.K C.Z C.δ (leaf C.f C.g)).gate B = 1 := e
    rw [Ops.process_eq,Ops.splitAt,ite_eq_left h']
    rfl
  have ans : Cut.Answer C.K (cutOf c) (lo (ledger x)) (ledger x) u := by
    have r := C.impl.dispatch.get (lo B) x
    rw [show lo B = c from lo_cp _ _] at r
    unfold u
    rw [show lo B = c from lo_cp _ _]
    exact r
  have ep : dep a = level c i := by
    simp only [a,Walk.part,B,frame,dep,Walk.node,level,block,Walk.bits,lo_cp,hi_cp]
  have ea : addr a = cell c i j := by
    simp only [a,Walk.part,B,frame,addr,Walk.node,cell,block,Walk.bits,Walk.index,lo_cp,hi_cp]
  have ok := ih _ (Cut.smaller ans (Ops.no_zero C.order l ans)) (hi a) x z
  have qa : cp (S (hi (pred u))) (hi a) = a := by simp only [a,Walk.part,Walk.node,hi_cp]
  rw [qa] at ok
  have first : C.resumePos B x t = C.P.go (visit a x z) := by
    rw [Course.resumePos,resumeAt,ite_eq_left (And.intro rfl e.1)]
    rfl
  obtain ⟨w,r,b⟩ := ok (d.split _ _ _) (by rw [ep,ea];exact h.2)
    (by rw [ep,ea,←first];exact v)
  let y := C.carry B (pred (lo (pred u))) w
  have on : onward B = frame c i (S j) := by
    simp only [B,onward,frame,Walk.index,lo_cp,hi_cp]
  have rt : C.O.Reaches (done w z) (process (frame c i (S j)) y t) := by
    apply Ops.one C.run
    rw [←on];exact Ops.pop_eq C.O B u t w
  have keep : Preserves w y := reserving _ _ _ _
  refine ⟨y,Ops.chain C.run begin (Ops.chain C.run r rt),?_,?_⟩
  · intro g
    have b' := b.1 (by rw [ep,ea];exact g)
    unfold z at b'
    rw [ep,ea,C.restart,on] at b'
    have next' : S (cell c i j) = cell c i (S j) := (bound_step _ _ _).symm
    rw [next'] at b'
    exact L.forward (earlier_eq _ _) keep b'
  intro g
  have b' := b.2 (by rw [ep,ea];exact g)
  unfold z at b'
  rw [C.completeTree] at b'
  exact L.after keep b'

def Partial (L : Flow C) (c i x t j : N M) :=
  ∃ y, C.O.Reaches (process (frame c i 0) x t) (process (frame c i j) y t) ∧ L.Current c i j y t

theorem partialD (L : Flow C) (c i x t : N M) : LocalPred M (L.Partial c i x t) := by
  intro Γ A I a
  let y := Num.norm (V.last A)
  let b := (Num.const c).cp ((Num.const i).cp a.up)
  apply D.exN
  apply D.and (Ops.reachesD C.run (Num.const _) ((Num.const _).cp (b.cp (y.cp (Num.const _)))))
  exact L.priorD (Num.const _) ((Num.const _).add a.up) y (C.resumeD b y (Num.const _))

theorem through (d : Deep C.K L.p L.r L.h c) (l : Cut.Limit C.K (cutOf c))
    (ih : ∀ j, Cut.below C.K (cutOf c) j → L.Calls (S j))
    (v : L.Current c i 0 x t)
    (h : ∀ j, j < n → j < pow (block c i) ∧ cell c i j < rank C.Z (level c i)) :
    L.Partial c i x t n := by
  apply D.ind (r:=fun j => j ≤ n → L.Partial c i x t j) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp (L.partialD _ _ _ _ j)
  · exact fun _ => ⟨x,⟨0,Ops.start C.run _⟩,v⟩
  intro j u q
  obtain ⟨y,r,b⟩ := u (le_of_lt (Sle.mp q))
  obtain ⟨a,e⟩ := h j (Sle.mp q)
  obtain ⟨w,s,p,_⟩ := branch d l ih ⟨a,le_of_lt e⟩ b
  exact ⟨_,Ops.chain C.run r s,p e⟩
end Flow
end Schedule.Replay
end MartinLR.Grid
