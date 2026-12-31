import MartinLR.Grid.Replay
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 130000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Journal
variable (J : Journal C (join w X) e)

theorem id_lower (t : j ≤ J.last k) : S j ≤ (J.board k).idAt j := by
  apply D.ind (r:=fun j => j ≤ J.last k → S j ≤ (J.board k).idAt j) _ _ _ j t
  · let a := Num.norm (V.root M)
    exact (a.le (Num.const _)).imp (a.s.le ((FnV.fixed (J.board k).idPC.1).call a))
  · intro l
    exact ll (Sle.mpr (ltS.mpr (zle _))) (ll (J.increments k) (J.known l).2.2.2.2.1)
  intro j ih l
  exact Sle.mpr (llt (ih (le_of_lt (Sle.mp l))) (((J.known l).2.2.2.2.2 _ (IU823FO.next _)).2.2))

theorem id_unique (l : i ≤ J.last k) (q : j ≤ J.last m)
    (h : (J.board k).idAt i = (J.board m).idAt j) : k = m ∧ i = j := by
  have kk : k = m := by
    rcases total k m with (v|v)|v
    · exact v
    · exact False.elim (ne_of_lt (J.id_order l q v) h)
    exact False.elim (ne_of_lt (J.id_order q l v) h.symm)
  subst m
  refine ⟨rfl,?_⟩
  rcases total i j with (v|v)|v
  · exact v
  · exact False.elim (ne_of_lt (((J.known q).2.2.2.2.2 _ v).2.2) h)
  exact False.elim (ne_of_lt (((J.known l).2.2.2.2.2 _ v).2.2) h.symm)

def address (i k j : N M) := j ≤ J.last k ∧ (J.board k).idAt j = i

theorem addressPC (i : Computes C.o F) (k : Computes C.o G) (j : Computes C.o H) :
    Check C.o (fun z => J.address (F z) (G z) (H z)) :=
  (Check.le j (J.lastPC.ap k)).both (Check.eq (J.rowPC k j).right.right.left.left i)

def allocated (i : N M) := ∃ k, k < i ∧ ∃ j, j < i ∧ J.address i k j
theorem allocatedPC (v : Computes C.o F) :
    Check C.o (fun z => J.allocated (F z)) := by
  unfold allocated
  apply checkSome _ v
  apply checkSome _ (v.ap ident.left)
  exact J.addressPC (v.ap ident.left.left) ident.left.right ident.right

theorem has (l : j ≤ J.last k) : J.allocated ((J.board k).idAt j) :=
  ⟨k,Sle.mp (ll (J.increments _) (J.known l).2.2.2.2.1),j,Sle.mp (J.id_lower l),l,rfl⟩

def Locates (i u : N M) := ¬(J.allocated i ∧ ¬J.address i (lo u) (hi u))

theorem locate : ∃ f : Fn M, Computes C.o f ∧ ∀ i, J.Locates i (f i) := by
  apply choose_check
  · exact ((J.allocatedPC ident.left).both
      (J.addressPC ident.left ident.right.left ident.right.right).neg).neg
  intro i
  by_cases v : J.allocated i
  · obtain ⟨k,_,j,_,q⟩ := v
    exact ⟨cp k j,fun h => h.2 (by rw [lo_cp,hi_cp];exact q)⟩
  exact ⟨0,fun h => v h.1⟩

def coords := J.locate.choose
theorem coordsPC : Computes C.o J.coords := J.locate.choose_spec.1
theorem identifies (l : j ≤ J.last k) : J.coords ((J.board k).idAt j) = cp k j := by
  let i := (J.board k).idAt j
  have a : J.address i (lo (J.coords i)) (hi (J.coords i)) :=
    Classical.byContradiction fun h => J.locate.choose_spec.2 i ⟨J.has l,h⟩
  obtain ⟨u,v⟩ := J.id_unique a.1 l a.2
  exact (full_pair _).symm.trans ((congrArg (fun t => cp t _) u).trans (congrArg (cp k) v))
end Journal
end Schedule.Replay
end MartinLR.Grid
