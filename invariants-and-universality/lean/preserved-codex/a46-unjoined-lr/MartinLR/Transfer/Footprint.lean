import MartinLR.Transfer.OutputOracle
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {K' L' R'' F' G' W' P' H' T'' S' U'' : Fn M}
variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

def Through (k c q p i : N M) :=
  Schedule.Before ((J.board k).depth i) (S ((J.board k).left i)) (Flow.level c q) (Flow.cell c q p)

def Used (k c q p r : N M) :=
  ∃ i, i<J.last k ∧ Through J k c q p i ∧ recorded r ((J.board k).afterState i)

def Sees (k c q p : N M) (T T' : Real M) :=
  ∀ r, Used J k c q p (lo r) → Cut.below C.K (cutOf c) (lo r) → IU823FO.bit T r=IU823FO.bit T' r

theorem after_eq (k i : N M) : J.backlog k (S i)=(J.board k).afterState i := by
  rw [Journal.backlog,ite_eq_right (sn _),pred_s]

theorem usedPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (p : Computes C.o g) (r : Computes C.o f) :
    Check C.o (fun z => Used J (K' z) (a z) (b z) (g z) (f z)) := by
  let h := depthPC q c.right.left c.right.right.right.right
  let w := J.rowPC (k.ap ident.left) ident.right
  let v := C.run.leaf.ap (w.right.left.pair w.right.right.left)
  apply checkSome _ (J.lastPC.ap k)
  apply Check.both
  · exact beforePC w.right.left.right.right.left w.right.left.right.right.right.left.succ
      ((c.right.right.left.add h).ap ident.left)
      (((mulPC c.right.right.right.left (powerPC h)).add p).ap ident.left)
  exact Catalogue.memberPC v.right.right.left (r.ap ident.left)

theorem lagged (k : N M) : Inside (J.backlog k) :=
  ((Check.eq (ident (o:=C.o)) (kon 0)).choose (kon _) ((J.board k).afterPC.ap ident.prev)).1

theorem recorded_later {H' : Catalogue w} (eq : C.g=lists H'.rows X)
    (h : recorded r (J.backlog k i)) (l : i≤j) (b : j≤J.last k) :
    recorded r (J.backlog k j) := by
  apply IU823FO.D.ind (r:=fun j => i≤j → j≤J.last k → recorded r (J.backlog k j)) _ _ _ j l b
  · let z := Num.norm (V.root M)
    exact ((Num.const _).le z).imp ((z.le (Num.const _)).imp
      (containsD ((FnV.fixed (lagged J k)).call z).hi.hi.lo (Num.const _)))
  · intro v _
    rw [anti (zle _) v]
    exact h
  intro j ih v u
  rcases v with rfl|a
  · exact h
  exact (J.support_step eq (Sle.mp u) r).mpr
    (.inl (ih (ltS.mp a) (le_of_lt (Sle.mp u))))

theorem through_mono (e : p≤s) (v : Through J k c q p i) : Through J k c q s i :=
  earlier_trans v (stretch_mono _ (monoR _ e))

theorem Used.up (e : p≤s) (v : Used J k c q p i) : Used J k c q s i :=
  let ⟨j,r,b,h⟩ := v
  ⟨j,r,through_mono J e b,h⟩

theorem Sees.down (e : p≤s) (v : Sees J k c q s T T') : Sees J k c q p T T' :=
  fun r h => v r (Used.up J e h)

theorem all_earlier {H' : Catalogue w} (eq : C.g=lists H'.rows X)
    (v : Branches J k c x t a) (g : Active C c x p) (u : Used J k c (lo x) p r) :
    recorded r (a p) := by
  obtain ⟨i',b,_,_,h,s,_⟩ := landing J (v p g).2
  rw [branchDepth,branchLeft] at s
  obtain ⟨j,l,d,f⟩ := u
  have y := earlier_trans d s
  have z : j<i' := by
    rcases total i' j with (q|q)|q
    · subst i'
      exact (nlt y (stretch_lt _ (IU823FO.next _))).elim
    · have t := ((J.known (le_of_lt l)).2.2.2.2.2 i' q).1
      have a := earlier_trans y (earlier_trans (stretch_mono _ (le_of_lt (IU823FO.next _))) t)
      exact (nlt a (stretch_lt _ (IU823FO.next _))).elim
    exact q
  rw [←after_eq J] at f
  exact (unchanged r h).2 ((J.support_prior b r).mpr (recorded_later J eq f (Sle.mpr z) b))

theorem previous_below {H' : Catalogue w} (eq : C.g=lists H'.rows X)
    (v : Branches J k c x t a) (l : Cut.Limit C.K (cutOf c)) (g : Active C c x p)
    (n : p≠0) (u : Used J k c (lo x) p r) (h : Cut.below C.K (cutOf c) r) :
    Cut.below C.K (S (upper C c (a p))) r :=
  below_first J v l g n (.inr (all_earlier J eq v g u)) h

end Book
end Visits
end MartinLR.Transfer

