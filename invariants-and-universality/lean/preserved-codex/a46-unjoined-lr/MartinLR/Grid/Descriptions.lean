import MartinLR.Grid.Gather
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 260000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes
variable {o B N' R : Fn M} {s : N M}

/-- Input f (cp (cp n l) j) is the support list of the full table at
    length n, observation l, and dyadic integer 2^j. -/
def allowed (f : Fn M) (z : N M) := if hi z ≤ lo (lo z) then f z else 0

def descriptions (f : Fn M) (z : N M) :=
  let n := lo (lo z)
  let a := hi (lo z)
  let l := hi z
  if n ≤ l then gather (allowed f) (cp n l) (S a) else 0

def full (f : Fn M) (n a s : N M) := gather (descriptions f) (cp n a) (S s)

theorem allowedPC (v : Computes o f) : Computes o (allowed f) :=
  (Check.le ident.right ident.left.left).choose v (kon 0)
theorem descriptionsPC (v : Computes o f) : Computes o (descriptions f) :=
  (Check.le ident.left.left ident.right).choose
    (gatherPC (allowedPC v) (ident.left.left.pair ident.right) ident.left.right.succ) (kon 0)
theorem fullPC (v : Computes o f) (n : Computes o N') (a : Computes o B) (s : Computes o R) :
    Computes o (fun i => full f (N' i) (B i) (R i)) :=
  gatherPC (descriptionsPC v) (n.pair a) s.succ

theorem contains_empty (x : N M) : ¬contains 0 x :=
  fun ⟨_,h,_⟩ => lt0 _ (tll h (lo_le _))

theorem all_rows (v : Computes o f) (n a s x : N M) :
    contains (full f n a s) x ↔ ∃ l, n ≤ l ∧ l ≤ s ∧
      ∃ j, j ≤ n ∧ j ≤ a ∧ contains (f (cp (cp n l) j)) x := by
  rw [full,contains_gather (descriptionsPC v)]
  simp only [descriptions,lo_cp,hi_cp]
  constructor
  · rintro ⟨l,h,z⟩
    split at z
    next e =>
      rw [contains_gather (allowedPC v)] at z
      obtain ⟨j,t,u⟩ := z
      simp only [allowed,lo_cp,hi_cp] at u
      split at u
      next r => exact ⟨l,e,ltS.mp h,j,r,ltS.mp t,u⟩
      exact False.elim (contains_empty _ u)
    exact False.elim (contains_empty _ z)
  rintro ⟨l,e,h,j,b,c,u⟩
  refine ⟨l,ltS.mpr h,?_⟩
  rw [ite_eq_left e,contains_gather (allowedPC v)]
  exact ⟨_,ltS.mpr c,by simp only [allowed,lo_cp,hi_cp,ite_eq_left b,u]⟩

/-- Supplying all descriptions through s does not entitle the
    computation to query any tape position beyond this prefix. -/
theorem local_full (u : Computes o f) {p : Fn M} (v : Computes p g)
    (h : ∀ l, n ≤ l → l ≤ s → ∀ j, j ≤ n → j ≤ a →
      f (cp (cp n l) j) = g (cp (cp n l) j)) (x : N M) :
    contains (full f n a s) x ↔ contains (full g n a s) x := by
  rw [all_rows u,all_rows v]
  exact exists_congr fun l => and_congr_right fun b => and_congr_right fun c =>
    exists_congr fun i => and_congr_right fun d => and_congr_right fun e =>
      by rw [h l b c i d e]
end Schedule.Walk

end MartinLR.Grid
