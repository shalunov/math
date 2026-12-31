import MartinLR.Transfer.UniformPrior
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

def FindAt (u p : N M) :=
  let k := lo u
  let c := lo (hi u)
  let x := lo (hi (hi u))
  let t := lo (hi (hi (hi u)))
  let j := hi (hi (hi (hi u)))
  ¬ (Locate J k c x t j ∧ ¬Present J k c x t j p)

theorem choose_at : ∃ g, Computes C.o g ∧ ∀ i, FindAt J i (g i) := by
  apply RR.Internal.choose_check
  · let k := (ident (M:=M) (o:=C.o)).left.left
    let d := (ident (M:=M) (o:=C.o)).left.right
    exact ((locatePC J k d.left d.right.left d.right.right.left d.right.right.right).both
      (presentAll J k d.left d.right.left d.right.right.left d.right.right.right ident.right).neg).neg
  intro z
  by_cases h : Locate J (lo z) (lo (hi z)) (lo (hi (hi z))) (lo (hi (hi (hi z))))
      (hi (hi (hi (hi z))))
  · obtain ⟨i,_,r,_,p⟩ := h
    exact ⟨_,fun g => g.2 p⟩
  exact ⟨0,fun g => h g.1⟩

def chosen (k c x t j : N M) :=
  (choose_at J).choose (cp k (cp c (cp x (cp t j))))
def branch (k c x t j : N M) := lo (chosen J k c x t j)

theorem branchPC (k : Computes C.o K') (c : Computes C.o a) (x : Computes C.o b)
    (t : Computes C.o F') (j : Computes C.o f) :
    Computes C.o (fun z => branch J (K' z) (a z) (b z) (F' z) (f z)) :=
  ((choose_at J).choose_spec.1.ap (k.pair (c.pair (x.pair (t.pair j))))).left

theorem branchIn (k c x t : N M) : Inside (branch J k c x t) :=
  (branchPC J (kon _) (kon _) (kon _) (kon _) ident).1

theorem branch_ok (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c)) :
    Branches J k c x t (branch J k c x t) := by
  intro j h
  have m := (choose_at J).choose_spec.2 (cp k (cp c (cp x (cp t j))))
  simp only [FindAt,lo_cp,hi_cp] at m
  have s : Present J k c x t j (chosen J k c x t j) :=
    Classical.byContradiction (fun r => m ⟨found J v l h,r⟩)
  refine ⟨s.1,⟨_,s.2.1⟩,?_,?_,(prior_iff J _ _ _ _).mpr ⟨_,s.2.2⟩⟩
  · exact v.2.1.split _ _ _
  rw [branchLeft,branchDepth]
  exact h.2

end Visits
end MartinLR.Transfer
