import IU862CommuteLaw

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4300000
set_option maxRecDepth 6200

def Swapped (M : Model.{u}) (laws' laws : M.obj) :=
  read M laws' (0 : N M).v = read M laws (1 : N M).v ∧
  read M laws' (1 : N M).v = read M laws (0 : N M).v ∧
  ∀ i : N M, 1 < i → read M laws' i.v = read M laws i.v

def SwapTape (x : Real M) :=
  HeadTailInterleave (IU881.row M x 1)
    (HeadTailInterleave (IU881.row M x 0) (TailTape M (TailTape M x)))

theorem swap_head (x : Real M) : IU881.row M (SwapTape x) 0 = IU881.row M x 1 :=
  firstRowInterleave _ _

theorem swap_second (x : Real M) : IU881.row M (SwapTape x) 1 = IU881.row M x 0 := by
  change IU881.row M (SwapTape x) (S 0) = _
  rw [SwapTape,row_succ_interleave,firstRowInterleave]

theorem swap_tail (x : Real M) :
    TailTape M (TailTape M (SwapTape x)) = TailTape M (TailTape M x) := by
  rw [SwapTape,tailRowInterleave,tailRowInterleave]

theorem tail_head (x : Real M) : IU881.row M (TailTape M x) 0 = IU881.row M x 1 := by
  have h := row_succ_interleave (IU881.row M x 0) (TailTape M x) 0
  rw [headTail_eta] at h
  exact h.symm

theorem swap_involution (x : Real M) : SwapTape (SwapTape x) = x := by
  rw [SwapTape,swap_head,swap_second,swap_tail,← tail_head,headTail_eta,headTail_eta]

def SwapClopenMass (M : Model.{u}) (laws laws' : M.obj) :=
  ∀ E E', InternallyClopen M E → InternallyClopen M E' →
    (∀ x : Real M, M.mem x.v E ↔ M.mem (SwapTape x).v E') →
      read M (ProductClopen M laws) E = read M (ProductClopen M laws') E'

end IU862.Native.Arithmetic
end
