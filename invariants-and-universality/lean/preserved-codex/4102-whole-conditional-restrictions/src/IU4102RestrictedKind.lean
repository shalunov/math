import IU4102RestrictedBits
import IU4102RestrictedFilter

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

/-- Some restriction class is represented on the first side only. -/
def LocalOnly (s : Setting M) (h : Batch M) (d t k i : M.obj) : Prop :=
  ∃ m, ¬ ∃ n, Restricted s (shared (bookOf s h) d t k) d t k i m n

theorem shared_flip (b : Book M) (d t k : M.obj) : shared b d t k = shared b t d k :=
  M.ext _ _ fun _ => (shared_iff _ _ _ _ _).trans (and_comm.trans (shared_iff _ _ _ _ _).symm)

theorem local_only_code (d t k i : M.obj) :
    D A (fun _ => LocalOnly s h d t k i) := by
  apply D.exN
  apply D.neg
  apply D.exN
  exact restricted_code s (shared (bookOf s h) d t k) d t k i
    (Num.norm (V.last A)).up (Num.norm (V.last A.up))

theorem shared_left (b : Book M) (d t k : M.obj) :
    M.sub (shared b d t k) (alphabet b d k) :=
  fun _ hx => ((shared_iff _ _ _ _ _).mp hx).1

theorem shared_right (b : Book M) (d t k : M.obj) :
    M.sub (shared b d t k) (alphabet b t k) :=
  fun _ hx => ((shared_iff _ _ _ _ _).mp hx).2

/-- Equality on H of the discrete tag and the literal rho function. -/
def LetterMatch (s : Setting M) (H d t : M.obj) (u z a b : N M) : Prop :=
  let f := aliasFor s.P s.B s.C s.E d u z a
  let g := aliasFor s.P s.B s.C s.E t u z b
  tag f = tag g ∧ ∀ x, M.mem x H →
    rho s.P s.B s.C s.E d (plane s.P s.T z) u z f x =
    rho s.P s.B s.C s.E t (plane s.P s.T z) u z g x

def WordMatch (s : Setting M) (H d t : M.obj) (u z a b : N M) : Prop :=
  lo a = lo b ∧ ∀ j, j < lo a → LetterMatch s H d t u z (look a j) (look b j)

def Within (s : Setting M) (H d : M.obj) (u U : N M) :=
  ∀ j, j < lo U → M.mem (symbolAt s.P s.B s.C s.E d u (look U j)) H

#print axioms shared_flip
#print axioms local_only_code
end IU4102PreparedSplit
