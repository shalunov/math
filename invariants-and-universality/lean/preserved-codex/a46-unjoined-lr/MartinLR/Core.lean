import FirstJump.InternalCore
import FirstJump.Minima.Internal.Random

/-! Common model types. The bound and ordering predicates in this file
are arguments to definitions only. Their interpretations are supplied
by the hierarchy and rank modules. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
universe u
variable {M : Model.{u}}

/-- Ordinary LR comparison, including the direction of the inclusion. -/
def LR (A B : Real M) := ∀ z, MartinLof B z → MartinLof A z

/-- The fixed universal level, with the paper's level one numbered zero. -/
def Minimum (x m : Real M) :=
  ¬OpenAt (Joint.test x) 0 m ∧
    ∀ z, ¬OpenAt (Joint.test x) 0 z → FirstJump.Minima.Internal.LexLE m z

/-- No global function choosing output representatives. -/
def Preserves (F : Real M → M.obj) (x : Real M) :=
  ∀ A, F x = degree A → ∀ m, Minimum x m → MartinLof A m

def BoundedAt (H : Real M → Real M → Prop) (F : Real M → M.obj) (x : Real M) :=
  ∃ A B : Real M, F x = degree A ∧ H x B ∧ LR A B

def RankedAt (R : Real M → Real M → Prop) (F : Real M → M.obj) (x : Real M) :=
  ∃ A D : Real M, F x = degree A ∧ TLe D A ∧ MartinLof x D ∧ R x D

def Statement (H : Real M → Real M → Prop) :=
  ∀ F : Real M → M.obj, DegreeMap F → OnCone (Raises F) →
    FirstJump.Internal.Cofinal (BoundedAt H F) → OnCone (FirstJump.Internal.AboveJump F)

end MartinLR
