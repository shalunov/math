import IU611OrderedLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem ordinalWinner (ad : ADPlus M) (hc : Cantor M c) (hu : Ordinals M u)
    (g : GraphOn M p c) (op : OD M w w p) (ou : OD M w w u) (oa : OD M w w a)
    (sm : RealImage M c a) (ne : a ≠ M.empty)
    (all : ∀ x, M.mem x a → Large M (fun v => ∃ i, Label M p u x v i)) :
    ∃ x, M.mem x a ∧ OD M w w x := by
  obtain ⟨x,hx⟩ := winnerExists ad hc p hu sm ne
  refine ⟨_,hx.1,?_⟩
  apply odFromThree op ou oa (P:=Winner M)
  · intro α Δ P U A X hp hu ha hx
    unfold Winner;repeat' first | apply pureBefore | pureStep
  exact fun _ => ⟨fun b => winnerUnique ad.ad g hu all b hx,fun e => e.symm ▸ hx⟩

/-- The parameter of the packet may be any object definable from w.
    There is no re-parameterization of the target conclusion. -/
theorem packetCoverage (ad : ADPlus M) (hc : Cantor M c)
    (code : ReadsGraph M c r u d b l f n) (ou : OD M w w u)
    (sm : M.AtMost t M.omega) (m : M.Map p c t) (o : M.Onto p c t)
    (op : OD M w w p) (k : Kernel M c p r) (ot : OD M w w t) :
    ∀ x, M.mem x t → OD M w w x := by
  intro y hy
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h⟩ := separate t (P:=fun x => ¬ OD M w w x)
    (by unfold OD; repeat' first | apply L.D.relativeOD | foStep)
  have oa : OD M w w a := by
    apply odFromTwo ot (leftOD w w) (P:=fun t w a => ∀ x, M.mem x a ↔ M.mem x t ∧ ¬ OD M w w x)
    · intro α Δ T W A ht hw ha
      repeat' first | apply odD | pureStep
    exact fun _ => ⟨fun g => z.ext _ _ (fun i => (g i).trans (h i).symm),fun e => e.symm ▸ h⟩
  have small := ((realSelf c).forward m o).sub (a:=a) (fun _ m => ((h _).mp m).1)
  have ne : a ≠ M.empty := fun e => z.empty_spec _ (e ▸ (h _).mpr ⟨hy,no⟩)
  have all : ∀ x, M.mem x a → Large M (fun v => ∃ i, Label M p u x v i) := by
    intro x hx
    obtain ⟨_,j,rfl⟩ := o _ ((h _).mp hx).1
    exact labelAvailable ad hc code sm m k j
  obtain ⟨_,mx,ox⟩ := ordinalWinner ad hc code.1.1 (graph m) op ou oa small ne all
  exact ((h _).mp mx).2 ox

end IU611.Fusion
