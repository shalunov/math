import IU4101PhysicalLabelWord

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101FirstSuccessorRecords IU4101FirstSuccessorAlphabet IU4101OrderedNumericWords
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLabelWord Classical
noncomputable section
namespace IU4101PhysicalMainWindow
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 67000000
set_option maxRecDepth 17000

theorem initial_word_retained (P : RawPlan M) (q n : N M) :
    Initial (initialWord P q) (wordPrefix P q n) := by
  let F (n : N M) := Initial (initialWord P q) (wordPrefix P q n)
  have dc : IU823FO.D (base M) (fun x => F (asN M x)) :=
    initial_code (Num.const (initialWord P q)) (word_prefix_code P (Num.const q) (Num.norm (V.root M)))
  apply IU823FO.D.ind (r:=F) dc _ _ n
  · unfold F
    rw [word_prefix_zero]
    exact initial_refl _
  · intro i ih
    unfold F
    rw [word_prefix_succ]
    exact initial_trans ih (initial_trans (initial_snoc _ _) (append_left _ _))

private theorem zero_plus (n : N M) : plus (0 : N M) n = n := by
  let d := Num.norm (V.root M)
  apply IU823FO.D.ind (r:=fun n => plus 0 n = n) (((Num.const 0).add d).eq d) _ _ n
  · exact plus_zero_right 0
  · intro i h
    rw [plus_succ_right,h]

theorem main_as_actual_block (P : RawPlan M) (q : N M) :
    ∃ shift : N M, ∀ j : N M, j < lo (main q) →
      plus shift j < lo (physicalWord P q) ∧ look (physicalWord P q) (plus shift j) = look (main q) j := by
  have pre : Initial (initialWord P q) (physicalWord P q) := initial_word_retained P q _
  by_cases h : lo (parentPart q) = 0
  · have e : initialWord P q = main q := by simp only [initialWord,h,ite_true]
    rw [e] at pre
    exact ⟨0,fun j hj => by simpa only [zero_plus] using And.intro (tll hj pre.1) (pre.2 j hj)⟩
  · have e : initialWord P q = append (liftedParent P q) (main q) := by simp only [initialWord,h,ite_false]
    rw [e] at pre
    refine ⟨lo (liftedParent P q),fun j hj => ?_⟩
    have k : plus (lo (liftedParent P q)) j < lo (append (liftedParent P q) (main q)) :=
      (append_length _ _).symm ▸ plus_strict_right _ hj
    exact ⟨tll k pre.1,(pre.2 _ k).trans (append_read_right _ _ hj)⟩

def setMain (q a : N M) :=
  cp (sRank q) (cp (rRank q) (cp (tests q)
    (cp (parentPart q) (cp (integer q) (cp a (triples q))))))

theorem set_main_code {q a : Γ → N M} (d : Num A q) (da : Num A a) :
    Num A (fun x => setMain (q x) (a x)) :=
  d.lo.cp (d.hi.lo.cp (d.hi.hi.lo.cp (d.hi.hi.hi.lo.cp
    (d.hi.hi.hi.hi.lo.cp (da.cp d.hi.hi.hi.hi.hi.hi)))))

theorem set_main_exact (q a : N M) :
    sRank (setMain q a) = sRank q ∧ rRank (setMain q a) = rRank q ∧ tests (setMain q a) = tests q ∧
      parentPart (setMain q a) = parentPart q ∧ integer (setMain q a) = integer q ∧
      main (setMain q a) = a ∧ triples (setMain q a) = triples q := by
  simp only [setMain,sRank,rRank,tests,parentPart,integer,main,triples,IU4101RenderedRestrictionWords.datum,
    recordPart,lo_cp,hi_cp,and_self]

/-- Place any desired internally finite list of upper distinguishing
tests as a complete contiguous part of the actual new record word.
This does not change its required parent or ordered triples. -/
theorem inserted_main_window (P : RawPlan M) (q a : N M) :
    ∃ shift : N M, ∀ j : N M, j < lo a →
      plus shift j < lo (physicalWord P (setMain q a)) ∧
      look (physicalWord P (setMain q a)) (plus shift j) = look a j := by
  have h := main_as_actual_block P (setMain q a)
  rwa [(set_main_exact q a).2.2.2.2.2.1] at h

end IU4101PhysicalMainWindow
