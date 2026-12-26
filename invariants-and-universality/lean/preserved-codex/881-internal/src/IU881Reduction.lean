import IU881Stability
/-!
One checked reduction of the entire printed assertion. The three
remaining obstructions are stated on the very same model. No proof of
their impossibility is claimed here.
-/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000


def hasMatching (M : Model.{u}) (I a J b : M.obj) :=
  ∃ s, Maps M J I s ∧
    (∀ j k, M.mem j J → M.mem k J → read M s j = read M s k → j = k) ∧
    ∀ j, M.mem j J → TLe (view M (read M a (read M s j))) (view M (read M b j))

/-- The exact remaining necessity task is for a realizing map all of
whose output coordinates lack a conditional constant on a cone.
The outer quantifier is still Martin. -/
def unmatched (M : Model.{u}) (I a J b : M.obj) :=
  ¬ hasMatching M I a J b ∧
  ∃ f, Maps M (source M I) (source M J) f ∧
    (∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔ M.mem (pull M (source M I) f B) (outer M I a))) ∧
    (cones M fun d => Fair M fun z => below M d (first M (output M I a f d z))) ∧
    ∀ j, M.mem j J →
      (cones M fun d => ∀ t, ¬ Fair M (fun z => coord M I a f j d z = t)) ∧
      ∀ h, Maps M (degrees M) (degrees M) h →
        cones M (fun d => Fair M fun z => coord M I a f j d z ≠ read M h d)

/-- In the sufficiency branch each proposed internal graph has a
distinguishing internal event. -/
def failedLift (M : Model.{u}) (I a J b : M.obj) :=
  hasMatching M I a J b ∧
    ∀ h, Maps M (vectors M I) (vectors M J) h →
      ∃ B, M.sub B (vectors M J) ∧
        ¬ (M.mem B (coins M J b) ↔ M.mem (pull M (vectors M I) h B) (coins M I a))

def BadMatching (M : Model.{u}) :=
  ∃ I a J b, lists M I a ∧ lists M J b ∧ I ≠ M.empty ∧ J ≠ M.empty ∧
    (unmatched M I a J b ∨ failedLift M I a J b)

theorem matching_failure (ad : AD M) {I a J b : M.obj}
    (ia : lists M I a) (jb : lists M J b) (bad : ¬ cancellation M I a J b) :
    BadMatching M := by
  have neg : ¬ RK M (vectors M J) (coins M J b) (vectors M I) (coins M I a) :=
    fun h => bad (iff_of_true (retain_outer h) h)
  have red : RK M (source M J) (outer M J b) (source M I) (outer M I a) :=
    Classical.byContradiction fun no => bad (iff_of_false no neg)
  have proper : ¬ Fair M (fun _ => False) := fun u => neg (inner_if_bad_coin u)
  have hi : I ≠ M.empty := by rintro rfl; exact neg (empty_source ad red)
  have hj : J ≠ M.empty := by rintro rfl; exact neg (empty_target _ _ _)
  refine ⟨I,a,J,b,ia,jb,hi,hj,?_⟩
  by_cases e : hasMatching M I a J b
  · right
    refine ⟨e,fun h hh => ?_⟩
    have u : ¬ ∀ B, M.sub B (vectors M J) →
        (M.mem B (coins M J b) ↔ M.mem (pull M (vectors M I) h B) (coins M I a)) :=
      fun w => neg ⟨h,hh,w⟩
    obtain ⟨B,k⟩ := Classical.not_forall.mp u
    exact ⟨B,Classical.not_imp.mp k⟩
  · obtain ⟨f,hf,t⟩ := red
    exact .inl ⟨e,f,hf,t,leading_of_reduction ad hf t,fun j h =>
      ⟨no_conditional_constant ad proper hf t h,fun p hp => exclude_leader_only ad hf t j h p hp⟩⟩

/-- A counterexample to either printed clause yields one of the
following exact internal obstructions. -/
theorem counterexample_reduction (M : Model.{u}) (bad : ¬ Printed M) :
    AD M ∧ ¬ Fair M (fun _ => False) ∧
      (BadMatching M ∨ BadSections M ∨ BadSlice M) := by
  unfold Printed at bad
  obtain ⟨ad,h⟩ := Classical.not_imp.mp bad
  obtain ⟨I,h⟩ := Classical.not_forall.mp h
  obtain ⟨a,h⟩ := Classical.not_forall.mp h
  obtain ⟨ia,h⟩ := Classical.not_imp.mp h
  by_cases r : rigidity M I a
  · have m := fun u => h ⟨u,r⟩
    obtain ⟨J,t⟩ := Classical.not_forall.mp m
    obtain ⟨b,t⟩ := Classical.not_forall.mp t
    obtain ⟨jb,t⟩ := Classical.not_imp.mp t
    refine ⟨ad,fun e => ?_,.inl (matching_failure ad ia jb t)⟩
    have inner := inner_if_bad_coin (I:=I) (a:=a) (J:=J) (b:=b) e
    exact t (iff_of_true (retain_outer inner) inner)
  · refine ⟨ad,?_,.inr (rigidity_failure ad r)⟩
    intro e
    exact r (fun _ u _ ge => (no_false_from_U u ge e).elim)
end IU881
