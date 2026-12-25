import IUGregoryActualOriginalClassifierReadAndPin
import IUGregoryActualPrintedInjectiveNecessity
import IUGregoryActualClosedForbiddenSquareBank
import IUGregoryOriginalBaireStock
import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.GregoryPairs
open InvariantsUniversality.HomogeneousHost
open scoped Classical

/-- The original classifier comparison is Borel on the actual
enumeration and host-code tapes. It asserts injectivity of the
enumeration, true host membership, and equality of actual ranges. -/
def originalClassifierRelation (cH : EnumerationTest) (L : BorelReadBank) :
    Set (ValueList × ValueList) :=
  {p | Injective p.1 ∧ cH.eval p.2 ∧ range p.1 = range (L.read p.2)}

theorem originalClassifierRelation_borel (cH : EnumerationTest) (L : BorelReadBank) :
    MeasurableSet (originalClassifierRelation cH L) := by
  exact (firstJump_injectiveLists_borel.preimage measurable_fst).inter
    (((EnumerationTest.eval_borel cH).preimage measurable_snd).inter
      (measurable_rawRangeSetoid.preimage
        (measurable_fst.prodMk (L.measurable_read.comp measurable_snd))))

/-- The single closed bank carries a decoder for the original host
code. The closed presentation is not a choice of witnesses for each
range; it is a continuous parametrization of the whole Borel relation. -/
structure OriginalClosedClassifierCode (cH : EnumerationTest) (L : BorelReadBank) where
  forbidden : Set ForbiddenCylinder
  decode : Baire → ValueList
  continuous_decode : Continuous decode
  read : ∀ q w, AvoidsForbidden forbidden q w →
    (q,decode w) ∈ originalClassifierRelation cH L
  cover : ∀ q a, (q,a) ∈ originalClassifierRelation cH L →
    ∃ w, decode w = a ∧ AvoidsForbidden forbidden q w

theorem originalClosedClassifierCode_exists (cH : EnumerationTest) (L : BorelReadBank) :
    Nonempty (OriginalClosedClassifierCode cH L) := by
  have hBool : PolishSpace Bool := by
    let f : Bool→ℕ := fun x=>if x then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hi : Injective f := by
      intro i j h; cases i <;> cases j <;> simp_all [f]
    exact (hf.isClosedEmbedding hi).polishSpace
  let A := originalClassifierRelation cH L
  have hA : AnalyticSet A := (originalClassifierRelation_borel cH L).analyticSet
  rw [AnalyticSet] at hA
  rcases hA with empty | ⟨f,cf,rF⟩
  · let K : Set (ValueList×Baire) := ∅
    refine ⟨⟨closedForbiddenBank K,(fun _ => fun _ _ => false),continuous_const,?_,?_⟩⟩
    · intro q w h
      exact ((closedForbiddenBank_exact isClosed_empty q w).mp h).elim
    · intro q a h
      change (q,a) ∈ A at h
      rw [empty] at h
      exact h.elim
  · let K : Set (ValueList×Baire) := {p | p.1 = (f p.2).1}
    have hK : IsClosed K :=
      isClosed_eq continuous_fst (continuous_fst.comp (cf.comp continuous_snd))
    refine ⟨⟨closedForbiddenBank K,(fun w => (f w).2),continuous_snd.comp cf,?_,?_⟩⟩
    · intro q w h
      have e : q = (f w).1 := (closedForbiddenBank_exact hK q w).mp h
      change (q,(f w).2) ∈ A
      rw [← rF,e]
      exact ⟨w,Prod.eta _⟩
    · intro q a h
      change (q,a) ∈ A at h
      rw [← rF] at h
      obtain ⟨w,e⟩ := h
      refine ⟨w,congrArg Prod.snd e,(closedForbiddenBank_exact hK q w).mpr ?_⟩
      exact (congrArg Prod.fst e).symm

noncomputable def originalClosedClassifierCode (cH : EnumerationTest) (L : BorelReadBank) :
    OriginalClosedClassifierCode cH L :=
  Classical.choice (originalClosedClassifierCode_exists cH L)

noncomputable def originalClosedBank (cH : EnumerationTest) (L : BorelReadBank) :
    Set ForbiddenCylinder :=
  (originalClosedClassifierCode cH L).forbidden

theorem originalClosedBank_exact (cH : EnumerationTest) (L : BorelReadBank) (q : ValueList) :
    (∃ w,AvoidsForbidden (originalClosedBank cH L) q w) ↔
      Injective q ∧ ∃ a,cH.eval a ∧ range q = range (L.read a) := by
  let B := originalClosedClassifierCode cH L
  constructor
  · rintro ⟨w,hh⟩
    have h := B.read q w hh
    exact ⟨h.1,B.decode w,h.2.1,h.2.2⟩
  · rintro ⟨inj,a,ha,eq⟩
    obtain ⟨w,_,hw⟩ := B.cover q a ⟨inj,ha,eq⟩
    exact ⟨w,hw⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.originalClosedClassifierCode_exists
#print axioms InvariantsUniversality.GregoryFragment.originalClosedBank_exact
