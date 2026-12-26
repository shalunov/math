import IU4102RawAddressProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RawEvaluation (w C a L W A G K M P D J : V) : Prop :=
  fam J (el a) ∧ ∀ i f, i ∈ a → val J i f →
    ∃ R, past J i R ∧ RankedRoster w C i f ∧ AddressStep w C a L W A G K M P D i R f

def rawEvaluationF (w C a L W A G K M P D J : Nat) : F :=
  both (rankFamF a J) (.all (.all (.imp (.mem 1 (a+2)) (.imp (valF (J+2) 1 0)
    (ex (both (pastF (J+3) 2 0) (both (rankedRosterF (w+3) (C+3) 2 1)
      (addressStepF (w+3) (C+3) (a+3) (L+3) (W+3) (A+3) (G+3) (K+3) (M+3)
        (P+3) (D+3) 2 0 1))))))))

theorem rawEvaluationS (s : Nat → V) (w C a L W A G K M P D J : Nat) :
    sat (rawEvaluationF w C a L W A G K M P D J) s ↔ RawEvaluation
      (s w) (s C) (s a) (s L) (s W) (s A) (s G) (s K) (s M) (s P) (s D) (s J) := by
  simp only [rawEvaluationF,RawEvaluation,andS,rankFamS,sat,valS,exS,pastS,
    rankedRosterS,addressStepS,push]

theorem rawEvaluationRec (w C a L W A G K M P D J : V) :
    RawEvaluation w C a L W A G K M P D J ↔
      RecGraph (typedStageProgram addressProgram) (addressEnvironment w C a L W A G K M P D) a J := by
  unfold RawEvaluation RecGraph
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i f ia j
    obtain ⟨R,r,g,s⟩ := h i f ia j
    exact ⟨R,r,(typedStageRead _ _ _ _ _).mpr
      ⟨g,(addressProgramRead w C a L W A G K M P D i R f).mpr s⟩⟩
  · intro h i f ia j
    obtain ⟨R,r,st⟩ := h i f ia j
    obtain ⟨g,s⟩ := (typedStageRead _ _ _ _ _).mp st
    exact ⟨R,r,g,(addressProgramRead w C a L W A G K M P D i R f).mp s⟩

/-- Shared tags and parent lifts are chosen once, before any diagram is
evaluated. Replacement ranges over the full actual raw diagram set. -/
theorem actualEvaluationBank (H : ZF V) {w a L C E Q W P X : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (lay : RawAddressLayout w a L W P) (X' : ∀ D, D ∈ X → RawAddressData w a D) :
    ∃ A G K M B, fam B (el X) ∧ ∀ D J,
      val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J := by
  obtain ⟨A,hA,typeA⟩ := occupiedBank H hw ha lad t
  obtain ⟨G,K,hG,hK,tags⟩ := actualBinaryTagBanks H hw ha t lad
  obtain ⟨M,hM,eM⟩ := uniformCodeLiftBank (C := C) H hw ha lad hA
  suffices hh : ∃ B, fam B (el X) ∧ ∀ D J,
      val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J from ⟨A,G,K,M,hh⟩
  refine makeGraph H ⟨X,fun _ => Iff.rfl⟩ (RawEvaluation w C a L W A G K M P)
    (ex (both (pairF 1 2 0) (rawEvaluationF 3 4 5 6 7 8 9 10 11 12 2 0)))
    (push w (push C (push a (push L (push W (push A (push G (push K (push M fun _ => P)))))))))
    (by intros; simp only [exS,andS,pairS,rawEvaluationS,push])
    (fun _ _ _ _ => trivial) ?_
  intro D dX
  let s := addressEnvironment w C a L W A G K M P D
  have step (i R : V) (ia : le i a) (hr : fam R (el i))
      (good : ∀ j f, val R j f → RankedRoster w C j f) :=
    addressStepTotal H hw ha lad t lay (X' D dX) hA typeA hG hK tags hM eM i R ia hr good
  obtain ⟨J,hJ,_⟩ := typedRosterRecursion H ha addressProgram s (by
    intro i R ia hr good
    obtain ⟨f,c,e⟩ := step i R ia hr good
    exact ⟨f,c,fun z => (addressProgramRead w C a L W A G K M P D i R z).trans (e z)⟩)
  have tot : RecTotal (typedStageProgram addressProgram) s a := by
    intro i R ia hR
    obtain ⟨f,c,e⟩ := step i R ia hR.1 (by
      intro j y ry
      obtain ⟨r,_,st⟩ := hR.2 j y (typed hR.1 ry).1 ry
      exact ((typedStageRead _ s j r y).mp st).1)
    refine ⟨f,fun z => ⟨?_,?_⟩⟩
    · intro h
      exact (e z).mp ((addressProgramRead w C a L W A G K M P D i R z).mp
        ((typedStageRead _ s i R z).mp h).2)
    · intro eq
      subst z
      exact (typedStageRead _ s i R f).mpr ⟨c,
        (addressProgramRead w C a L W A G K M P D i R f).mpr ((e f).mpr rfl)⟩
  exact ⟨J,fun Z => ⟨fun e => recUnique H ha (.inr rfl) tot
    ((rawEvaluationRec w C a L W A G K M P D Z).mp e) hJ,
    fun e => e.symm ▸ (rawEvaluationRec w C a L W A G K M P D J).mpr hJ⟩⟩

end IU4102.Native
