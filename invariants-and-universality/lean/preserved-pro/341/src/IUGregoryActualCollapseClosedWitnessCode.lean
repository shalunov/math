import IUGregoryActualCollapseCommitmentWitness
import IUGregoryActualNamedClosedBankCode
import IUGregoryActualForcesBorelCore

namespace InvariantsUniversality.GregoryCollapse
open Set Function EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe adaptedU
namespace CollapseCondition
variable {D : Type adaptedU}

def literalDigitPartition (W : LiteralWitnessName D) :
    NamedClosedWitness.DigitPartition (PosetRO (CollapseCondition D)) :=
  ⟨W.digit,W.total,W.unique⟩

def joinedWitnessName (g : D→Cantor) (W : LiteralWitnessName D) :
    ℕ→ℕ→PosetRO (CollapseCondition D) :=
  NamedClosedWitness.joinedWitnessName (groundBitEvent g) (literalDigitPartition W)

theorem joinedWitnessName_even (g : D→Cantor) (W : LiteralWitnessName D) (i k : ℕ) :
    joinedWitnessName g W (2*i) k=groundBitEvent g i k :=
  NamedClosedWitness.joinedWitnessName_even _ _ _ _

theorem joinedWitnessName_odd (g : D→Cantor) (W : LiteralWitnessName D) (i k : ℕ) :
    joinedWitnessName g W (2*i+1) k=W.digit i k :=
  NamedClosedWitness.joinedWitnessName_odd _ _ _ _

noncomputable def decodeJoinedWitness : ValueList→Baire := NamedClosedWitness.decodeJoinedWitness

private theorem bankCountable : Countable ForbiddenCylinder := by
  let E : ForbiddenCylinder ≃ Σ n : ℕ,(Fin n→Fin n→Bool)×(Fin n→ℕ) :=
    ⟨fun b=>⟨b.width,b.bits,b.digits⟩,fun p=>⟨p.1,p.2.1,p.2.2⟩,
      fun b=>by cases b; rfl,fun p=>by rcases p with ⟨n,b,w⟩; rfl⟩
  exact E.injective.countable

theorem joinedWitness_forces_exactBank (g : D→Cantor) (W : LiteralWitnessName D)
    (S : Set (ValueList×Baire)) (F : Set ForbiddenCylinder)
    (exactBank : ∀ x w,AvoidsForbidden F x w↔(x,w)∈S) :
    ForcesBorel (joinedWitnessName g W)
      {q | (evenRead q,decodeJoinedWitness (oddRead q))∈S} ↔
      ∀ b∈F,witnessProbe g W b=⊥ := by
  let _ : Countable ForbiddenCylinder := bankCountable
  let _ : Nonempty ForbiddenCylinder := ⟨⟨0,Fin.elim0,Fin.elim0⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat ForbiddenCylinder
  let c := NamedClosedWitness.bankCode e F
  have rCode : ∀ q,c.eval q ↔ (evenRead q,decodeJoinedWitness (oddRead q))∈S :=
    fun q=>(NamedClosedWitness.bankCode_eval e onto F q).trans (exactBank _ _)
  have top : enumerationBooleanValue (joinedWitnessName g W) c=⊤ ↔
      ∀ b∈F,witnessProbe g W b=⊥ :=
    NamedClosedWitness.joinedWitness_exact_codeTop_iff_probes
      (groundBitEvent g) (literalDigitPartition W) S F c exactBank rCode
  constructor
  · rintro ⟨d,eq,topD⟩
    have eCode : ∀ q,d.eval q ↔ c.eval q :=
      fun q=>((Set.ext_iff.mp eq q).symm).trans (rCode q).symm
    apply top.mp
    rw [←enumerationBoolean_ext (joinedWitnessName g W) d c eCode]
    exact topD
  · intro safe
    exact ⟨c,Set.ext fun q=>(rCode q).symm,top.mpr safe⟩

theorem literalCommitmentTape_iff_named_closed [Infinite D]
    (g : D→Cantor) (S : Set (ValueList×Baire)) (F : Set ForbiddenCylinder)
    (exactBank : ∀ x w,AvoidsForbidden F x w↔(x,w)∈S) :
    Nonempty (CommitmentTape g F) ↔
      ∃ W : LiteralWitnessName D,ForcesBorel (joinedWitnessName g W)
        {q | (evenRead q,decodeJoinedWitness (oddRead q))∈S} := by
  rw [←literalWitnessName_iff_commitmentTape]
  exact exists_congr fun W=>(joinedWitness_forces_exactBank g W S F exactBank).symm

end CollapseCondition
end InvariantsUniversality.GregoryCollapse
