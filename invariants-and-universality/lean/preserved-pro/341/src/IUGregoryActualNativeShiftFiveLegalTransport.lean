import IUGregoryActualLegalSameWidthTransport
import IUGregoryActualNativeFixedLowerRunSound
import IUGregorySameDomainPairTape

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment
namespace ActualOriginalAdmittedTheory

/-- An actual same-width Legal shift of the entire represented
original theory, using the verified-scope native bounded
fixed-five operation instead of a supplied symbolic plan. -/
theorem native_shift_five_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {Γ : Set (Formula n)}
    (A : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n ((fun f : Formula n=>f.changeTape (·+5)) '' Γ)) := by
  let run := DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF
  let lower (D : Type u) (I : RelationTape D) : RelationTape D := fun k l t=>I k (l+5) t
  have theoryMeaning (D : Type u) (I : RelationTape D) (t : Fin n→D) :
      theoryRealizes ((fun f : Formula n=>f.changeTape (·+5)) '' Γ) I t ↔
        theoryRealizes Γ (lower D I) t := by
    have one (f : Formula n) :
        (f.changeTape (·+5)).realize I t ↔ f.realize (lower D I) t :=
      Formula.realize_changeTape (lower D I) I (·+5) (fun _ _ _=>Iff.rfl) f t
    constructor
    · intro h f hf
      exact (one f).mp (h _ ⟨f,hf,rfl⟩)
    · rintro h f ⟨p,hp,rfl⟩
      exact (one p).mpr (h p hp)
  refine A.move_same_width_semantics wf parser H tags hn hb hnb pair run omega lower theoryMeaning ?_ ?_
  · intro p y z h
    obtain ⟨typed,marked⟩ := A.typedMarked p y z h
    exact actual_fixed_lower_transport_raw_run H ext pair coll sep union ins parser
      ⟨0,typed,marked⟩ (rawWF.apply p)
  · intro p y z out cert hSource hRun
    obtain ⟨typed,marked⟩ := A.typedMarked p y z hSource
    have allTyped := FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb
      (fixedLower_address_tapes_agree nums H.nat_injective (fun _ _ _=>False : RelationTape (ULift.{u} Unit)))
      (rawWF.apply p) hRun 0 typed marked
    refine ⟨allTyped.1,allTyped.2.1,?_⟩
    intro D I t
    let raw (J : RelationTape D) := addressEqualityTape nums J
    have rawEq (J : RelationTape D) (v : Fin 2→D) : raw J 2 (nums 0) v ↔ v 0=v 1 :=
      addressEqualityTape_at nums H.nat_injective J 0 v
    have unaddress (J : RelationTape D) : originalAddressTape nums (raw J)=J := by
      funext k l v
      exact propext (addressEqualityTape_at nums H.nat_injective J (l+1) v)
    obtain ⟨moved,movedMarked,read⟩ := FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb
      (fixedLower_address_tapes_agree nums H.nat_injective I) (rawWF.apply p) hRun 0 typed marked
    have old := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed marked
      (raw (lower D I)) (rawEq (lower D I)) t
    have new := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb moved movedMarked
      (raw I) (rawEq I) t
    rw [unaddress (lower D I)] at old
    rw [unaddress I] at new
    exact new.symm.trans ((read t).trans old)

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.native_shift_five_legal
