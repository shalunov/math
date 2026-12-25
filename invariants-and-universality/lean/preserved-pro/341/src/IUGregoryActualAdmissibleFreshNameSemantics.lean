import IUGregoryActualAdmissibleNamedOccurrenceNegation
import IUGregoryActualAdmissibleNamedAssignmentSnoc
import IUGregoryActualRawSignedStructuralTableau

open Set Function
universe bindD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- An infinitary proof with an existential eigenname never assumes
that the old names exhaust the provisional model. Perform one actual
change of valuation, at a name not used by the preserved context. -/
def reassignName {D : Type bindD} (name : ℕ→D) (fresh : ℕ) (a : D) : ℕ→D :=
  fun i=>if i=fresh then a else name i

theorem reassignName_comp_of_fresh {D : Type bindD} (name : ℕ→D)
    (fresh : ℕ) (a : D) {n : ℕ} (t : Fin n→ℕ) (safe : ∀ i,t i≠fresh) :
    reassignName name fresh a ∘ t=name ∘ t := by
  funext i
  simp only [Function.comp_apply,reassignName,ite_eq_right (safe i)]

theorem reassignName_comp_snoc {D : Type bindD} (name : ℕ→D)
    (fresh : ℕ) (a : D) {n : ℕ} (t : Fin n→ℕ) (safe : ∀ i,t i≠fresh) :
    reassignName name fresh a ∘ Fin.snoc t fresh=Fin.snoc (name ∘ t) a := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp only [Function.comp_apply,Fin.snoc_last,reassignName,ite_true]
  · simp only [Function.comp_apply,Fin.snoc_castSucc,reassignName,ite_eq_right (safe j)]

/-- The actual raw name support uses the complete graph in the packet.
This is not an assumption about the decoded formula's internal syntax
or inaccessible names. The quantified equality below is just the
ordinary statement that the supplied assignment never uses fresh. -/
def RawOccurrenceAvoidsName
    {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ) (packet fresh : ℕ) : Prop :=
  ∀ (n root args graph : ℕ) (t : Fin n→ℕ),
    ModelsSetPair (rawMem E) packet root args →
    ModelsSetPair (rawMem E) args (nums n) graph →
    ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) graph →
    ∀ i,t i≠fresh

theorem rawNamedOccurrenceValue_reassign_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type bindD} (I : RelationTape D) (name : ℕ→D) (a : D) {packet fresh : ℕ}
    (safe : RawOccurrenceAvoidsName (E:=E) nums packet fresh) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName name fresh a) packet ↔
      B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name packet := by
  constructor
  · rintro ⟨n,r,d,g,t,hP,hA,hG,h⟩
    exact ⟨n,r,d,g,t,hP,hA,hG,reassignName_comp_of_fresh name fresh a t (safe n r d g t hP hA hG) ▸ h⟩
  · rintro ⟨n,r,d,g,t,hP,hA,hG,h⟩
    exact ⟨n,r,d,g,t,hP,hA,hG,(reassignName_comp_of_fresh name fresh a t (safe n r d g t hP hA hG)).symm ▸ h⟩

theorem rawSignedRowHolds_reassign_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank) (wf : WellFounded B.Depends)
    {D : Type bindD} (I : RelationTape D) (name : ℕ→D) (a : D) {row yes no fresh : ℕ}
    (safe : ∀ p,ModelsSetPair (rawMem E) row yes p ∨ ModelsSetPair (rawMem E) row no p →
      RawOccurrenceAvoidsName (E:=E) nums p fresh) :
    RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName name fresh a)) row ↔
    RawSignedRowHolds (rawMem E) yes no
      (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name) row := by
  constructor
  · rintro (⟨p,h,hp⟩|⟨p,h,hp⟩)
    · exact Or.inl ⟨p,h,(rawNamedOccurrenceValue_reassign_iff B wf I name a (safe p (Or.inl h))).mp hp⟩
    · exact Or.inr ⟨p,h,fun pos=>hp
        ((rawNamedOccurrenceValue_reassign_iff B wf I name a (safe p (Or.inr h))).mpr pos)⟩
  · rintro (⟨p,h,hp⟩|⟨p,h,hp⟩)
    · exact Or.inl ⟨p,h,(rawNamedOccurrenceValue_reassign_iff B wf I name a (safe p (Or.inl h))).mpr hp⟩
    · exact Or.inr ⟨p,h,fun pos=>hp
        ((rawNamedOccurrenceValue_reassign_iff B wf I name a (safe p (Or.inr h))).mp pos)⟩

/-- Fresh-variable soundness uses the genuine existential witness on
the provisional carrier. Only the new last slot changes. A mere
enumeration assumption on the provisional carrier is unnecessary. -/
theorem rawNamedPositiveExists_reassign_body
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type bindD} (I : RelationTape D) (name : ℕ→D)
    {n parent root args old child body childArgs new fresh : ℕ} (t : Fin n→ℕ)
    (hParent : ModelsSetPair (rawMem E) parent root args)
    (hArgs : ModelsSetPair (rawMem E) args (nums n) old)
    (hOld : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val) (fun i=>nums (t i)) old)
    (hBinder : ModelsSetPair (rawMem E) root (nums 2) body)
    (hChild : ModelsSetPair (rawMem E) child body childArgs)
    (hChildArgs : ModelsSetPair (rawMem E) childArgs (nums (n+1)) new)
    (hStep : RawNamedGraphSnoc (rawMem E) (nums n) (nums fresh) old new)
    (safe : ∀ i,t i≠fresh)
    (h : B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name parent) :
    ∃ a : D,B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I (reassignName name fresh a) child := by
  have readParent := (B.rawNamedOccurrenceValue_of_actual H wf I name t hParent hArgs hOld).mp h
  have head := (parser.2 n root).2.2.1 body hBinder
  have code : B.Codes (root+4) (.existsOne (B.formulaOfWF wf (n+1) (body+4))) :=
    .existsOne head (B.formulaOfWF_codes wf (n+1) (body+4))
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique code
  have bodyWitness : ∃ a : D,(B.markedSelectedFormula wf nums (n+1) body).realize I
      (Fin.snoc (name ∘ t) a) := by
    unfold RawBank.markedSelectedFormula at readParent
    rw [eq] at readParent
    exact readParent
  obtain ⟨a,ha⟩ := bodyWitness
  refine ⟨a,(B.rawNamedOccurrenceValue_of_actual H wf I (reassignName name fresh a)
    (Fin.snoc t fresh) hChild hChildArgs (OmegaStandard.namedAssignmentGraph_snoc_exact hOld hStep)).mpr ?_⟩
  rwa [reassignName_comp_snoc name fresh a t safe]

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawSignedRowHolds_reassign_iff
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.rawNamedPositiveExists_reassign_body
