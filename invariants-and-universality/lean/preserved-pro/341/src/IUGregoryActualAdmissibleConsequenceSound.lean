import IUGregoryActualAdmissibleConsequenceActualFormation

open Set Function

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega unary : ℕ}
variable {Γ : Set (Formula n)} {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalIndexedTheory (E:=E) nums B m J} {j : Fin m→Fin (n+1)}
variable (G : ActualConsequenceLayout (omega:=omega) A T j)

def literalSlice (wf : WellFounded B.Depends) (i used : ℕ) : Set (Formula m) :=
  B.markedSelectedFormula wf nums m '' {r | ∃ row,rawMem E row used ∧ ModelsSetPair (rawMem E) row i r}

/-- Pointwise soundness is on every original carrier and every
literal tuple of positive width. The compact proof soundness
uses a valuation of names internally, but the resulting base
consequence does not require a named, countable, or saturated model. -/
theorem actual_packet_replay
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (i : {a : ℕ // rawMem E a J}) {p z used rest : ℕ}
    (hCut : ModelsSetPair (rawMem E) z used rest)
    (checked : RawPackedConsequence (E:=E) nums A.q T.q omega i.val p z G.fixed) :
    (TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 p ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (n+1) (p+4)) ∧
    RawTaggedTypeCut (rawMem E) J T.typeRoots used ∧
    BaseConsequence finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' literalSlice (E:=E) (nums:=nums) wf i.val used))
      (B.markedSelectedFormula wf nums (n+1) p) := by
  let R := rawMem E
  obtain ⟨u,cert,hu,_,_,v,_,_,hTyped,hShift,hOne,hRow,hOcc,⟨inside,hInside⟩,hSupport⟩ := checked
  have eu := (hu.components_unique hCut).1
  subst u
  change DeltaFormula.actualTypedMarkedWitnessF.realize R ![omega,nums (n+1),p,v 0] at hTyped
  obtain ⟨typed,marked⟩ := H.actual_typed_marked_witness_sound ext parser rawWF hTyped
  have hBase k : R (nums (consequenceBaseNames n k)) G.spine.support :=
    (G.spine.exactSupport _).mpr ⟨_,G.spine.baseIn k,rfl⟩
  have hTarget k : R (nums (consequenceTargetNames j k)) G.spine.support :=
    (G.spine.exactSupport _).mpr ⟨_,G.spine.targetIn k,rfl⟩
  have hSign : nums 1≠nums 0 := fun eq=>Nat.succ_ne_zero 0 (H.nat_injective eq)
  have spineEq : G.fixed ∘ (Fin.castAdd 5 : Fin 11→Fin 16) =
      (![omega,nums 0,nums 1,nums 2,nums 3,nums 1,nums 0,G.spine.support,A.param,nums n,G.spine.baseArgs] : Fin 11→ℕ) := by
    funext k
    fin_cases k <;> rfl
  rw [spineEq] at hSupport
  change RawSupportedIndexedProof R A.q T.q
    ![omega,nums 0,nums 1,nums 2,nums 3,nums 1,nums 0,G.spine.support,A.param,nums n,G.spine.baseArgs]
    i.val T.typeParam (nums m) G.spine.targetArgs (v 3) (v 6) at hSupport
  have cuts := (hSupport.actual_replay H wf rawWF parser tags hn hb hnb ext pair A T i
    (D:=Unit) (fun _ _ _=>False) (consequenceBaseNames n) (consequenceTargetNames j)
    hSign hBase hTarget G.spine.basePair G.spine.targetPair G.spine.baseTable G.spine.targetTable hInside).1
  refine ⟨⟨typed,marked⟩,cuts,?_⟩
  apply transfer_positive_consequence.{0}
  intro D I t ht
  obtain ⟨names,hNames⟩ := positive_tuple_exists_name_extension t
  obtain ⟨holdsΓ,holdsSlice⟩ := (theoryWithFreshType_realizes_at_tuple j t).mp ht
  rw [← hNames] at holdsΓ holdsSlice
  have closes := (hSupport.actual_replay H wf rawWF parser tags hn hb hnb ext pair A T i I
    (consequenceBaseNames n) (consequenceTargetNames j)
    hSign hBase hTarget G.spine.basePair G.spine.targetPair G.spine.baseTable G.spine.targetTable hInside).2
    names holdsΓ (fun r _ hr=>holdsSlice _ ⟨r,hr,rfl⟩)
  have trueOut := (raw_singleton_negative_context_iff H wf hSign I names (@Fin.val (n+1))
    hOne hRow hOcc G.outPair G.outTable).mp closes
  have read := (B.fixed_five_consequence_root_read H wf rawWF parser tags hn hb hnb ext
    typed marked hShift D I).2 t
  exact read.mp (hNames ▸ trueOut)

theorem actual_packet_forces_full_target
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (i : {a : ℕ // rawMem E a J}) {p z : ℕ}
    (checked : RawPackedConsequence (E:=E) nums A.q T.q omega i.val p z G.fixed) :
    (TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 p ∧
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (n+1) (p+4)) ∧
    BaseConsequence finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' literalTarget (T:=T) wf i.val))
      (B.markedSelectedFormula wf nums (n+1) p) := by
  have physical : ∃ used rest,ModelsSetPair (rawMem E) z used rest :=
    let ⟨u,c,h,_⟩ := checked
    ⟨u,c,h⟩
  obtain ⟨used,rest,hCut⟩ := physical
  obtain ⟨marked,cuts,replay⟩ := G.actual_packet_replay H wf rawWF parser tags hn hb hnb ext pair i hCut checked
  refine ⟨marked,?_⟩
  intro D I t h
  apply replay D I t
  obtain ⟨hΓ,hT⟩ := (theoryWithFreshType_realizes_at_tuple j t).mp h
  apply (theoryWithFreshType_realizes_at_tuple j t).mpr
  refine ⟨hΓ,?_⟩
  rintro _ ⟨r,⟨row,hRow,hPair⟩,rfl⟩
  obtain ⟨idx,p,_,hp,hpPair⟩ := cuts row hRow
  obtain ⟨e1,e2⟩ := hpPair.components_unique hPair
  exact hT _ ⟨r,e1 ▸ e2 ▸ hp,rfl⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout.actual_packet_forces_full_target
