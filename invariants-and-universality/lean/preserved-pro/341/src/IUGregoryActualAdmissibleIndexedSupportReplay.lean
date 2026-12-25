import IUGregoryActualAdmissibleBoundedSupportedProof

open Set Function
universe replayD

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

theorem RawTargetLeafReads.mono_witnesses {D : Type replayD} {R : D→D→Prop}
    {Q Q' : D→D→D→Prop} {no args evidence p : D}
    (h : RawTargetLeafReads R Q no args evidence p)
    (move : ∀ y z,Q p y z→Q' p y z) :
    RawTargetLeafReads R Q' no args evidence p := by
  obtain ⟨row,tail,y,z,packet,he,ht,hr,hp,hq⟩ := h
  exact ⟨row,tail,y,z,packet,he,ht,hr,hp,move y z hq⟩

/-- A concrete locally checked proof can be replayed under one
physically collected support of the target theory. No formula or
assignment, proof node, proof envelope, or old theory is replaced. -/
theorem actual_supportedIndexedProof_exists
    {D : Type replayD} (R : D→D→Prop) (q T : DeltaFormula 5)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (pair : ∀ a b,∃ c,ModelsSetPair R c a b)
    (left : Fin 11→D) (index typeParam width args ctx proof saved oldParam : D)
    (hSaved : ModelsSetPair R saved index typeParam) (hOld : ModelsSetPair R oldParam width saved)
    (checked : (DeltaFormula.rawTwoSeedProofF q (DeltaFormula.fixedIndexedTheoryF T)).realize R
      (Fin.append (twoSeedFixedTarget left oldParam width args) ![ctx,proof])) :
    ∃ evidence,RawSupportedIndexedProof R q T left index typeParam width args ctx evidence := by
  have readable := (DeltaFormula.realize_rawTwoSeedProofF R q
    (DeltaFormula.fixedIndexedTheoryF T) _ ctx proof).mp checked
  obtain ⟨root,envelope,hProof,_,_,_⟩ := readable
  obtain ⟨used,support,covers⟩ :=
    actual_proof_target_support_exists R T coll sep union pair index typeParam (left 6) args index envelope
  obtain ⟨adj,mid,pack,hAdj,hMid,hPack⟩ :=
    actual_restrictedIndexParam_exists R pair width index typeParam used
  have readOld (p y z : D) :=
    DeltaFormula.realize_fixedIndexedTheoryF R T oldParam width p y z width saved index typeParam hOld hSaved
  have readNew (p y z : D) :=
    DeltaFormula.realize_fixedIndexedTheoryF R (DeltaFormula.supportedIndexedTheoryF T)
      adj width p y z width mid index pack hAdj hMid
  have keep := actual_twoSeedProof_restrict_target R q (DeltaFormula.fixedIndexedTheoryF T)
    (DeltaFormula.fixedIndexedTheoryF (DeltaFormula.supportedIndexedTheoryF T))
    left oldParam adj width args ctx proof root envelope hProof checked
  have newProof := keep (by
    intro node j e c p y z hNode hRule admitted pointing
    have narrow := pointing.mono_witnesses (Q':=fun p y z=>T.realize R ![index,typeParam,p,y,z]) fun a b h => ((readOld p a b).mp h).2
    have rootRead := ((readOld p y z).mp admitted).2
    have hRow := covers node j e c p hNode hRule narrow
    apply (readNew p y z).mpr
    exact ⟨rfl,(DeltaFormula.realize_supportedIndexedTheoryF R T index pack p y z _ _ hPack).mpr
      ⟨rootRead,hRow⟩⟩)
  obtain ⟨inner,hInner⟩ := pair proof adj
  obtain ⟨evidence,hEvidence⟩ := pair used inner
  exact ⟨evidence,used,inner,hEvidence,proof,adj,hInner,⟨mid,pack,hAdj,hMid,hPack⟩,
    ⟨root,envelope,hProof,support⟩,newProof⟩

set_option maxHeartbeats 1100000 in
/-- Read a checked outer packet independently of how it was formed.
For the sliced target the marked syntax and same-carrier semantics
are inherited from the same actual bounded target q, not recovered
from a post hoc external consequence predicate. -/
theorem RawSupportedIndexedProof.actual_replay
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n m J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    {Γ : Set (Formula n)} (A : ActualOriginalAdmittedTheory.{replayD} (E:=E) nums B n Γ)
    (T : ActualOriginalIndexedTheory (E:=E) nums B m J)
    (i : {a : ℕ // rawMem E a J}) {D : Type replayD} (I : RelationTape D)
    (base : Fin n→ℕ) (target : Fin m→ℕ)
    {yes no fixed baseArgs targetArgs baseGraph targetGraph ctx evidence used tail : ℕ} (hSign : yes≠no)
    (baseIn : ∀ i,rawMem E (nums (base i)) fixed) (targetIn : ∀ i,rawMem E (nums (target i)) fixed)
    (basePair : ModelsSetPair (rawMem E) baseArgs (nums n) baseGraph)
    (targetPair : ModelsSetPair (rawMem E) targetArgs (nums m) targetGraph)
    (baseTable : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i.val)
      (fun i=>nums (base i)) baseGraph)
    (targetTable : ModelsIndexGraph (rawMem E) (fun i : Fin m=>nums i.val)
      (fun i=>nums (target i)) targetGraph)
    (cutPair : ModelsSetPair (rawMem E) evidence used tail)
    (checked : RawSupportedIndexedProof (rawMem E) A.q T.q
      ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs]
      i.val T.typeParam (nums m) targetArgs ctx evidence) :
    RawTaggedTypeCut (rawMem E) J T.typeRoots used ∧
    ∀ names,theoryRealizes Γ I (names ∘ base) →
      (∀ p ∈ T.typeRoots i.val, (∃ row,rawMem E row used ∧ ModelsSetPair (rawMem E) row i.val p) →
        (B.markedSelectedFormula wf nums m p).realize I (names ∘ target)) →
      RawSignedContextCloses (rawMem E) yes no
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) ctx := by
  obtain ⟨s,t,hCert,proof,adj,_,⟨middle,pack,hAdj,hMid,hPack⟩,⟨_,_,_,hSupport⟩,hProof⟩ := checked
  have eq := (hCert.components_unique cutPair).1
  subst s
  refine ⟨hSupport.actual_tagged_cut T i.property,?_⟩
  obtain ⟨TA,hParam,hQ⟩ :=
    (T.supported hPack).actual_fixed_index_section_legal_exact i wf parser H tags hn hb hnb hMid hAdj
  intro names hBase hTarget
  have targetSat : theoryRealizes (B.markedSelectedFormula wf nums m '' (T.supported hPack).typeRoots i.val)
      I (names ∘ target) := by
    rintro _ ⟨p,h,rfl⟩
    obtain ⟨hp,hr⟩ := (T.supported_roots hPack i.val p).mp h
    exact hTarget p hp hr
  have slots : twoSeedFixedTarget
      ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs] adj (nums m) targetArgs =
      ![omega,nums 0,nums 1,nums 2,nums 3,yes,no,fixed,A.param,nums n,baseArgs,adj,nums m,targetArgs] := by
    funext j
    fin_cases j <;> rfl
  exact actual_rawTwoSeedProof_sound (ctx:=ctx) (cert:=proof) H wf rawWF parser tags hn hb hnb ext pair A TA I base target
    hSign baseIn targetIn basePair targetPair baseTable targetTable
    (by rw [hQ,hParam,← slots]; exact hProof) names ⟨hBase,targetSat⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_supportedIndexedProof_exists
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawSupportedIndexedProof.actual_replay
