import IUGregoryActualAdmissibleConsequenceLayout

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout

universe cSource cTarget

/-- Witness terms for an arbitrary positive tuple and both the full
relation tape and its five-symbol reduct. These are small because
all the actual formulas are small. -/
private inductive ConsequenceName (n : ℕ) : Type
  | seed : Fin (n+1) → ConsequenceName n
  | wit {m : ℕ} : Bool → Formula (m+1) → (Fin m → ConsequenceName n) → ConsequenceName n

private noncomputable def evaluateName {n : ℕ} {D : Type cTarget} [Nonempty D]
    (I : RelationTape D) (t : Fin (n+1)→D) : ConsequenceName n → D
  | .seed i => t i
  | .wit b p v => chooseWitness (if b then I else finitePairBaseReduct D I)
      p (fun i=>evaluateName I t (v i))

private theorem witness_closed_embedding {D : Type cTarget} [Nonempty D] {C : Type cSource}
    (f : C→D) (inj : Injective f) (I : RelationTape D)
    (closed : ∀ {m} (p : Formula (m+1)) (t : Fin m→C),
      ∃ a,f a=chooseWitness I p (f ∘ t))
    {m} (p : Formula m) (t : Fin m→C) :
    p.realize (fun k l v=>I k l (f ∘ v)) t ↔ p.realize I (f ∘ t) := by
  induction p with
  | equal i j => exact inj.eq_iff.symm
  | relation l e => rfl
  | neg p ih => exact not_congr (ih t)
  | conjunction ps ih => exact forall_congr' (fun i => ih i t)
  | existsOne p ih =>
    have snoc (a : C) : f ∘ Fin.snoc t a = Fin.snoc (f ∘ t) (f a) := by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [Function.comp_apply]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨f a,snoc a ▸ (ih _).mp ha⟩
    · intro h
      obtain ⟨a,ha⟩ := closed p t
      refine ⟨a,(ih _).mpr ?_⟩
      rw [snoc,ha]
      exact chooseWitness_spec I p _ h

/-- The semantic universe of pointwise consequence can be changed
at positive width. A quotient of witness terms retains the original
tuple and is elementary on both tapes for every formula. -/
theorem transfer_positive_consequence {n : ℕ} {Γ : Set (Formula (n+1))} {p : Formula (n+1)}
    (entails : BaseConsequence.{cSource} finitePairBaseReduct Γ p) :
    BaseConsequence.{cTarget} finitePairBaseReduct Γ p := by
  intro D I t holds
  let : Nonempty D := ⟨t 0⟩
  let ev := evaluateName I t
  let s : Setoid (ConsequenceName n) :=
    ⟨fun a b=>ev a=ev b,⟨fun _=>rfl,fun h=>h.symm,fun h k=>h.trans k⟩⟩
  let C := ULift.{cSource} (Quotient s)
  let mk (a : ConsequenceName n) : C := ⟨Quotient.mk s a⟩
  let f (a : C) : D := Quotient.lift ev (fun _ _ h=>h) a.down
  have inj : Injective f := by
    rintro ⟨x⟩ ⟨y⟩
    refine Quotient.inductionOn₂ x y ?_
    intro a b h
    exact ULift.ext (@Quotient.sound _ s a b h)
  have closed (b : Bool) {m} (q : Formula (m+1)) (u : Fin m→C) :
      ∃ a,f a=chooseWitness (if b then I else finitePairBaseReduct D I) q (f ∘ u) := by
    let v (i : Fin m) := (u i).down.out
    have same : ev ∘ v=f ∘ u := by
      funext i
      have e : mk (v i)=u i := ULift.ext (Quotient.out_eq (u i).down)
      exact congrArg f e
    refine ⟨mk (.wit b q v),?_⟩
    change evaluateName I t (.wit b q v) = _
    rw [evaluateName,← same]
    rfl
  let start (i : Fin (n+1)) : C := mk (.seed i)
  have kept : f ∘ start=t := by
    funext i
    change evaluateName I t (.seed i) = _
    rw [evaluateName]
  let J : RelationTape C := fun k l v=>I k l (f ∘ v)
  have model : theoryRealizes Γ J start := by
    intro q hq
    apply (witness_closed_embedding f inj I (closed true) q start).mpr
    rw [kept]
    exact holds q hq
  have goal := (witness_closed_embedding f inj (finitePairBaseReduct D I) (closed false) p start).mp
    (entails C J start model)
  rw [kept] at goal
  exact goal

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m J omega unary : ℕ}
variable {Γ : Set (Formula n)} {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalIndexedTheory (E:=E) nums B m J} {j : Fin m→Fin (n+1)}
variable (G : ActualConsequenceLayout (omega:=omega) A T j)

def literalTarget (wf : WellFounded B.Depends) (i : ℕ) : Set (Formula m) :=
  B.markedSelectedFormula wf nums m '' T.typeRoots i

/-- Same-assignment pointwise consequence really produces the
native bounded proof witness. The negative frontier contains
exactly one row, the literal +5 read of the original source
formula at the identity name tuple. -/
theorem actual_packet_of_pointwise_consequence
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (i : {a : ℕ // rawMem E a J}) {p : ℕ}
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 p)
    (marked : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) (n+1) (p+4))
    (consequence : BaseConsequence finitePairBaseReduct
      (theoryWithFreshType Γ ((fun q=>q.renameSlots j) '' literalTarget (T:=T) wf i.val))
      (B.markedSelectedFormula wf nums (n+1) p)) :
    ∃ z,RawPackedConsequence (E:=E) nums A.q T.q omega i.val p z G.fixed := by
  classical
  let R := rawMem E
  let X := literalTarget (T:=T) wf i.val
  obtain ⟨saved,hSaved⟩ := pair i.val T.typeParam
  obtain ⟨oldParam,hOld⟩ := pair (nums m) saved
  obtain ⟨Tag,hParam,hQ⟩ :=
    T.actual_fixed_index_section_legal_exact i wf parser H tags hn hb hnb hSaved hOld
  let F : ActualTwoSeedProofFrame A Tag (consequenceBaseNames n) (consequenceTargetNames j) omega :=
    ⟨G.spine⟩
  obtain ⟨w,hMark⟩ :=
    H.actual_typed_marked_witness_exists ext parser rawWF pair ins coll sep union typed marked
  obtain ⟨out,shift,hShift⟩ := actual_fixed_lower_transport_raw_run H ext pair coll sep union ins parser
    ⟨0,typed,marked⟩ (rawWF.apply p)
  have read (D : Type) (I : RelationTape D) :=
    B.fixed_five_consequence_root_read H wf rawWF parser tags hn hb hnb ext typed marked hShift D I
  let site : SignedRawSite := (false,⟨n+1,out,Fin.val⟩)
  let start : Finset SignedRawSite := {site}
  have initial (a : SignedRawSite) (ha : a∈start) :
      ActualTwoSeedProofFrame.TypedMarkedSite (E:=E) (nums:=nums) (B:=B) a := by
    have e : a=site := Finset.mem_singleton.mp ha
    subst a
    exact (read Unit (fun _ _ _=>False)).1
  have impossible (D : Type) (I : RelationTape D) (names : ℕ→D)
      (seeds : NamedTwoSeedHolds I Γ X (consequenceBaseNames n) (consequenceTargetNames j) names)
      (held : ∀ a∈start,RawSignedRowHolds R (nums 1) (nums 0)
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) (F.codec.row a)) : False := by
    let t : Fin (n+1)→D := names ∘ Fin.val
    have seedsSame : theoryRealizes Γ I (t ∘ Fin.castSucc) ∧ theoryRealizes X I (t ∘ j) := seeds
    have entails := transfer_positive_consequence consequence D I t ((theoryWithFreshType_realizes_at_tuple j t).mpr seedsSame)
    have trueOut := ((read D I).2 t).mpr entails
    have sign : nums 1≠nums 0 := fun eq=>Nat.succ_ne_zero 0 (H.nat_injective eq)
    have no := (F.codec.signed_row_value_at_same_tuple H sign B wf I names site).mp
      (held site (Finset.mem_singleton_self site))
    exact no trueOut
  obtain ⟨ctx,proof,hCtx,hProof⟩ := F.actual_checked_proof_of_pointwise_inconsistency
    H wf parser tags hn hb hnb ext pair ins coll sep union start initial impossible
  let row := G.spine.codec.row site
  let occurrence := G.spine.codec.packet site.2
  have hOne (a : ℕ) : rawMem E a ctx↔a=row := by
    rw [hCtx a]
    constructor
    · rintro ⟨s,hs,rfl⟩
      have e := Finset.mem_singleton.mp hs
      subst s
      rfl
    · intro h
      exact ⟨site,Finset.mem_singleton_self site,h⟩
  have hRow : ModelsSetPair R row (nums 0) occurrence := G.spine.codec.row_exact site
  have hOcc : ModelsSetPair R occurrence out G.outArgs :=
    actual_seed_arguments_agree G.spine.codec ext (@Fin.val (n+1)) out G.anchor
  have hOldProof :
      (DeltaFormula.rawTwoSeedProofF A.q (DeltaFormula.fixedIndexedTheoryF T.q)).realize R
        (Fin.append (twoSeedFixedTarget G.left oldParam (nums m) G.spine.targetArgs) ![ctx,proof]) := by
    rw [G.fixed_replay]
    simpa only [ActualTwoSeedProofFrame.parameters,F,hParam,hQ] using hProof
  obtain ⟨support,hSupport⟩ := actual_supportedIndexedProof_exists R A.q T.q coll sep union pair G.left
    i.val T.typeParam (nums m) G.spine.targetArgs ctx proof saved oldParam hSaved hOld hOldProof
  have hUnpack : ∃ used inner,ModelsSetPair R support used inner :=
    let ⟨used,inner,h,_⟩ := hSupport
    ⟨used,inner,h⟩
  obtain ⟨used,inner,hPair⟩ := hUnpack
  let values : Fin 7→ℕ := ![w,out,shift,ctx,row,occurrence,support]
  have matrix : RawConsequenceMatrix R A.q T.q ![omega,i.val,p,used] G.fixed values :=
    ⟨hMark,hShift,hOne,hRow,hOcc,⟨inner,hPair⟩,hSupport⟩
  obtain ⟨graph,members,cert,hC,hG,hM⟩ := H.actual_finite_raw_register_packet pair ins 0 values
  obtain ⟨z,hZ⟩ := pair used cert
  refine ⟨z,used,cert,hZ,graph,members,values,hC,?_,matrix⟩
  intro a
  exact ⟨(hM _).mpr ⟨a,rfl⟩,by simpa only [Nat.zero_add,RawRunValue] using hG.1 a⟩

end InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualConsequenceLayout.actual_packet_of_pointwise_consequence
