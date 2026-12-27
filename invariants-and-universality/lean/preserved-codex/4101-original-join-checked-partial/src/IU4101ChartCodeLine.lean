import IU4101ChartSerial
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}



variable {i p q f g : N M} {w y' old alt : M.obj}

abbrev tape (s : Setting M) (d : M.obj) (r k m n : N M) (old w : M.obj) :=
  extendLine s.P s.L s.W s.B s.C s.E d r k m n old w

theorem tape_start (eq : tape s d r k m n old w = tape s t r l p q alt y') :
    k = l ∧ m = p ∧ n = q ∧ tagList s d r n w = tagList s t r q y' := by
  have same (j : N M) (kj : k ≤ j) (lj : l ≤ j) :
      numeral s.P s.B s.C s.E d r k m n w j = numeral s.P s.B s.C s.E t r l p q y' j := by
    have z := congrArg (fun v => read M v j.v) eq
    unfold tape at z
    rw [(extend_line_spec _ _ _ _ _ _ _ _ _ _ _ _ _).2,
      (extend_line_spec _ _ _ _ _ _ _ _ _ _ _ _ _).2,line,line,ite_eq_right (nlt kj),ite_eq_right (nlt lj)] at z
    exact N.ext (op_inj z).1
  have kl : k = l := by
    rcases IU823FO.total k l with (e|lt)|gt
    · exact e
    · have h := same l (.inr lt) (.inl rfl)
      rw [numeral,numeral,ite_eq_right (ne_of_lt lt).symm,ite_eq_left rfl] at h
      exact (begin_not_continue _ _ h.symm).elim
    have h := same k (.inl rfl) (.inr gt)
    rw [numeral,numeral,ite_eq_left rfl,ite_eq_right (ne_of_lt gt).symm] at h
    exact (begin_not_continue _ _ h).elim
  subst l
  have z := same k (.inl rfl) (.inl rfl)
  rw [numeral,numeral,ite_eq_left rfl,ite_eq_left rfl] at z
  obtain ⟨mEq,te⟩ := begin_inj z
  exact ⟨rfl,mEq,by simpa only [tags,lo_tab] using congrArg lo te,te⟩

theorem tape_iff (hr : Lim s r) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (hw : Word (Alphabet s.P s.B s.C s.E d r) n w) (hy : Word (Alphabet s.P s.B s.C s.E t r) q y') :
    tape s d r k m n old w = tape s t r l p q alt y' ↔
      k = l ∧ m = p ∧ n = q ∧ w = y' ∧ ∀ j : N M, j < k → read M old j.v = read M alt j.v := by
  have spec := extend_line_spec s.P s.L s.W s.B s.C s.E
  constructor
  · intro eq
    obtain ⟨rfl,rfl,rfl,tagsEq⟩ := tape_start s eq
    have readout (j : N M) :
        IU4101LimitFreeBranch.line s.P s.L s.W s.B s.C s.E d r k m n old w j =
        IU4101LimitFreeBranch.line s.P s.L s.W s.B s.C s.E t r k m n alt y' j := by
      rw [← (spec d _ _ _ _ _ _).2 j,← (spec t _ _ _ _ _ _).2 j]
      exact congrArg (fun a => read M a j.v) eq
    refine ⟨rfl,rfl,rfl,(streams s hr hd ht hw hy k).mp ⟨tagsEq,?_⟩,?_⟩
    · intro j kj
      have u := readout j
      rw [IU4101LimitFreeBranch.line,IU4101LimitFreeBranch.line,ite_eq_right (nlt kj),
        ite_eq_right (nlt kj)] at u
      exact cross_entry (op_inj (op_inj u).2).1
    intro j lt
    simpa only [IU4101LimitFreeBranch.line,ite_eq_left lt] using readout j
  rintro ⟨rfl,rfl,rfl,we,past⟩
  obtain ⟨tagsEq,cross⟩ := (streams s hr hd ht hw hy k).mpr we
  apply IU311Internal.On.ext (spec d _ _ _ _ _ _).1 (spec t _ _ _ _ _ _).1
  intro z hz
  let j : N M := ⟨z,hz⟩
  rw [(spec d _ _ _ _ _ _).2 j,(spec t _ _ _ _ _ _).2 j,IU4101LimitFreeBranch.line,IU4101LimitFreeBranch.line]
  by_cases lt : j < k
  · rw [ite_eq_left lt,ite_eq_left lt]
    exact past _ lt
  rw [ite_eq_right lt,ite_eq_right lt]
  have key : numeral s.P s.B s.C s.E d r k m n w j = numeral s.P s.B s.C s.E t r k m n y' j := by
    unfold tagList at tagsEq
    rw [numeral,numeral,tagsEq]
  unfold freshRecord
  dsimp only
  rw [key]
  exact congrArg (fun e => M.ordered (numeral s.P s.B s.C s.E t r k m n y' j).v
    (M.ordered e (M.ordered (0 : N M).v M.empty))) (entry_equal (s:=s) (cross j (by
      rcases IU823FO.total k j with l|g
      · exact l
      exact (lt g).elim)))

end IU4101Chart
