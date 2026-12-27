import IU4101ChartCoordinate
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



open IU4101LimitAlphabet
local notation "dst" => IU4101LimitAlphabet.letter

theorem root_marker (hr : Lim s r) (d t : M.obj) (a b : N M)
    (q : IU4101LimitAlphabet.valid s.P r b) (z : lo a = 0 ∨ lo a = 1) (b₀ : lo b ≠ 0) (b₁ : lo b ≠ 1) :
    dst s.P s.B s.C s.E d r a ≠ dst s.P s.B s.C s.E t r b := by
  obtain ⟨ab,bb⟩ := (q.resolve_left b₀).resolve_left b₁
  intro e
  rw [IU4101LimitAlphabet.letter,IU4101LimitAlphabet.letter,ite_eq_right b₀,ite_eq_right b₁] at e
  rcases z with z|z
  · rw [ite_eq_left z,dummy_exact hr.1] at e
    exact marker_not_single ab hr.1 (.inr ⟨hr.2,bb⟩) _ _ e.symm
  rw [z,ite_eq_right nz,ite_eq_left rfl,actual_is_root hr.1] at e
  exact marker_not_single ab hr.1 (.inr ⟨hr.2,bb⟩) _ _ e.symm

theorem limit_profile (hr : Lim s r) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (p : IU4101LimitAlphabet.valid s.P r a) (q : IU4101LimitAlphabet.valid s.P r b) :
    (IU4101LimitAlphabet.tag a = IU4101LimitAlphabet.tag b ∧ ∀ j,
      digitAt s.P s.L s.W s.B s.C s.E d r a j = digitAt s.P s.L s.W s.B s.C s.E t r b j) ↔
    dst s.P s.B s.C s.E d r a = dst s.P s.B s.C s.E t r b := by
  have cp_eq (a b c e : N M) : cp a b = cp c e ↔ a = c ∧ b = e :=
    ⟨pair_split,fun ⟨p,q⟩ => by rw [p,q]⟩
  have z : (1 : N M) ≠ S 1 := ne_of_lt (next _)
  have ne (D : M.obj) (k : N M) : DummyRoot r ≠ ActualRoot s.P s.B s.C s.E D r k :=
    fun e => nz (N.ext (op_inj (op_inj e).2).1).symm
  have da (j : N M) := (IU4101Lock.rung_info s hr.1 hr.2 j).1
  by_cases a0 : lo a = 0
  · by_cases b0 : lo b = 0
    · simp only [IU4101LimitAlphabet.tag,digitAt,IU4101LimitAlphabet.letter,a0,b0,ite_true,
        dummy_exact hr.1,dummy_exact (da _),eq_self,true_and,implies_true]
    by_cases b1 : lo b = 1
    · simp [cp_eq,IU4101LimitAlphabet.tag,IU4101LimitAlphabet.letter,a0,b1,nz,Ne.symm (nz (M:=M)),dummy_exact hr.1,actual_is_root hr.1,ne]
    simp [cp_eq,IU4101LimitAlphabet.tag,a0,b0,b1,Ne.symm (sn (1 : N M)),root_marker s hr d t a b q (.inl a0) b0 b1]
  by_cases a1 : lo a = 1
  · by_cases b0 : lo b = 0
    · simp [cp_eq,IU4101LimitAlphabet.tag,IU4101LimitAlphabet.letter,a1,b0,nz,dummy_exact hr.1,actual_is_root hr.1,Ne.symm (ne d (hi a))]
    by_cases b1 : lo b = 1
    · simpa [IU4101LimitAlphabet.tag,digitAt,IU4101LimitAlphabet.letter,a1,b1,nz,actual_is_root hr.1]
        using root_digits s hr hd ht (hi a) (hi b)
    simp [cp_eq,IU4101LimitAlphabet.tag,a1,b0,b1,nz,z,root_marker s hr d t a b q (.inr a1) b0 b1]
  by_cases b0 : lo b = 0
  · simp [cp_eq,IU4101LimitAlphabet.tag,a0,a1,b0,sn,Ne.symm (root_marker s hr t d b a p (.inl b0) a0 a1)]
  by_cases b1 : lo b = 1
  · simp [cp_eq,IU4101LimitAlphabet.tag,a0,a1,b1,nz,Ne.symm z,Ne.symm (root_marker s hr t d b a p (.inr b1) a0 a1)]
  obtain ⟨au,ur⟩ := (p.resolve_left a0).resolve_left a1
  obtain ⟨av,vr⟩ := (q.resolve_left b0).resolve_left b1
  rw [marker_tag_eq a0 a1 b0 b1]
  simp only [digitAt,IU4101LimitAlphabet.letter,ite_eq_right a0,ite_eq_right a1,ite_eq_right b0,ite_eq_right b1]
  constructor
  · rintro ⟨same,all⟩
    rw [same] at all ⊢
    exact (marked_eq s av hr.1 (.inr ⟨hr.2,vr⟩) d t _ _).mpr ((marker_digits s hr av vr d t _ _).mp all)
  intro eq
  have same := marker_owner s hr au av ur vr eq
  rw [same] at eq ⊢
  exact ⟨rfl,(marker_digits s hr av vr d t _ _).mpr ((marked_eq s av hr.1 (.inr ⟨hr.2,vr⟩) d t _ _).mp eq)⟩

end IU4101Chart
