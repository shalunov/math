import IU4101ChartReads
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock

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


variable {u v : N M} {Z : M.obj}

theorem marked_eq (au : active s.P u) (av : active s.P v) (mv : MarkStep s.P u v)
    (d t : M.obj) (a b : N M) :
    markAt s.P s.B s.C s.E d u v a = markAt s.P s.B s.C s.E t u v b ↔
      symbolAt s.P s.B s.C s.E d u a = symbolAt s.P s.B s.C s.E t u b := by
  rw [mark_read au av mv,mark_read au av mv]
  exact ordered_eq.trans ((and_congr snoc_path_eq Iff.rfl).trans ordered_eq.symm)

theorem read_on (av : active s.P v) (pr : IU4102.succ (rank s.P.I u) (rank s.P.I v))
    (au : active s.P u) (pZ : IU4102.val s.T (rank s.P.I v) Z)
    (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (eq : Alphabet s.P s.B s.C s.E d u = Alphabet s.P s.B s.C s.E t u) (k l : N M) :
    (∀ x, M.mem x (Alphabet s.P s.B s.C s.E d u) →
      actualRho s.P s.B s.C s.E d Z u v k x = actualRho s.P s.B s.C s.E t Z u v l x) ↔
      ActualRoot s.P s.B s.C s.E d v k = ActualRoot s.P s.B s.C s.E t v l := by
  rw [← read_kernel s av pr au pZ hd ht]
  refine ⟨fun e x => ?_,fun e x _ => e x⟩
  by_cases y : M.mem x (Alphabet s.P s.B s.C s.E d u)
  · exact e x y
  have off (D : M.obj) (a : N M) (no : ¬ M.mem x (Alphabet s.P s.B s.C s.E D u)) :
      actualRho s.P s.B s.C s.E D Z u v a x = 0 := by
    have nm : ¬ MemberRead s.P s.B s.C s.E D u v a x := by
      rintro ⟨j,_,rfl⟩
      exact no ((alphabet_members _ _ _ _ _ _ _).mpr ⟨actualName u j,(actual_root_of_name au j).symm⟩)
    have np : ¬ ParentRead s.P s.B s.C s.E D Z u a x := fun h => no (parent_read_domain _ h)
    rw [actualRho,rhoBits,ite_eq_right nm,ite_eq_right np]
  exact (off d k y).trans (off t l (eq ▸ y)).symm

theorem tag_conflict (au : active s.P u) (av : active s.P v) (mv : MarkStep s.P u v)
    (d t : M.obj) (a b : N M) (e : lo a = 0 ∨ lo a = 1) (b₀ : lo b ≠ 0) (b₁ : lo b ≠ 1) :
    IU4101SuccessorAlphabet.letter s.P s.B s.C s.E d u v a ≠
      IU4101SuccessorAlphabet.letter s.P s.B s.C s.E t u v b := by
  rw [marker_letter b₀ b₁]
  intro eq
  rcases e with a₀|a₁
  · rw [dummy_letter av a₀] at eq
    exact marker_not_single au av mv _ _ eq.symm
  rw [actual_letter av a₁] at eq
  exact marker_not_single au av mv _ _ eq.symm

theorem profile (av : active s.P v) (pr : IU4102.succ (rank s.P.I u) (rank s.P.I v))
    (au : active s.P u) (pZ : IU4102.val s.T (rank s.P.I v) Z)
    (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (eq : Alphabet s.P s.B s.C s.E d u = Alphabet s.P s.B s.C s.E t u) (a b : N M) :
    (tag a = tag b ∧ ∀ x, M.mem x (Alphabet s.P s.B s.C s.E d u) →
      rho s.P s.B s.C s.E d Z u v a x = rho s.P s.B s.C s.E t Z u v b x) ↔
      IU4101SuccessorAlphabet.letter s.P s.B s.C s.E d u v a =
      IU4101SuccessorAlphabet.letter s.P s.B s.C s.E t u v b := by
  have z : (1 : N M) ≠ S 1 := ne_of_lt (next _)
  have ne (D : M.obj) (k : N M) : DummyRoot v ≠ ActualRoot s.P s.B s.C s.E D v k :=
    fun e => nz (N.ext (op_inj (op_inj e).2).1).symm
  have different := tag_conflict s au av (.inl pr)
  by_cases a0 : lo a = 0
  · by_cases b0 : lo b = 0
    · simp [tag,rho,a0,b0,dummy_letter av]
    by_cases b1 : lo b = 1
    · simp [tag,a0,b1,nz,Ne.symm (nz (M:=M)),dummy_letter av,actual_letter av,ne]
    simp [tag,a0,b0,b1,Ne.symm (sn (1 : N M)),different d t a b (.inl a0) b0 b1]
  by_cases a1 : lo a = 1
  · by_cases b0 : lo b = 0
    · simp [tag,a1,b0,nz,dummy_letter av,actual_letter av,Ne.symm (ne d (hi a))]
    by_cases b1 : lo b = 1
    · simpa [tag,rho,a1,b1,nz,actual_letter av] using read_on s av pr au pZ hd ht eq (hi a) (hi b)
    simp [tag,a1,b0,b1,nz,z,different d t a b (.inr a1) b0 b1]
  by_cases b0 : lo b = 0
  · simp [tag,a0,a1,b0,sn,Ne.symm (different t d b a (.inl b0) a0 a1)]
  by_cases b1 : lo b = 1
  · simp [tag,a0,a1,b1,nz,Ne.symm z,Ne.symm (different t d b a (.inr b1) a0 a1)]
  rw [marker_letter a0 a1,marker_letter b0 b1,marked_eq s au av (.inl pr)]
  simp only [tag,rho,ite_eq_right a0,ite_eq_right a1,ite_eq_right b0,ite_eq_right b1,true_and]
  constructor
  · intro h
    have w := h _ ((alphabet_members _ _ _ _ _ _ _).mpr ⟨hi a,rfl⟩)
    apply Classical.byContradiction
    intro bad
    rw [ite_eq_left rfl,ite_eq_right bad] at w
    exact nz w
  intro h x _
  rw [h]

end IU4101Chart
