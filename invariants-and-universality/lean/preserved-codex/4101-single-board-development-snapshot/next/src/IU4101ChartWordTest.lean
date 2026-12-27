import IU4101ChartRendering
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence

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


variable {s : Setting M} {u v U V' : N M}

def render (s : Setting M) (d : M.obj) (u v U a : N M) :=
  wordRender s.P s.T s.B s.C s.E d (packet u v U a)

theorem render_read (s : Setting M) (d : M.obj) (u v U a : N M) :
    lo (render s d u v U a) = lo a ∧
    ∀ i : N M, i < lo a → look (render s d u v U a) i = atomAt s d u v U (look a i) := by
  simpa only [render,atomAt,packet,sRank,rRank,tests,IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp]
    using word_render_read s.P s.T s.B s.C s.E d (packet u v U a)

theorem render_equal (e : Adj s d t u v) (test : Cross s.P s.B s.C s.E d t u U V')
    (word : Cross s.P s.B s.C s.E d t v a b) : render s d u v U a = render s t u v V' b := by
  unfold render wordRender
  simp only [IU4101RenderedRestrictionWords.datum,packet,hi_cp]
  rw [← word.1]
  apply collected (letter_of_code s.P s.T s.B s.C s.E)
  intro i hi'
  simp only [letterOf,sRank,rRank,tests,IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp]
  exact atom_equal e test (word.2 _ hi')

def Samples (s : Setting M) (d t : M.obj) (u : N M) (R : N M → N M → Prop) :=
  (∃ U V', R U V') ∧
  (∀ U V', R U V' → Cross s.P s.B s.C s.E d t u U V') ∧
  ∀ x, M.mem x (Alphabet s.P s.B s.C s.E d u) →
    ∃ U V' j, R U V' ∧ j < lo U ∧ symbolAt s.P s.B s.C s.E d u (look U j) = x

theorem render_iff (e : Adj s d t u v) {R : N M → N M → Prop} (samples : Samples s d t u R) :
    (∀ U V', R U V' → render s d u v U a = render s t u v V' b) ↔ Cross s.P s.B s.C s.E d t v a b := by
  refine ⟨?_,fun word U V' p => render_equal e (samples.2.1 U V' p) word⟩
  intro all
  obtain ⟨g,h,p⟩ := samples.1
  have len := (render_read s d u v g a).1.symm.trans
    ((congrArg lo (all g h p)).trans (render_read s t u v h b).1)
  refine ⟨len,?_⟩
  intro i hi'
  have same (U V' : N M) (r : R U V') : atomAt s d u v U (look a i) = atomAt s t u v V' (look b i) :=
    ((render_read s d u v U a).2 i hi').symm.trans
      ((congrArg (fun z => look z i) (all U V' r)).trans ((render_read s t u v V' b).2 i (len ▸ hi')))
  apply (atom_profile e _ _).mpr
  have rd := atom_read s e.au e.av e.pr
  refine ⟨(rd d g _).2.1.symm.trans ((congrArg lo (same g h p)).trans (rd t h _).2.1),?_⟩
  intro x hx
  obtain ⟨U,V',j,q,lt,rfl⟩ := samples.2.2 x hx
  have test := samples.2.1 _ _ q
  have z := congrArg (fun v => look (hi v) j) (same U V' q)
  rw [(rd d U _).2.2.2 j lt,(rd t V' _).2.2.2 j (test.1 ▸ lt),← test.2 j lt] at z
  exact z

end IU4101Chart
