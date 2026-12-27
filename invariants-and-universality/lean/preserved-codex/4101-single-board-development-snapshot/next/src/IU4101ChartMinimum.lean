import IU4101ChartEvaluation
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift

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


variable {i v : M.obj}

def agrees (s : Setting M) (h : Batch M) (d t i : M.obj) :=
  ∀ k l : N M, SameView (bookOf s h) d t i k l ↔ item (bookOf s h) d i k = item (bookOf s h) t i l

theorem agreement_code {i : Γ → M.obj} (di : V A i) (d t : M.obj) :
    D A (fun z => agrees s h d t (i z)) := by
  apply D.allN
  apply D.allN
  let k := (Num.norm (V.last A)).up
  let l := Num.norm (V.last A.up)
  let r := rank_index_code s.P di.up.up
  let a := lower_view_code s.P s.L s.W s.B s.C s.E (V.const (Aligned h.p)) (V.const d) di.up.up k
  let b := lower_view_code s.P s.L s.W s.B s.C s.E (V.const (Aligned h.p)) (V.const t) di.up.up l
  let x := class_at_code s.C s.E di.up.up (evaluated_code s.B di.up.up
    (V.const (prepared (bookOf s h) d)) k)
  let y := class_at_code s.C s.E di.up.up (evaluated_code s.B di.up.up
    (V.const (prepared (bookOf s h) t)) l)
  apply D.iff _ (x.eq y)
  apply (a.lo.eq b.lo).and
  apply (a.hi.lo.eq b.hi.lo).and
  apply D.allN
  let j := Num.norm (V.last A.up.up)
  exact (j.lt a.hi.lo.up).imp ((symbol_at_code s.P s.B s.C s.E (V.const d) r.up (a.hi.up.look j)).eq
    (symbol_at_code s.P s.B s.C s.E (V.const t) r.up (b.hi.up.look j)))

structure Earlier (s : Setting M) (h : Batch M) (d t i : M.obj) : Prop where
  left : M.mem d s.P.X
  right : M.mem t s.P.X
  here : M.mem i s.P.a
  below : Below (bookOf s h) d t i
  old : ∀ j, M.mem j i → agrees s h d t j

theorem minimal (act : Actual s h D₀) (bad : IU4101Lock.Disagreement s h) :
    ∃ d t i, Earlier s h d t i ∧ ¬ IU4102.void i ∧ ¬ agrees s h d t i := by
  obtain ⟨d,t,v,hd,ht,va,_,e⟩ := bad
  obtain ⟨k,l,fail⟩ := IU4101Lock.mismatch s h e
  have f : ¬ agrees s h d t v := fun g => fail (g k l)
  have ord := IU4101.leOrd s.trees.height (.inl va)
  by_cases done : ∀ i, M.mem i v → agrees s h d t i
  · exact ⟨d,t,v,⟨hd,ht,va,e.1,done⟩,fun z => f (by rw [IU4103.emptyEq s.P.H z s.zero]; exact ground_agreement s h act hd ht),f⟩
  obtain ⟨q,m⟩ := IU823FO.sep v (agreement_code s h (V.root M) d t).neg
  have ne : q ≠ M.empty := by
    intro eq
    exact done (fun i iv => Classical.byContradiction fun b => M.empty_spec i (eq ▸ (m i).mpr ⟨iv,b⟩))
  obtain ⟨i,iq,least⟩ := M.foundation q ne
  obtain ⟨iv,no⟩ := (m i).mp iq
  have prev : ∀ j, M.mem j i → agrees s h d t j := fun j ji => Classical.byContradiction fun b =>
    least _ ji ((m _).mpr ⟨ord.1 _ iv _ ji,b⟩)
  refine ⟨d,t,i,⟨hd,ht,s.trees.height.1 _ va _ iv,fun j ji => e.1 _ (ord.1 _ iv _ ji),prev⟩,?_,no⟩
  intro z
  exact no (by rw [IU4103.emptyEq s.P.H z s.zero]; exact ground_agreement s h act hd ht)

theorem earlier_pair (act : Actual s h D₀) (e : Earlier s h d t v) (iv : M.mem i v) (k : N M) :
    ∃ l, SameView (bookOf s h) d t i k l := by
  have ia := s.trees.height.1 _ e.here _ iv
  by_cases z : IU4102.void i
  · obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
    have pre := (prefix_alphabet_iff diag s.tower s.trees e.left e.right (.inl e.here)).mpr e.below
    have source := pre i iv
    have eq := IU4103.emptyEq s.P.H z s.zero
    subst i
    have dst := (canonical_zero diag s.tower act.raw h.table s.trees s.zero s.allocation s.za e.left e.right).mp source
    have prep := prepared_mem _ (native_data s h act).2
    obtain ⟨l,p⟩ := ((physical_rank_iff diag s.tower s.trees (prep d) (prep t) s.za).mp dst).1 k
    exact ⟨l,(ground_agreement s h act e.left e.right k l).mpr p⟩
  have ord := IU4101.leOrd s.trees.height (.inl e.here)
  exact IU4101Lock.nonzero_transfer s h e.right ia z (fun j ji => e.below _ (ord.1 _ iv _ ji)) (e.below _ iv) k

end IU4101Chart
