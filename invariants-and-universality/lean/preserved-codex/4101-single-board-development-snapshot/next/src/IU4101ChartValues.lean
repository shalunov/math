import IU4101ChartProbe
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint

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


variable {i v Z : M.obj}
def bank (s : Setting M) (i : M.obj) : ValueBank M where
  cap := M.power (rowCap s.C)
  value := fun d k => valueClass s.B s.C s.E d i k
  bounded := fun d k => (M.power_spec _ _).mpr (fun z e =>
    ((class_at_mem s.C s.E i (evaluated s.B i d k) z).mp e).1)
  internal := fun d k => class_at_code s.C s.E (V.const _) (evaluated_code s.B (V.const _) d k)

theorem bank_compare (ia : M.mem i s.P.a) : Compare (bank s i) s.B s.E i := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  intro d t J K f g u v a b k l
  have left := ((diag.eval _ _).mp u).2
  have right := ((diag.eval _ _).mp v).2
  have row := (left.2 _ _ ia a).choose_spec.2.1
  change _ ↔ classAt s.C s.E i (evaluated s.B i d k) = classAt s.C s.E i (evaluated s.B i t l)
  unfold evaluated
  rw [read_old diag.family u,read_old diag.family v,read_old left.1 a,read_old right.1 b]
  exact (class_at_eq s.tower s.trees.ladders s.trees.height ia
    (IU4103.typed row (legal_read_old row k.ok)).2).symm

theorem compare_bank (ia : M.mem i s.P.a) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    {b : ValueBank M} (c : Compare b s.B s.E i) (k l : N M) :
    valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E t i l ↔ b.value d k = b.value t l := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,u⟩ := IU4103.total diag.family hd
  obtain ⟨K,v⟩ := IU4103.total diag.family ht
  obtain ⟨f,a⟩ := IU4103.total ((diag.eval _ _).mp u).2.1 ia
  obtain ⟨g,b'⟩ := IU4103.total ((diag.eval _ _).mp v).2.1 ia
  exact (bank_compare s ia u v a b' k l).symm.trans (c u v a b' k l)

theorem class_test (ia : M.mem i s.P.a) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (k l : N M) :
    valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E t i l ↔
      IU4102.rel s.E i (evaluated s.B i d k) (evaluated s.B i t l) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨J,u⟩ := IU4103.total diag.family hd
  obtain ⟨K,v⟩ := IU4103.total diag.family ht
  have left := ((diag.eval _ _).mp u).2
  have right := ((diag.eval _ _).mp v).2
  obtain ⟨f,a⟩ := IU4103.total left.1 ia
  obtain ⟨g,b⟩ := IU4103.total right.1 ia
  rw [show evaluated s.B i d k = read M f k.v by
        unfold evaluated; rw [read_old diag.family u,read_old left.1 a],
      show evaluated s.B i t l = read M g l.v by
        unfold evaluated; rw [read_old diag.family v,read_old right.1 b]]
  exact (bank_compare s ia u v a b k l).symm

theorem zero_test (ia : M.mem i s.P.a) (zi : IU4102.void i) (hd : M.mem d s.P.X)
    (ht : M.mem t s.P.X) (k l : N M) :
    valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E t i l ↔ rawPath i d k = rawPath i t l := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have rel := (class_test s ia hd hd k k).mp rfl
  have rel' := (class_test s ia ht ht l l).mp rfl
  have a := ((IU4101.relSame s.P.H s.tower (.inl ia)).mp rel).1
  have b := ((IU4101.relSame s.P.H s.tower (.inl ia)).mp rel').1
  rw [class_test s ia hd ht,zero_row_equality s.tower ia zi a b,
    zero_evaluated_actual diag hd ia zi,zero_evaluated_actual diag ht ia zi]

theorem limit_test (ia : M.mem i s.P.a) (li : IU4102.lim i) (hd : M.mem d s.P.X)
    (ht : M.mem t s.P.X) (k l : N M) :
    valueClass s.B s.C s.E d i k = valueClass s.B s.C s.E t i l ↔
    ∀ n : N M, valueClass s.B s.C s.E d (rung s.L i n) (asN M (address s.L s.W i (rawPath i d k) n)) =
      valueClass s.B s.C s.E t (rung s.L i n) (asN M (address s.L s.W i (rawPath i t l) n)) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  let c := actualRungs s.L s.C s.E s.B i
  have e : Compare (limitBank c s.L s.W i) s.B s.E i :=
    actual_coded_limit_compare diag s.tower s.trees.ladders s.trees.height ia li
  refine (compare_bank s ia hd ht e k l).trans ?_
  have a := interpretation_spec c s.L s.W i d k
  have b := interpretation_spec c s.L s.W i t l
  change interpretation c s.L s.W i d k = interpretation c s.L s.W i t l ↔ _
  constructor
  · intro v n
    exact (a.2 n).symm.trans ((congrArg (fun z => read M z n.v) v).trans (b.2 n))
  intro u
  apply IU311Internal.On.ext a.1 b.1
  intro n hn
  exact (a.2 ⟨n,hn⟩).trans ((u ⟨n,hn⟩).trans (b.2 ⟨n,hn⟩).symm)

end IU4101Chart
