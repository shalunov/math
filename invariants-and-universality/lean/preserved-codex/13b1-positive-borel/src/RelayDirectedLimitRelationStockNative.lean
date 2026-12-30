import RelayLimitRelationStockNative
import RelayDirectedLimitTupleMountNative
import WeftClosureFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DirectedRelationOnTail (M : ZFCModel.{0}) (w O base n L K G : M.obj) :=
  ∀ i j X Y U V a b, M.mem i w → M.mem j w →
    M.atPair O base i → M.atPair O i j →
    M.atPair L i X → M.atPair L j Y → M.atPair K i U → M.atPair K j V →
    M.atPair G i a → M.atPair G j b →
    LeastComparisonCode M n X Y U V a b

theorem directed_relation_on_tail_form (w O base n L K G : Nat) :
    Uniform (fun M s => DirectedRelationOnTail M (s w) (s O) (s base) (s n) (s L) (s K) (s G)) := by
  unfold DirectedRelationOnTail
  repeat first | apply least_comparison_code_form | apply SyntaxAll.entryF |
    apply memF | apply toF | apply allF

def DirectedLimitRelationTail (M : ZFCModel.{0}) (w O base n L K G Mnt T a b : M.obj) :=
  DirectedRelationOnTail M w O base n L K G ∧ M.atPair G base a ∧
    ∀ i U D B s t, M.mem i w → M.atPair O base i →
      M.atPair K i U → M.atPair G i D → M.atPair Mnt i B → M.mem s U → M.Map t n T →
      LimitTupleCorrespond M n B s t → (M.mem s D ↔ M.mem t b)

theorem directed_limit_relation_tail_form (w O base n L K G B T a b : Nat) :
    Uniform (fun M s => DirectedLimitRelationTail M (s w) (s O) (s base) (s n) (s L) (s K) (s G) (s B) (s T) (s a) (s b)) := by
  unfold DirectedLimitRelationTail LimitTupleCorrespond
  repeat first | apply directed_relation_on_tail_form | apply IU13B2.Dyadic.InternalTree.Rise.graph_mapF | apply SyntaxAll.entryF | apply memF | apply con | apply SyntaxAll.cond | apply toF | apply allF | apply exF

theorem actual_directed_limit_relation_evaluation {I O n L J T C B i K G a b U V x y : M.obj}
    (mount : ActualDirectedLimitMount M I O L J T C B)
    (km : M.Map K I V) (gm : M.Map G I U)
    (code : ∀ j, M.mem j I → codes M n (M.app L j) (M.app K j))
    (t : DirectedLimitRelationTail M I O i n L K G B T a b)
    {j : M.obj} (jw : M.mem j I) (ij : M.atPair O i j)
    (xx : M.Map x n (M.app L j)) (yy : M.Map y n T)
    (xy : ∀ k, M.mem k n → M.app y k = M.app (M.app B j) (M.app x k)) :
    M.mem x (M.app G j) ↔ M.mem y b := by
  have mm := (mount.stage _ jw).1.map
  apply t.2.2 j _ _ _ x y jw ij (km.2 _ jw).2 (gm.2 _ jw).2 (mount.maps.2 _ jw).2
    ((code _ jw _).mpr xx) yy
  intro k kk
  exact ⟨_,_,(xx.2 _ kk).2,(mm.2 _ (xx.2 _ kk).1).2,(xy _ kk) ▸ (yy.2 _ kk).2⟩

end IU13B2.Dyadic.InternalTree.Loom
