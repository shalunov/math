import RelayLimitInternalTupleMountNative
import WeftClosureFormula

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def LeastComparisonCode (M : ZFCModel.{0}) (n X Y U V a b : M.obj) :=
  ∀ G, ClosedTable M n X Y U V G → M.atPair G a b

theorem least_comparison_code_form (n X Y U V a b : Nat) :
    Uniform (fun M s => LeastComparisonCode M (s n) (s X) (s Y) (s U) (s V) (s a) (s b)) := by
  unfold LeastComparisonCode
  repeat first | apply table_form | apply SyntaxAll.entryF | apply toF | apply allF

theorem least_comparison_code_iff {n X Y U V a b : M.obj}
    (u : codes M n X U) (v : codes M n Y V) :
    LeastComparisonCode M n X Y U V a b ↔
      ∀ G, Closed M n X Y U V G → M.atPair G a b :=
  ⟨fun h G g => h G ((table_closed u v).mpr g),fun h G g => h G ((table_closed u v).mp g)⟩

def RelationOnTail (M : ZFCModel.{0}) (w base n L K G : M.obj) :=
  ∀ i j X Y U V a b, M.mem i w → M.mem j w →
    (base = i ∨ M.mem base i) → (i = j ∨ M.mem i j) →
    M.atPair L i X → M.atPair L j Y → M.atPair K i U → M.atPair K j V →
    M.atPair G i a → M.atPair G j b →
    LeastComparisonCode M n X Y U V a b

theorem relation_on_tail_form (w base n L K G : Nat) :
    Uniform (fun M s => RelationOnTail M (s w) (s base) (s n) (s L) (s K) (s G)) := by
  unfold RelationOnTail
  repeat first | apply least_comparison_code_form | apply SyntaxAll.entryF |
    apply memF | apply eqF | apply dis | apply toF | apply allF

def LimitTupleCorrespond (M : ZFCModel.{0}) (n B s t : M.obj) :=
  ∀ i, M.mem i n → ∃ x y, M.atPair s i x ∧ M.atPair B x y ∧ M.atPair t i y

def LimitRelationTail (M : ZFCModel.{0}) (w base n L K G Mnt T a b : M.obj) :=
  RelationOnTail M w base n L K G ∧ M.atPair G base a ∧
    ∀ i U D B s t, M.mem i w → (base = i ∨ M.mem base i) →
      M.atPair K i U → M.atPair G i D → M.atPair Mnt i B → M.mem s U → M.Map t n T →
      LimitTupleCorrespond M n B s t → (M.mem s D ↔ M.mem t b)

theorem limit_relation_tail_form (w base n L K G B T a b : Nat) :
    Uniform (fun M s => LimitRelationTail M (s w) (s base) (s n) (s L) (s K) (s G) (s B) (s T) (s a) (s b)) := by
  unfold LimitRelationTail LimitTupleCorrespond
  repeat first | apply relation_on_tail_form | apply IU13B2.Dyadic.InternalTree.Rise.graph_mapF | apply SyntaxAll.entryF | apply eqF | apply memF | apply dis | apply con | apply SyntaxAll.cond | apply toF | apply allF | apply exF

theorem actual_limit_relation_evaluation {n L J T C B i K G a b U V x y : M.obj}
    (mount : ActualLimitMount M L J T C B)
    (km : M.Map K M.omega V) (gm : M.Map G M.omega U)
    (code : ∀ j, M.mem j M.omega → codes M n (M.app L j) (M.app K j))
    (t : LimitRelationTail M M.omega i n L K G B T a b)
    {j : M.obj} (jw : M.mem j M.omega) (ij : StageLE M i j)
    (xx : M.Map x n (M.app L j)) (yy : M.Map y n T)
    (xy : ∀ k, M.mem k n → M.app y k = M.app (M.app B j) (M.app x k)) :
    M.mem x (M.app G j) ↔ M.mem y b := by
  have mm := (mount.stage _ jw).1.map
  apply t.2.2 j _ _ _ x y jw ij (km.2 _ jw).2 (gm.2 _ jw).2 (mount.maps.2 _ jw).2
    ((code _ jw _).mpr xx) yy
  intro k kk
  exact ⟨_,_,(xx.2 _ kk).2,(mm.2 _ (xx.2 _ kk).1).2,(xy _ kk) ▸ (yy.2 _ kk).2⟩

end IU13B2.Dyadic.InternalTree.Loom
