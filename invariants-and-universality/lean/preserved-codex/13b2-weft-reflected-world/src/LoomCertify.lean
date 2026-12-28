import LoomStageRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


def Receives (V : ZFCModel.{0}) (θ : Formula) (Q D z h N U F : V.obj) :=
  Screen V Q D z U ∧ ∃ B o, V.Map F U B ∧ Checked V Q h o ∧
    ∀ t y x, V.mem t U → V.atPair F t x → V.atPair D y t →
      ∃ q, V.atPair D q y ∧ Interpret V D (Arg V x N o) θ q

theorem receiveF (θ : Formula) (Q D z h N U F : Nat) :
    Uniform (fun M s => Receives M θ (s Q) (s D) (s z) (s h) (s N) (s U) (s F)) := by
  unfold Receives Screen Bank13B2.anti Bank13B2.common
  repeat first | apply graph_mapF | apply checkedF | apply argF | apply SyntaxAll.entryF |
    apply memF | apply eqF | apply con | apply toF | apply exF | apply allF

theorem certify [Countable V.obj] (M : Presentation O) (e : Encodes φ Printed)
    (w : Sheet M π k N U F) :
    Receives V φ M.carrier M.edges V.empty (key V π k) N U F := by
  obtain ⟨o,r⟩ := labels_total V M.carrier (key V π k)
  obtain ⟨_,s,⟨B,m⟩,l⟩ := w
  refine ⟨s,B,o,m,r,?_⟩
  intro t y x a z u
  obtain ⟨G,g,b⟩ := generate O ((M.edge _ _).mp u).1
  have h₀ := l g _ (g.weaker _ b _ ((M.edge _ _).mp u)) a
  have d : φ.holds g.mem (g.name ∘ Arg V x N o) := by
    apply (e (extension M g) (g.name ∘ Arg V x N o)).mpr
    change Printed (extension M g) (g.name x) (g.name N) (g.name o)
    have o₀ := (check_eq M g r).symm.trans (key_up (checkInclusion M g) π k)
    rw [o₀,←map_at m z]
    exact printed_iff.mpr h₀
  obtain ⟨p,i,j⟩ := (g.truth _ _).mp d
  obtain ⟨q,_,c,v⟩ := g.directed _ b _ i
  exact ⟨q,(M.edge _ _).mpr c,(interpret_iff M _ _ c.1).mpr
    (IU11121.Forcing.monotone _ _ _ j v)⟩

theorem dense_value (M : Presentation O) (g : Generic O G) (a : t ∈ G)
    (d : ∀ y, V.atPair M.edges y t → ∃ q, V.atPair M.edges q y ∧
      Interpret V M.edges (Arg V x N u) φ q) : φ.holds g.mem (g.name ∘ Arg V x N u) := by
  obtain ⟨B,b⟩ := V.cut M.carrier (push M.edges (push x (push N (V.env u))))
    (fun z => Interpret V (z 1) (Arg V (z 2) (z 3) (z 4)) φ (z 0)) (by apply dArg)
  change ∀ q, V.mem q B ↔ V.mem q M.carrier ∧ Interpret V M.edges (Arg V x N u) φ q at b
  obtain ⟨p,v,w|w⟩ := g.ground B
  · exact (satisfaction M g _ _).mpr ⟨p,v,((b _).mp w).2⟩
  obtain ⟨q,_,l,c⟩ := g.directed _ v _ a
  obtain ⟨y,k,j⟩ := d _ ((M.edge _ _).mpr c)
  have z := (M.edge _ _).mp k
  exact (w _ (z.trans l) ((b _).mpr ⟨(M.valid _).mpr z.1,j⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
