import IU13BSparseMatrix
import IU13BSparseInternal

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge
theorem outside [Countable M.obj] (tr : Short.Trace L A f U z p) (rd : Short.Reads L r K b z p q)
    (fr : Free L f q D) (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Y)
    (sm : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (hw : real M w) (schema : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w))
    (fail : ¬(SigmaTwo M A ∧ SigmaTwo M Y)) :
    ∃ yes x y, real M x ∧ real M y ∧ ¬M.mem x D ∧ Report M yes θ w x y ∧
      ¬Can M yes L.carrier L.edges r K f U b x y := by
  by_contra no
  have h (s : Bool) : ∃ R, OpenMatrix M R ∧ ∀ x y, real M x → real M y → ¬M.mem x D →
      (sign s (M.atPair A x y) ↔ ∃ a, M.Map a M.omega M.omega ∧
        ∀ t, M.Map t M.omega M.omega → matrix M R x y a t) := by
    obtain ⟨R,c,k⟩ := matrix_report L s top sigma hw schema
    refine ⟨R,c,fun x y hx hy nx => (trace_iff L tr rd fr s hx hy nx).trans
      ⟨(k _ _ hx hy).1,fun l => ?_⟩⟩
    exact Classical.byContradiction fun n => no ⟨s,x,y,hx,hy,nx,(k _ _ hx hy).2 l,n⟩
  obtain ⟨R,c,m⟩ := h true
  obtain ⟨S,d,n⟩ := h false
  apply fail
  refine ⟨Columns.correct top sigma sec sm sub c m,
    Columns.correct top sigma (sections_neg sigma prod sec co) sm sub d ?_⟩
  intro x y hx hy nx
  exact (co _).trans ((and_iff_right ((prod _).mpr ⟨x,y,hx,hy,rfl⟩)).trans (n x y hx hy nx))

end IU13B1.Sparse
