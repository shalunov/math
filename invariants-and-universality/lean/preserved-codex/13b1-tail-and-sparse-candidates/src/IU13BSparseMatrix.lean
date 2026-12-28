import IU13BSparseFilter

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU13B.ModelBT IU13B.ModelBT.Wadge
variable (L : Presentation P) {θ : Formula}

theorem matrix_report [Countable M.obj] (yes : Bool)
    (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (hw : real M w) (schema : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w)) :
    ∃ S, OpenMatrix M S ∧ ∀ x y, real M x → real M y →
      let H := ∃ a, M.Map a M.omega M.omega ∧ ∀ t, M.Map t M.omega M.omega → matrix M S x y a t
      (Can M yes L.carrier L.edges r K f U b x y → H) ∧ (H → Report M yes θ w x y) := by
  obtain ⟨ψ,d,k⟩ := compile M yes
  obtain ⟨S,h,l⟩ := report_matrix top sigma θ ψ hw
  exact ⟨S,h,fun x y hx hy => ⟨fun m => (l _ _ hx hy).mp
    (positive L d hw hx hy (schema _ _ hx hy) m),fun m => k _ _ _ _ ((l _ _ hx hy).mpr m)⟩⟩

theorem found [Countable M.obj] (tr : Short.Trace L A f U z p) (rd : Short.Reads L r K b z p q)
    (fr : Free L f q D) (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (sigma : Generated M (M.power M.omega) T C)
    (prod : M.Product (M.power M.omega) (M.power M.omega) X)
    (sec : Sections M (M.power M.omega) C A) (co : complement M X A Y)
    (sm : M.AtMost D M.omega) (sub : M.sub D (M.power M.omega))
    (hw : real M w) (schema : ∀ x y, real M x → real M y →
      θ.holds M.mem (data M L.carrier L.edges r K f U b x y w))
    (fail : ¬(SigmaTwo M A ∧ SigmaTwo M Y)) :
    ∃ yes x y, real M x ∧ real M y ∧ Report M yes θ w x y ∧
      ¬Can M yes L.carrier L.edges r K f U b x y := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply signed_definitions L tr rd fr top sigma prod sec co sm sub
  intro yes
  obtain ⟨S,h,k⟩ := matrix_report L yes top sigma hw schema
  refine ⟨S,h,fun x y hx hy => ⟨(k _ _ hx hy).1,fun l => ?_⟩⟩
  exact Classical.byContradiction fun u => no ⟨_,_,_,hx,hy,(k _ _ hx hy).2 l,u⟩

end IU13B1.Sparse
