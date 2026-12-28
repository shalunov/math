import SharpMarkedCertificateReflect
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}

theorem sharp_marked_original_coded_row (M : Presentation O) {B p x y c : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y)
    (h : Certificate O c) (t : Triples O c p x y) :
    ∃ K, sharpLiteralConstructible V B K ∧ Certificate O K ∧ Triples O K p x y := by
  obtain ⟨a,U,oa,hU,xU,yU⟩ := sharp_marked_two_members xc yc
  have tr := sharp_marked_stage_transitive oa hU
  have uc := sharp_marked_stage_is_member oa hU
  obtain ⟨J,jc,pairs⟩ := sharp_marked_actual_product uc uc
  obtain ⟨R,rc,rows⟩ := sharp_marked_actual_product pc jc
  obtain ⟨K,kc,ks,kh,maxi⟩ := sharp_marked_greatest_internal_certificate M pc lc rc jc uc pairs rows
    (sharp_name_stock_of_transitive tr)
  exact ⟨K,kc,kh,sharp_ambient_certificate_reflects M uc pc kc ks kh maxi pairs rows tr h xU yU t⟩

end IU13B2.Dyadic.InternalTree.Loom
