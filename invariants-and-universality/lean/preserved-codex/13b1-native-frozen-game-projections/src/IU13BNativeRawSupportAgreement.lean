import IU13BNativeRawConstrainedBranch
import IU13BNativeConstrainedWordInclusion

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d π i q T m n u v b₀ : M.obj}

theorem raw_constrained_support_check (w : words M F) (dm : M.Map d F M.omega)
    (di : M.InjOn d F) (grid : Grid M π) (pair : Pairing M q)
    (bm : M.Map b₀ n M.omega) (nw : M.mem n M.omega) (mw : M.mem m M.omega) :
    RawConstrainedSupport E (e.j π) (e.j i) (e.j T) (e.j m) (e.j n) (e.j u) (e.j v) (e.j b₀) ↔
      RawConstrainedSupport M π i T m n u v b₀ := by
  obtain ⟨Q,tab⟩ := exists_passingWords M F π i q T m n u v b₀
  have valid := passingWords_prefix w tab
  have exactE := passingWords_check e grid pair bm tab
  have top := passingWords_branch_iff (words_check e w) (pairing_image e pair)
    (e.natural ▸ map_image e bm)
    (e.natural ▸ (e.mem _ _).mpr nw)
    (e.natural ▸ (e.mem _ _).mpr mw) (grid_up grid e) exactE
  exact top.symm.trans ((passing_support_check e w dm di valid).trans
    (passingWords_branch_iff w pair bm nw mw grid tab))

end IU13B1.NativeProjection
