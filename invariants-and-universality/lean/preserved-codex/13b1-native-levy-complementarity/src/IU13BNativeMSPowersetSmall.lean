import IU13BNativeMSPowersetBound

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem complete_free_measure_powerset_small {k U d P : M.obj}
    (hU : Ultra M k U) (ok : M.Ordinal k) (dk : M.mem d k)
    (pow : ∀ z, M.mem z P ↔ M.sub z d) : Small M k P := by
  obtain ⟨α,oa,f,fm,fi,fo⟩ := M.laws.choice P
  obtain ⟨g,gm,gi,_,_⟩ := inverse fm fi fo
  have no : ¬M.AtMost k P := complete_free_measure_excludes_powerset_injection hU dk pow
  rcases ord_compare oa ok with small | large
  · exact (no (IU16410.ZFCModel.trans (sub_bound small) ⟨g,gm,gi⟩)).elim
  · exact ⟨α,large,f,fm,fi⟩

end IU13B1.Large
