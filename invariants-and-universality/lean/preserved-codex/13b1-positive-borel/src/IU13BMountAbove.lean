import IU13BMountLowerBranch
import IU13BWRanks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}

theorem above (o : M.Ordinal δ) (Tree : M.obj) :
    ∃ ν θ Tower, M.Ordinal θ ∧ levels M θ Tower ∧ M.mem (M.succ ν) (M.succ θ) ∧
      M.mem δ ν ∧ M.mem Tree (M.app Tower ν) := by
  obtain ⟨a,r⟩ := rank_total M Tree
  have z : ∃ ν, M.Ordinal ν ∧ M.mem δ ν ∧ M.sub a ν := by
    rcases ord_compare o r.1 with l|l
    · exact ⟨_,next_ordinal o,at_top _ _,fun _ x => below_top (l _ x)⟩
    exact ⟨_,r.1,l,fun _ h => h⟩
  obtain ⟨ν,ord,dv,s⟩ := z
  obtain ⟨H,h⟩ := levels.exists_of_ordinal ord
  obtain ⟨T,t⟩ := levels.exists_of_ordinal (next_ordinal ord)
  have id := t.agree h (next_ordinal ord) (below_top (at_top _ _)) (at_top _ _)
  exact ⟨ν,_,T,next_ordinal ord,t,at_top _ _,dv,by rw [id]; exact r.upper ord h s⟩

end Arena
end IU13B1.Neeman
