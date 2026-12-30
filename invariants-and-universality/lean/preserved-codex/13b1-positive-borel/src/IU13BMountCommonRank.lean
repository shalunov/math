import IU13BMountPayoffs
import IU13BMountDeriveRoom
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
open IU13B1.RankClock IU13B1.RankClock.Rule5
variable {Clock K Tree θ Tower νL Pool Par Subtype High Cap : M.obj}

theorem all_padding (o : M.Ordinal δ) (T : M.obj) :
    ∃ ν θ Tower, M.Cofinality θ θ ∧ levels M θ Tower ∧ M.mem (M.succ ν) (M.succ θ) ∧
      M.mem δ ν ∧ ∀ K Tree, (∀ p, M.mem p Tree ↔ HistoryMark.VacuousNode M T K p) →
        M.mem Tree (M.app Tower ν) := by
  obtain ⟨P,p⟩ := M.cartesian M.omega M.omega
  obtain ⟨B,b⟩ := M.cartesian M.omega (M.power P)
  obtain ⟨D,d⟩ := M.cartesian T B
  obtain ⟨ν,θ,R,ord,h,bound,dv,cap⟩ := above o (M.power D)
  obtain ⟨γ,g,tg⟩ := Derived.regular_room ord
  obtain ⟨Tower,w⟩ := levels.exists_of_ordinal g.1.1
  have vt := below_le ord bound (at_top _ _)
  have e := w.agree h g.1.1 (below_top tg) (below_top vt)
  refine ⟨ν,γ,Tower,g,w,?_,dv,?_⟩
  · apply below_top
    rcases (M.mem_succ _ _).mp bound with l|l
    · exact g.1.1.1 _ tg _ l
    exact l.symm ▸ tg
  intro K Tree pad
  rw [e]
  apply h.trans ord (below_top vt) _ cap
  apply (M.laws.power_spec _ _).mpr
  intro z m
  obtain ⟨v,n,a,rfl,u,i,_,l⟩ := (pad z).mp m
  exact (d _).mpr ⟨v,_,u,(b _).mpr ⟨_,_,i,Calculus.row_bound p i l,rfl⟩,rfl⟩

end Arena
end IU13B1.Neeman
