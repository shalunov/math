import IU13BMountPadding
import IU13BNativeRule5BranchNode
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

theorem lengths (tree : PackedGameTree M π C T) :
    ∃ L, M.Rel T M.omega L (HistoryMark.PackedLength M) ∧ M.Map L T M.omega := by
  obtain ⟨L,q⟩ := M.relate T M.omega (M.env M.empty)
    (fun s => HistoryMark.PackedLength M (s 0) (s 1)) (by unfold HistoryMark.PackedLength; sets16410)
  refine ⟨L,q,(q.map ?_).1⟩
  intro v vt
  obtain ⟨n,l,r,z,u,p,g,rfl,nw,_⟩ := (tree _).mp vt
  refine ⟨n,nw,⟨_,_,_,_,_,rfl,rfl,rfl⟩,?_⟩
  rintro j _ ⟨_,_,_,_,_,e₁,e₂,e₃⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e₁
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e₂
  exact (ordered_inj (M := M) e₃).1.symm

theorem mount_clock (tree : PackedGameTree M π C T) (clock : HistoryMark.GStarBinaryClock M Clock) :
    ∃ L K Tree, M.Rel T M.omega L (HistoryMark.PackedLength M) ∧ M.Map L T M.omega ∧
      M.Map K T M.omega ∧ (∀ v, M.mem v T → M.app K v = M.app Clock (M.app L v)) ∧
      HistoryMark.Clocked M T Clock K ∧ (∀ p, M.mem p Tree ↔ HistoryMark.VacuousNode M T K p) := by
  obtain ⟨L,q,m⟩ := lengths tree
  obtain ⟨K,km,r⟩ := internal_map_compose m clock.1
  obtain ⟨Tree,pr⟩ := padded M T K
  exact ⟨L,K,Tree,q,m,km,r,HistoryMark.clocked_of_length q m km r,pr⟩

theorem genuine_packed (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (t : PackedGameTree M π C T) :
    HistoryMark.PackedGameBranch M δ T l r ↔ GameTreeProjects M π κ C l r :=
  same_packed_play o hd dk tree grid t

end Arena
end IU13B1.Neeman
