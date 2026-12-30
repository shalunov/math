import IU13BMountCompress
import IU13BNativePackedGameTree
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

theorem lower_branch (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) (b : ReadRankBranch M κ C a x f) :
    ∃ r, ReadRankBranch M δ C a x r := by
  obtain ⟨_,_,T,H,_,_,t,_,c⟩ := tree
  obtain ⟨r,rm,read⟩ := lower_trace o hd b.1
  refine ⟨_,rm,?_⟩
  intro n nw
  obtain ⟨u,p,g,ua,px,gf,root⟩ := b.2 _ nw
  obtain ⟨_,_,_,_,eq,hg,hu⟩ := (c _).mp root
  obtain ⟨e₁,e₂⟩ := ordered_inj (M := M) eq
  rw [←e₁] at hg
  rw [←e₂] at hu
  obtain ⟨hn,sub,valid,gm,forward⟩ := (rankedTree_at t).mp hg
  obtain ⟨v,vm,vr⟩ := IU13B.ModelBT.Wadge.restrict_map rm (c := n) (M.omega_ord.1 _ nw)
  refine ⟨_,_,_,ua,px,vr,(c _).mpr ⟨n,p,v,u,rfl,(rankedTree_at t).mpr
    ⟨hn,sub,valid,⟨vm.1,fun _ j => ⟨o.1 _ dk _ (vm.2 _ j).1,(vm.2 _ j).2⟩⟩,?_⟩,hu⟩⟩
  intro s t i j hs ht si tj ni nj ip jp st
  have y := forward s t i j hs ht si tj ni nj ip jp st
  rw [← map_at b.1 (gf _ (gm.2 _ ni).2),← map_at b.1 (gf _ (gm.2 _ nj).2)] at y
  rw [← map_at rm (vr _ (vm.2 _ ni).2),← map_at rm (vr _ (vm.2 _ nj).2)]
  exact read _ _ (M.omega_ord.1 _ nw _ nj) (M.omega_ord.1 _ nw _ ni) y

theorem same_projection (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) :
    GameTreeProjects M π δ C l r ↔ GameTreeProjects M π κ C l r := by
  constructor
  · rintro ⟨z,a,x,f,zr,ar,xr,i,m,h⟩
    exact ⟨z,a,x,f,zr,ar,xr,i,⟨m.1,fun _ j => ⟨o.1 _ dk _ (m.2 _ j).1,(m.2 _ j).2⟩⟩,h⟩
  rintro ⟨z,a,x,f,zr,ar,xr,i,b⟩
  obtain ⟨v,e⟩ := lower_branch o hd dk tree b
  exact ⟨_,_,_,_,zr,ar,xr,i,e⟩

theorem same_packed_play (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (t : PackedGameTree M π C T) :
    PackedGameBranch M δ T l r ↔ GameTreeProjects M π κ C l r :=
  (packedGameBranch_iff grid t).trans (same_projection o hd dk tree)

end Arena
end IU13B1.Neeman
