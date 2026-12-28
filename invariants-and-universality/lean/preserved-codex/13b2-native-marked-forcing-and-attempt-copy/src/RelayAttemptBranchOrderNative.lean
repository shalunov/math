import RelayCompleteAttemptTreeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem attempt_encoding_unique {X n p g n' p' g' : M.obj}
    (e : X = M.ordered n (M.ordered p g)) (e' : X = M.ordered n' (M.ordered p' g')) :
    n = n' ∧ p = p' ∧ g = g' := by
  obtain ⟨rfl,s⟩ := ordered_inj (M := M) (e.symm.trans e')
  exact ⟨rfl,ordered_inj (M := M) s⟩

theorem actual_attempt_extension_transitive {w z O E J π Q X Y Z : M.obj}
    (ww : M.Ordinal w) (first : ActualAttemptNode M w z O E J π Q X)
    (mid : ActualAttemptNode M w z O E J π Q Y)
    (last : ActualAttemptNode M w z O E J π Q Z)
    (yx : ActualAttemptExtends M Y X) (zy : ActualAttemptExtends M Z Y) :
    ActualAttemptExtends M Z X := by
  obtain ⟨my,py,gy,mx,px,gx,u,v,mye,uye,mxe,vxe,xlt,xy,xyg⟩ := yx
  subst u
  subst v
  obtain ⟨mz,pz,gz,my',py',gy',u,v,mze,uze,mye',vyze,ylt,yz,yzg⟩ := zy
  subst u
  subst v
  obtain ⟨rfl,rfl,rfl⟩ := attempt_encoding_unique mye mye'
  obtain ⟨n,p,g,a,enc,rfl,_,_,_,_,_,rows,_,_,_,_,_⟩ := mid
  obtain ⟨rfl,rfl,rfl⟩ := attempt_encoding_unique mye enc
  obtain ⟨n,p,g,a,enc,rfl,mzw,_,_,_,_,_,_,_,_,_⟩ := last
  obtain ⟨rfl,rfl,rfl⟩ := attempt_encoding_unique mze enc
  refine ⟨mz,pz,gz,mx,px,gx,_,_,mze,rfl,mxe,rfl,(ord_mem ww mzw).1 _ ylt _ xlt,
    fun t ht => yz _ (xy _ ht),?_⟩
  intro i σ τ iσ iτ
  obtain ⟨n,p,g,a,enc,rfl,_,_,_,_,_,firstRows,_,_,_,_,_⟩ := first
  obtain ⟨rfl,rfl,rfl⟩ := attempt_encoding_unique mxe enc
  have root : ∃ k, M.atPair px k i := (firstRows i).mpr ⟨σ,iσ⟩
  obtain ⟨η,iη⟩ := (rows i).mp (by
    obtain ⟨k,ki⟩ := root
    exact ⟨k,xy _ ki⟩)
  exact fun u hu => yzg _ _ _ iη iτ _ (xyg _ _ _ iσ iη _ hu)

end IU13B2.Dyadic.InternalTree.Loom
