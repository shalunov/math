import IU13BNativeRule5MountBranch
import IU13BNativeRule5MountTrace

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B1.NativeProjection
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
open IU13B2.Dyadic.StemCode
variable {M : ZFCModel.{0}} {F d κ T H C π n p g : M.obj}

private theorem correspondingProduct_at (c : CorrespondingProduct M T H C)
    (n p g q : M.obj) :
    M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p q))) C ↔
      M.mem (M.ordered n (M.ordered p g)) T ∧ M.mem (M.ordered n (M.ordered p q)) H := by
  refine (c _).trans ⟨?_,fun h => ⟨n,p,g,q,rfl,h⟩⟩
  rintro ⟨j,u,a,b,e,ht,hh⟩
  obtain ⟨t₁,t₂⟩ := ordered_inj (M := M) e
  exact ⟨t₁.symm ▸ ht,t₂.symm ▸ hh⟩

private theorem packedGameTree_at (h : PackedGameTree M π C T)
    (n l r z u p g : M.obj) :
    M.mem (PackNode M n l r z u p g) T ↔
      M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧ M.sub z n ∧ InputWindow M π n l r z u ∧
      M.mem (M.ordered (M.ordered n (M.ordered p g)) (M.ordered n (M.ordered p u))) C := by
  refine (h _).trans ⟨?_,fun a => ⟨n,l,r,z,u,p,g,rfl,a⟩⟩
  rintro ⟨n',l',r',z',u',p',g',eq,pr⟩
  obtain ⟨g₁,g₂⟩ := ordered_inj (M := M) eq
  obtain ⟨s₁,s₂⟩ := ordered_inj (M := M) g₁
  obtain ⟨nl,pg⟩ := ordered_inj (M := M) s₁
  obtain ⟨_,pu⟩ := ordered_inj (M := M) s₂
  obtain ⟨pp,gg⟩ := ordered_inj (M := M) pg
  obtain ⟨_,uu⟩ := ordered_inj (M := M) pu
  obtain ⟨ll,rrz⟩ := ordered_inj (M := M) g₂
  obtain ⟨rr,zz⟩ := ordered_inj (M := M) rrz
  exact nl.symm ▸ ll.symm ▸ rr.symm ▸ zz.symm ▸ uu.symm ▸ pp.symm ▸ gg.symm ▸ pr

/-- Compress an existing branch's ordinal trace on the same packed tree.
All five bit prefixes and the complete section witness stay unchanged.
Every finite replacement comes from one narrow trace, so the new nodes
remain coherent at all internal lengths. -/
theorem narrow_packed_branch
    {V : ZFCModel.{0}} {δ κ F D C π T x y : V.obj}
    (d : Inaccessible V δ) (ok : V.Ordinal κ) (dk : V.mem δ κ)
    (typed : OrdinalGameTree V F D κ C) (pt : PackedGameTree V π C T)
    (br : PackedGameBranch V κ T x y) :
    PackedGameBranch V δ T x y := by
  obtain ⟨Y,R,A,B,_,_,ranked,_,product⟩ := typed
  obtain ⟨z,a,r,f,zr,ar,rr,fm,nodes⟩ := br
  obtain ⟨u,um,compare⟩ := narrow_ordinal_trace d ok dk fm
  refine ⟨z,a,r,u,zr,ar,rr,um,?_⟩
  intro n nw
  obtain ⟨l,b,c,w,p,g,lb,bb,cb,wb,pb,gf,hit⟩ := nodes n nw
  obtain ⟨h,hm,hu⟩ := IU13B1.NativeGstar.actual_typed_raw_prefix um nw
  have wide : V.Map h n κ := ⟨hm.1,fun i hi =>
    ⟨ok.1 _ dk _ (hm.2 _ hi).1,(hm.2 _ hi).2⟩⟩
  obtain ⟨_,ls,bs,cs,window,entry⟩ := (packedGameTree_at pt _ _ _ _ _ _ _).mp hit
  obtain ⟨old,sectionNode⟩ := (correspondingProduct_at product _ _ _ _).mp entry
  obtain ⟨_,ps,valid,gm,win⟩ := (rankedTree_at ranked).mp old
  refine ⟨l,b,c,w,p,h,lb,bb,cb,wb,pb,hu,
    (packedGameTree_at pt _ _ _ _ _ _ _).mpr ⟨nw,ls,bs,cs,window,
      (correspondingProduct_at product _ _ _ _).mpr
        ⟨(rankedTree_at ranked).mpr ⟨nw,ps,valid,wide,?_⟩,sectionNode⟩⟩⟩
  intro s t i j hs ht di dj hi hj ip jp st
  have lt := win _ _ _ _ hs ht di dj hi hj ip jp st
  rw [← map_at fm (gf _ (gm.2 _ hj).2),← map_at fm (gf _ (gm.2 _ hi).2)] at lt
  rw [← map_at um (hu _ (hm.2 _ hj).2),← map_at um (hu _ (hm.2 _ hi).2)]
  exact compare _ _ (V.omega_ord.1 _ nw _ hj) (V.omega_ord.1 _ nw _ hi) lt

end IU13B1.NativeProjection
