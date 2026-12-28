import IU13BNativeFullFrozenProjection
import IU13BNativeSectionReadTreePrefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {π F d κ Y R U V C T : M.obj}

private theorem pack_read (p : PackedGameTree M π C T)
    (n l r z u b g : M.obj) :
    M.mem (PackNode M n l r z u b g) T ↔
      M.mem n M.omega ∧ M.sub l n ∧ M.sub r n ∧ M.sub z n ∧ InputWindow M π n l r z u ∧
      M.mem (M.ordered (M.ordered n (M.ordered b g)) (M.ordered n (M.ordered b u))) C := by
  refine (p _).trans ⟨?_,fun h => ⟨n,l,r,z,u,b,g,rfl,h⟩⟩
  rintro ⟨n',l',r',z',u',p',g',eq,h⟩
  obtain ⟨g₁,g₂⟩ := ordered_inj (M := M) eq
  obtain ⟨s₁,s₂⟩ := ordered_inj (M := M) g₁
  obtain ⟨nl,pg⟩ := ordered_inj (M := M) s₁
  obtain ⟨_,pu⟩ := ordered_inj (M := M) s₂
  obtain ⟨pp,gg⟩ := ordered_inj (M := M) pg
  obtain ⟨_,uu⟩ := ordered_inj (M := M) pu
  obtain ⟨ll,rrz⟩ := ordered_inj (M := M) g₂
  obtain ⟨rr,zz⟩ := ordered_inj (M := M) rrz
  exact nl.symm ▸ ll.symm ▸ rr.symm ▸ zz.symm ▸ uu.symm ▸ pp.symm ▸ gg.symm ▸ h

private theorem prefix_bits (M : ZFCModel.{0}) (x n : M.obj) : ∃ u, BitsAt M x n u := by
  obtain ⟨u,c⟩ := M.cut n (M.env x) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  exact ⟨u,fun i h => ((c i).mp h).1,fun i hi => (c i).trans (and_iff_right hi)⟩

/-- The full packed tree, with two displayed and three auxiliary
binary tracks plus the ordinal rank tape, is downward closed at
every actual internal length. -/
theorem packed_game_prefix
    (rw : RankedTree M F d κ U) (rd : SectionReadTree M F d Y R V)
    (j : CorrespondingProduct M U V C) (pt : PackedGameTree M π C T)
    {n l r z u p g : M.obj} (h : M.mem (PackNode M n l r z u p g) T)
    (m : M.obj) (mw : M.mem m M.omega) (sub : M.sub m n) :
    ∃ l' r' z' u' p' g', BitsAt M l m l' ∧ BitsAt M r m r' ∧ BitsAt M z m z' ∧
      BitsAt M u m u' ∧ BitsAt M p m p' ∧ M.sub g' g ∧
      M.mem (PackNode M m l' r' z' u' p' g') T := by
  obtain ⟨_,_,_,_,win,c⟩ := (pack_read pt _ _ _ _ _ _ _).mp h
  obtain ⟨u',p',g',ub,pb,gs,ct⟩ := correspondingProduct_prefix rw rd j c m mw sub
  obtain ⟨l',lb⟩ := prefix_bits M l m
  obtain ⟨r',rb⟩ := prefix_bits M r m
  obtain ⟨z',zb⟩ := prefix_bits M z m
  refine ⟨l',r',z',u',p',g',lb,rb,zb,ub,pb,gs,(pack_read pt _ _ _ _ _ _ _).mpr
    ⟨mw,lb.1,rb.1,zb.1,?_,ct⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro i k im km ad
    exact (lb.2 _ im).trans ((win.1 _ _ (sub _ im) (sub _ km) ad).trans (ub.2 _ km).symm)
  · intro i k im km ad
    exact (rb.2 _ im).trans ((win.2.1 _ _ (sub _ im) (sub _ km) ad).trans (ub.2 _ km).symm)
  · intro i k im km ad
    exact (zb.2 _ im).trans ((win.2.2 _ _ (sub _ im) (sub _ km) ad).trans (ub.2 _ km).symm)

end IU13B1.NativeProjection
