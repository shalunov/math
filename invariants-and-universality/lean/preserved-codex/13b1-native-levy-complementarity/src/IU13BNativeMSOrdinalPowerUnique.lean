import IU13BNativeMSOrdinalFactors
import IU13BNativeMSOrdinalIdentity

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

/-- The ordinal ultrapower presentation at the literal carrier and
measure is unique as three actual model sets, not merely abstractly
isomorphic. The inner Foundation argument is in the original model. -/
theorem native_ordinal_power_presentation_unique {B U α F T L F' T' L' : M.obj}
    (a : OrdPowerPresentation M B U α F T L)
    (b : OrdPowerPresentation M B U α F' T' L') :
    F = F' ∧ T = T' ∧ L = L' := by
  have ff : F = F' := M.laws.ext _ _ fun x => (a.maps x).trans (b.maps x).symm
  subst F'
  have eql f h (fF : M.mem f F) (hF : M.mem h F) :
      M.app L f = M.app L h ↔ M.app L' f = M.app L' h :=
    (a.equal _ _ fF hF).trans (b.equal _ _ fF hF).symm
  obtain ⟨J,r⟩ := M.relate T T' (push L (M.env L'))
    (fun s => ∃ f, M.atPair (s 2) f (s 0) ∧ M.atPair (s 3) f (s 1)) (by sets16410)
  change M.Rel T T' J (fun x y => ∃ f, M.atPair L f x ∧ M.atPair L' f y) at r
  obtain ⟨jm,read⟩ := r.map (by
    intro x xt
    obtain ⟨f,ff,rfl⟩ := a.onto _ xt
    refine ⟨_,(b.rank.2 _ ff).1,⟨f,(a.rank.2 _ ff).2,(b.rank.2 _ ff).2⟩,?_⟩
    rintro y _ ⟨v,l,l'⟩
    have vf := (pair_domain a.rank l).1
    exact (map_at b.rank l').symm.trans ((eql _ _ vf ff).mp (map_at a.rank l)))
  have fac f (ff : M.mem f F) : M.app J (M.app L f) = M.app L' f :=
    map_at jm ((r.2 _ _ (a.rank.2 _ ff).1 (b.rank.2 _ ff).1).mpr
      ⟨f,(a.rank.2 _ ff).2,(b.rank.2 _ ff).2⟩)
  have on : M.Onto J T T' := by
    intro y yT
    obtain ⟨f,fF,rfl⟩ := b.onto _ yT
    exact ⟨M.app L f,(a.rank.2 _ fF).1,fac _ fF⟩
  have lt (x y : M.obj) (xt : M.mem x T) (yt : M.mem y T) :
      M.mem (M.app J x) (M.app J y) ↔ M.mem x y := by
    obtain ⟨f,fF,rfl⟩ := a.onto _ xt
    obtain ⟨h,hF,rfl⟩ := a.onto _ yt
    rw [fac _ fF,fac _ hF]
    exact (b.less _ _ fF hF).trans (a.less _ _ fF hF).symm
  obtain ⟨tt,id⟩ := ordinal_iso_literal_identity a.ordinal b.ordinal jm on lt
  have vals f (fF : M.mem f F) : M.app L f = M.app L' f :=
    (id _ (a.rank.2 _ fF).1).symm.trans (fac _ fF)
  refine ⟨rfl,tt,?_⟩
  subst T'
  exact model_word_eq_of_eval a.rank b.rank vals

theorem native_ordinal_power_presentation_actual {k B U α : M.obj}
    (hk : M.Ordinal k) (w : M.mem M.omega k) (o : M.Ordinal α)
    (f : PowerFilter M B U) (d : PowerDecision M B U)
    (c : CompleteOn M k U) (s : ∀ A, M.mem A U → M.sub A B) :
    ∃ F T L, OrdPowerPresentation M B U α F T L := by
  obtain ⟨F,T,L,fs,ord,m,on,lt,eq⟩ := support_ordinal_ultrapower hk w o f d c s
  exact ⟨F,T,L,fs,ord,m,on,lt,eq⟩

end IU13B1.Large
