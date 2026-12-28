import IU13BNativeMSBadTests

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem meet_all_bad_tests_at_shared_stage {k A U I P O H W Q Y N D : M.obj}
    (ok : M.Ordinal k) (wk : M.mem M.omega k)
    (sm : Small M k I) (prod : M.Product I M.omega P) (sub : M.sub O P)
    (filter : PowerFilter M A U) (complete : CompleteOn M k U)
    (dm : M.Map D I H)
    (tests : ∀ i, M.mem i I → FailingTests M k (M.app Q i) W
      (M.app D i) (M.app Y i) (M.app N i) M.omega)
    (same : ∀ i j, M.mem i I → M.mem j M.omega →
      M.mem (M.ordered i j) O → M.app (M.app N i) j = U)
    (unique : ∀ i j v, M.mem i I → M.mem j M.omega →
      M.atPair (M.app N i) j v → v = M.app (M.app N i) j) :
    ∃ B, M.mem B U ∧ ∀ i j, M.mem i I → M.mem j M.omega →
      M.mem (M.ordered i j) O → M.sub B (M.app (M.app D i) j) := by
  have small : Small M k O := by
    obtain ⟨a,ak,p⟩ := small_product ok wk sm ⟨_,wk,M.refl_bound _⟩ prod
    exact ⟨a,ak,IU16410.ZFCModel.trans (sub_bound sub) p⟩
  obtain ⟨R,r⟩ := M.relate O U (M.env D)
    (fun s => ∃ i j f, s 0 = M.ordered i j ∧ M.atPair (s 2) i f ∧ M.atPair f j (s 1))
    (by sets16410)
  change M.Rel O U R (fun a v => ∃ i j f, a = M.ordered i j ∧
    M.atPair D i f ∧ M.atPair f j v) at r
  obtain ⟨F,fm,p⟩ := select r (by
    intro a aO
    obtain ⟨i,j,iI,jw,rfl⟩ := (prod _).mp (sub _ aO)
    have t := tests _ iI
    have map := supportMap_iff.mp t.1
    obtain ⟨_,u,_,ur,x, _⟩ := t.2.1 _ _ jw (map.2 _ jw).2
    rw [unique _ _ _ iI jw ur,same _ _ iI jw aO] at x
    exact ⟨_,x,_,_,_,rfl,(dm.2 _ iI).2,(map.2 _ jw).2⟩)
  obtain ⟨B,bU,all⟩ := complete_on_small_index filter complete small fm
  refine ⟨B,bU,fun i j iI jw aO => ?_⟩
  obtain ⟨a,b,f,e,df,fx⟩ := p _ aO
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  rw [←map_at dm df] at fx
  rw [map_at (supportMap_iff.mp (tests _ iI).1) fx]
  exact all _ aO

end IU13B1.Large
