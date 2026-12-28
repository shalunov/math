import IU13BNativeMSRankBound

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def TowerSubTest (M : ZFCModel.{0}) (D j a : M.obj) :=
  ∃ X b, M.atPair D j X ∧ M.mem b X ∧ M.sub b a

theorem measure_one_joint_initial_tests {k i D Z Y N : M.obj}
    (hk : M.Ordinal k) (hω : M.mem M.omega k) (iw : M.mem i M.omega)
    (dm : M.Map D M.omega Z)
    (filter : PowerFilter M (M.app Y i) (M.app N i))
    (complete : CompleteOn M k (M.app N i))
    (scope : ∀ A, M.mem A (M.app N i) → M.sub A (M.app Y i))
    (test : ∀ j, M.mem j M.omega → M.mem (M.app D j) (M.app N j) ∧
      M.sub (M.app D j) (M.app Y j))
    (proj : ∀ j, M.mem j (M.succ i) → ∃ p, M.Map p (M.app Y i) (M.app Y j) ∧
      (∀ a, M.mem a (M.app Y i) → M.sub (M.app p a) a) ∧
      MeasuresBy M (M.app Y i) (M.app Y j) (M.app N i) (M.app N j) p) :
    ∃ C, M.mem C (M.app N i) ∧ ∀ a, M.mem a C ↔ M.mem a (M.app Y i) ∧
      ∀ j, M.mem j (M.succ i) → TowerSubTest M D j a := by
  let ni := M.succ i
  have niw : M.mem ni M.omega := M.laws.infinity.1.2 _ iw
  obtain ⟨R,r⟩ := M.relate ni (M.app N i) (M.env D)
    (fun q => ∀ a, M.mem a (q 1) → TowerSubTest M (q 2) (q 0) a)
    (by unfold TowerSubTest; sets16410)
  change M.Rel ni (M.app N i) R (fun j C => ∀ a, M.mem a C → TowerSubTest M D j a) at r
  obtain ⟨F,fm,p⟩ := select r (by
    intro j ji
    have jw := M.omega_ord.1 _ niw _ ji
    obtain ⟨p,pm,sp,mp⟩ := proj _ ji
    obtain ⟨A,hA⟩ := M.cut (M.app Y i) (push p (M.env (M.app D j)))
      (fun q => ∃ b, M.atPair (q 1) (q 0) b ∧ M.mem b (q 2)) (by sets16410)
    change ∀ a, M.mem a A ↔ M.mem a (M.app Y i) ∧ ∃ b, M.atPair p a b ∧ M.mem b (M.app D j) at hA
    have aN := (mp _ _ (test _ jw).2 hA).mpr (test _ jw).1
    refine ⟨A,aN,fun a aa => ?_⟩
    obtain ⟨ay,b,pb,bd⟩ := (hA _).mp aa
    exact ⟨_,b,(dm.2 _ jw).2,bd,map_at pm pb ▸ sp _ ay⟩)
  obtain ⟨A,aN,sub⟩ := complete _ _ (hk.1 _ hω _ niw) fm
  obtain ⟨C,hC⟩ := M.cut (M.app Y i) (push ni (M.env D))
    (fun q => ∀ j, M.mem j (q 1) → TowerSubTest M (q 2) j (q 0))
    (by unfold TowerSubTest; sets16410)
  change ∀ a, M.mem a C ↔ M.mem a (M.app Y i) ∧
    ∀ j, M.mem j ni → TowerSubTest M D j a at hC
  have all a (aa : M.mem a A) j (ji : M.mem j ni) := p _ ji _ (sub _ ji _ aa)
  have cN : M.mem C (M.app N i) := by
    have aSub := scope _ aN
    exact filter.2.2 _ _ aN (fun a aa => (hC _).mpr ⟨aSub _ aa,all _ aa⟩)
      (fun a ac => ((hC _).mp ac).1)
  exact ⟨C,cN,hC⟩

end IU13B1.Large
