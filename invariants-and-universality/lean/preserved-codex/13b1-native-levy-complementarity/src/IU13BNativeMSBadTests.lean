import IU13BNativeMSJointChain

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def PositiveTests (M : ZFCModel.{0}) (D Y N w : M.obj) :=
  ∀ j X, M.mem j w → M.atPair D j X →
    ∃ A U, M.atPair Y j A ∧ M.atPair N j U ∧ M.mem X U ∧ M.sub X A

def TestSolution (M : ZFCModel.{0}) (D G w : M.obj) :=
  ∀ j, M.mem j w → ∃ X a, M.atPair D j X ∧ M.mem a X ∧ M.sub a G

def FailingTests (M : ZFCModel.{0}) (k Q W D Y N w : M.obj) :=
  SupportMap M D w W ∧ PositiveTests M D Y N w ∧
    ¬∃ G, SupportMap M G Q k ∧ TestSolution M D G w

theorem actual_incomplete_tower_has_bounded_test_code {k Q W H Y N A B : M.obj}
    (ym : M.Map Y M.omega A) (nm : M.Map N M.omega B)
    (scope : ∀ j X, M.mem j M.omega → M.sub X (M.app Y j) → M.mem X W)
    (stock : ∀ D, M.mem D H ↔ M.Map D M.omega W)
    (fail : ¬CountableLabelComplete M k Q Y N) :
    ∃ D, M.mem D H ∧ FailingTests M k Q W D Y N M.omega := by
  classical
  by_contra none
  apply fail
  intro V D dm test
  have d' : M.Map D M.omega W := ⟨dm.1,fun j jw => ⟨scope _ _ jw (test _ jw).2,(dm.2 _ jw).2⟩⟩
  have pos : PositiveTests M D Y N M.omega := by
    intro j X jw dX
    rw [←map_at dm dX]
    exact ⟨_,_,(ym.2 _ jw).2,(nm.2 _ jw).2,(test _ jw).1,(test _ jw).2⟩
  have some : ∃ G, SupportMap M G Q k ∧ TestSolution M D G M.omega := by
    by_contra bad
    exact none ⟨D,(stock _).mpr d',supportMap_iff.mpr d',pos,bad⟩
  obtain ⟨G,gm,s⟩ := some
  exact ⟨G,supportMap_iff.mp gm,fun j jw => by
    obtain ⟨X,a,dx,ax,ag⟩ := s _ jw
    exact ⟨a,(map_at dm dx).symm ▸ ax,ag⟩⟩

theorem choose_actual_bad_tower_tests {k I W H Q Y N C₁ C₂ C₃ A B : M.obj}
    (qm : M.Map Q I C₁) (ym : M.Map Y I C₂) (nm : M.Map N I C₃)
    (readY : ∀ i, M.mem i I → M.Map (M.app Y i) M.omega A)
    (readN : ∀ i, M.mem i I → M.Map (M.app N i) M.omega B)
    (scope : ∀ i j X, M.mem i I → M.mem j M.omega →
      M.sub X (M.app (M.app Y i) j) → M.mem X W)
    (stock : ∀ D, M.mem D H ↔ M.Map D M.omega W)
    (fail : ∀ i, M.mem i I → ¬CountableLabelComplete M k
      (M.app Q i) (M.app Y i) (M.app N i)) :
    ∃ D, M.Map D I H ∧ ∀ i, M.mem i I → FailingTests M k
      (M.app Q i) W (M.app D i) (M.app Y i) (M.app N i) M.omega := by
  obtain ⟨R,r⟩ := M.relate I H (push Q (push Y (push N (push k (push W (M.env M.omega))))))
    (fun s => ∃ q y n, M.atPair (s 2) (s 0) q ∧ M.atPair (s 3) (s 0) y ∧
      M.atPair (s 4) (s 0) n ∧ FailingTests M (s 5) q (s 6) (s 1) y n (s 7))
    (by unfold FailingTests PositiveTests TestSolution SupportMap; sets16410)
  change M.Rel I H R (fun i D => ∃ q y n, M.atPair Q i q ∧ M.atPair Y i y ∧
    M.atPair N i n ∧ FailingTests M k q W D y n M.omega) at r
  obtain ⟨D,dm,p⟩ := select r (by
    intro i ii
    obtain ⟨T,hT,t⟩ := actual_incomplete_tower_has_bounded_test_code
      (readY _ ii) (readN _ ii) (fun j X jw h => scope _ _ _ ii jw h) stock (fail _ ii)
    exact ⟨T,hT,_,_,_,(qm.2 _ ii).2,(ym.2 _ ii).2,(nm.2 _ ii).2,t⟩)
  refine ⟨D,dm,fun i ii => ?_⟩
  obtain ⟨q,y,n,iq,iy,in',t⟩ := p _ ii
  rw [map_at qm iq,map_at ym iy,map_at nm in']
  exact t

end IU13B1.Large
