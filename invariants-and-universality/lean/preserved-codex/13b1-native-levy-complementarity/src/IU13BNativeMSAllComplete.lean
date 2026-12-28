import IU13BNativeMSPowerComplete

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def PowerScope (M : ZFCModel.{0}) (n k ν : M.obj) :=
  ∀ D t, M.mem D ν → M.mem t D → M.Map t n k

def DefCompleteOn (M : ZFCModel.{0}) (k μ : M.obj) :=
  ∀ d g, M.mem d k → SupportMap M g d μ →
    ∃ D, M.mem D μ ∧ ∀ i, M.mem i d → ∀ X, M.atPair g i X → M.sub D X

theorem def_complete_iff {k μ : M.obj} : DefCompleteOn M k μ ↔ CompleteOn M k μ := by
  constructor
  · intro h d g hd hg
    obtain ⟨D,hD,p⟩ := h _ _ hd (supportMap_iff.mpr hg)
    exact ⟨D,hD,fun i hi => p _ hi _ (hg.2 _ hi).2⟩
  · intro h d g hd hg
    have gm := supportMap_iff.mp hg
    obtain ⟨D,hD,p⟩ := h _ _ hd gm
    exact ⟨D,hD,fun i hi X edge => map_at gm edge ▸ p _ hi⟩

theorem finite_measure_all_complete {k U : M.obj} (hU : Ultra M k U) :
    ∃ A J, M.Map J M.omega A ∧
      M.app J M.empty = M.singleton (M.singleton M.empty) ∧
      (∀ n, M.mem n M.omega → ∃ X,
        (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
        FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n))) ∧
      ∀ n, M.mem n M.omega →
        PowerScope M n k (M.app J n) ∧ CompleteOn M k (M.app J n) := by
  obtain ⟨A,J,mJ,base,step⟩ := internal_finite_measure_sequence M k U
  have units (a x : M.obj) : M.mem a (M.singleton x) ↔ a = x :=
    (M.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  have bm : PowerScope M M.empty k (M.singleton (M.singleton M.empty)) := by
    intro D t hD ht
    have e := (units _ _).mp hD
    have e' := (units _ _).mp (e ▸ ht)
    subst t
    exact ⟨fun z ze => (M.laws.empty_spec _ ze).elim,fun j hz => (M.laws.empty_spec _ hz).elim⟩
  have cm : CompleteOn M k (M.singleton (M.singleton M.empty)) := by
    intro d g _ gm
    exact ⟨_,(units _ _).mpr rfl,fun i hi => ((units _ _).mp (gm.2 _ hi).1).symm ▸ fun _ h => h⟩
  refine ⟨A,J,mJ,base,step,fun n hn => ?_⟩
  have ind : ∀ n, M.mem n M.omega → ∀ μ, M.atPair J n μ →
      (∀ D t, M.mem D μ → M.mem t D → SupportMap M t n k) ∧ DefCompleteOn M k μ := by
    refine M.induct (push J (M.env k)) (fun q => ∀ μ, M.atPair (q 1) (q 0) μ →
      (∀ D t, M.mem D μ → M.mem t D → SupportMap M t (q 0) (q 2)) ∧
        DefCompleteOn M (q 2) μ) (by unfold DefCompleteOn SupportMap; sets16410) ?_ ?_
    · intro μ hμ
      change M.atPair J M.empty μ at hμ
      have e := (map_at mJ hμ).symm.trans base
      subst μ
      exact ⟨fun D t d ht => supportMap_iff.mpr (bm _ _ d ht),def_complete_iff.mpr cm⟩
    · intro j hj prev ν vJ
      change M.atPair J (M.succ j) ν at vJ
      rw [←map_at mJ vJ]
      obtain ⟨X,hX,hν⟩ := step _ hj
      obtain ⟨scope,cp⟩ := prev _ (mJ.2 _ hj).2
      refine ⟨fun D t hD ht => supportMap_iff.mpr
        ((hX t).mp (((hν D).mp hD).1 _ ht)),def_complete_iff.mpr ?_⟩
      exact finite_measure_successor_complete hU (def_complete_iff.mp cp) hX
        (fun D t hD ht => supportMap_iff.mp (scope _ _ hD ht)) hν
  obtain ⟨loc,c⟩ := ind _ hn _ (mJ.2 _ hn).2
  exact ⟨fun D t hD ht => supportMap_iff.mp (loc _ _ hD ht),def_complete_iff.mp c⟩

end IU13B1.Large
