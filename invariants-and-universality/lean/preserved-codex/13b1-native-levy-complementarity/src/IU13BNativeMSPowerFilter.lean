import IU13BNativeMSIncTower

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def PowerFilter (M : ZFCModel.{0}) (X ν : M.obj) : Prop :=
  M.mem X ν ∧
  (∀ D, M.mem D ν → ∃ t, M.mem t D) ∧
  ∀ D E, M.mem D ν → M.sub D E → M.sub E X → M.mem E ν

theorem finite_successor_filter {k U n μ X Y ν : M.obj} (hU : Ultra M k U)
    (mu : PowerFilter M X μ) (scope : PowerScope M n k μ)
    (hY : ∀ t, M.mem t Y ↔ M.Map t (M.succ n) k)
    (hν : FiniteSuccSpec M n U μ Y ν) : PowerFilter M Y ν := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨B,hB⟩ := hU.nonempty
    exact (hν _).mpr ⟨fun _ h => h,X,mu.1,fun a ha =>
      ⟨B,hB,fun b hb => by
        obtain ⟨t,m,p⟩ := appendAt_exists (scope _ _ mu.1 ha) (hU.sets _ hB _ hb)
        exact ⟨t,(hY _).mpr m,p⟩⟩⟩
  · intro D hD
    obtain ⟨_,A,hA,p⟩ := (hν _).mp hD
    obtain ⟨a,ha⟩ := mu.2.1 _ hA
    obtain ⟨B,hB,q⟩ := p _ ha
    obtain ⟨b,hb,_⟩ := hU.free _ hB M.empty
    obtain ⟨t,td,_⟩ := q _ hb
    exact ⟨t,td⟩
  · intro D E hd de ey
    obtain ⟨_,A,hA,p⟩ := (hν _).mp hd
    refine (hν _).mpr ⟨ey,A,hA,fun a ha => ?_⟩
    obtain ⟨B,hB,q⟩ := p _ ha
    exact ⟨B,hB,fun b hb => by obtain ⟨t,dt,ap⟩ := q _ hb; exact ⟨t,de _ dt,ap⟩⟩

theorem finite_measure_filters {k U : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (hω : M.mem M.omega k) :
    ∃ A J, M.Map J M.omega A ∧
    M.app J M.empty = M.singleton (M.singleton M.empty) ∧
    (∀ n, M.mem n M.omega → ∃ X,
        (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
        FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n))) ∧
    ∀ n, M.mem n M.omega → PowerScope M n k (M.app J n) ∧
      CompleteOn M k (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n k) ∧ PowerFilter M X (M.app J n) := by
  obtain ⟨A,J,mJ,base,step,loc⟩ := finite_measure_increasing hU hk hω
  have ind : ∀ n, M.mem n M.omega → ∀ ν, M.atPair J n ν →
      ∃ X, SupportStock M n k X ∧ PowerFilter M X ν := by
    refine M.induct (push J (M.env k)) (fun q => ∀ ν, M.atPair (q 1) (q 0) ν →
      ∃ X, SupportStock M (q 0) (q 2) X ∧ PowerFilter M X ν)
      (by unfold SupportStock SupportMap PowerFilter; sets16410) ?_ ?_
    · intro ν hν
      change M.atPair J M.empty ν at hν
      have e := (map_at mJ hν).symm.trans base
      subst ν
      have si (p q : M.obj) : M.mem p (M.singleton q) ↔ p = q :=
        (M.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
      refine ⟨M.singleton M.empty,fun t => (si _ _).trans ?_,(si _ _).mpr rfl,?_,?_⟩
      · rw [supportMap_iff]
        constructor
        · rintro rfl
          exact ⟨fun z ze => (M.laws.empty_spec _ ze).elim,fun j hz => (M.laws.empty_spec _ hz).elim⟩
        · intro m
          exact M.laws.ext _ _ (fun z => ⟨fun hz => by
            obtain ⟨i,hi,_,_,_⟩ := m.1 _ hz
            exact (M.laws.empty_spec _ hi).elim,fun hz => (M.laws.empty_spec _ hz).elim⟩)
      · intro D hD
        exact ⟨M.empty,((si _ _).mp hD).symm ▸ (si _ _).mpr rfl⟩
      · intro D E hD de eX
        exact (si _ _).mpr (M.laws.ext _ _ (fun z =>
          ⟨fun zE => eX _ zE,fun zX => de _ (((si _ _).mp hD).symm ▸ zX)⟩))
    · intro n hn ih ν hν
      change M.atPair J (M.succ n) ν at hν
      rw [←map_at mJ hν]
      obtain ⟨X,_,hx⟩ := ih _ (mJ.2 _ hn).2
      obtain ⟨Y,hY,spec⟩ := step _ hn
      exact ⟨Y,fun t => (hY t).trans supportMap_iff.symm,
        finite_successor_filter hU hx (loc _ hn).1 hY spec⟩
  refine ⟨A,J,mJ,base,step,fun n hn => ⟨(loc _ hn).1,(loc _ hn).2.1,(loc _ hn).2.2,?_⟩⟩
  obtain ⟨X,x,h⟩ := ind _ hn _ (mJ.2 _ hn).2
  exact ⟨X,fun t => (x t).trans supportMap_iff,h⟩

end IU13B1.Large
