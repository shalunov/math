import IU13BNativeMSPowerUltra

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem finite_measure_ultrafilters {k U : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (hω : M.mem M.omega k) :
    ∃ A J, M.Map J M.omega A ∧
    M.app J M.empty = M.singleton (M.singleton M.empty) ∧
    (∀ n, M.mem n M.omega → ∃ X,
        (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
        FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n))) ∧
    ∀ n, M.mem n M.omega → PowerScope M n k (M.app J n) ∧
      CompleteOn M k (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n k) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n) := by
  obtain ⟨A,J,mJ,base,step,loc⟩ := finite_measure_filters hU hk hω
  have si (p q : M.obj) : M.mem p (M.singleton q) ↔ p = q :=
    (M.laws.pair_spec _ _ _).trans (iff_of_eq (or_self _))
  have ind : ∀ n, M.mem n M.omega → ∀ ν, M.atPair J n ν →
      ∃ X, SupportStock M n k X ∧ PowerDecision M X ν := by
    refine M.induct (push J (M.env k)) (fun q => ∀ ν, M.atPair (q 1) (q 0) ν →
      ∃ X, SupportStock M (q 0) (q 2) X ∧ PowerDecision M X ν)
      (by unfold SupportStock SupportMap PowerDecision; sets16410) ?_ ?_
    · intro ν hν
      change M.atPair J M.empty ν at hν
      rw [←map_at mJ hν,base]
      obtain ⟨X,hX,_⟩ := (loc _ M.laws.infinity.1.1).2.2.2
      have x0 : X = M.singleton M.empty := by
        apply M.laws.ext
        intro z
        rw [hX,si]
        constructor
        · intro m
          exact M.laws.ext _ _ (fun a => ⟨fun ha => by
            obtain ⟨i,hi,_,_,_⟩ := m.1 _ ha
            exact (M.laws.empty_spec _ hi).elim,fun ha => (M.laws.empty_spec _ ha).elim⟩)
        · rintro rfl
          exact ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩
      subst X
      refine ⟨M.singleton M.empty,fun t => (hX t).trans supportMap_iff.symm,fun D sub => ?_⟩
      by_cases hd : M.mem M.empty D
      · exact .inl ((si _ _).mpr (M.laws.ext _ _ (fun a =>
          ⟨fun h => sub _ h,fun h => ((si _ _).mp h).symm ▸ hd⟩)))
      · exact .inr ⟨_,(si _ _).mpr rfl,fun a ha na => hd (((si _ _).mp ha) ▸ na)⟩
    · intro n hn ih ν hν
      change M.atPair J (M.succ n) ν at hν
      rw [←map_at mJ hν]
      obtain ⟨X,x,dec⟩ := ih _ (mJ.2 _ hn).2
      obtain ⟨Y,hY,spec⟩ := step _ hn
      exact ⟨Y,fun t => (hY t).trans supportMap_iff.symm,
        finite_successor_decision hU dec (fun t => (x t).trans supportMap_iff) (loc _ hn).1 hY spec⟩
  refine ⟨A,J,mJ,base,step,fun n hn => ?_⟩
  obtain ⟨scope,complete,inc,X,hX,filter⟩ := loc _ hn
  obtain ⟨Y,y,dec⟩ := ind _ hn _ (mJ.2 _ hn).2
  have eq : Y = X := M.laws.ext _ _ (fun t => (y t).trans (supportMap_iff.trans ((hX t).symm)))
  exact ⟨scope,complete,inc,X,hX,filter,eq ▸ dec⟩

end IU13B1.Large
