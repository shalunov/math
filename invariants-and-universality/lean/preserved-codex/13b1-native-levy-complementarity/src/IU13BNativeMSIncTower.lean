import IU13BNativeMSIncreasing

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

def DefIncreasing (M : ZFCModel.{0}) (n U : M.obj) : Prop :=
  LargePred M U (fun t => ∀ i j, M.mem j n → M.mem i j →
    ∃ a b, M.atPair t i a ∧ M.atPair t j b ∧ M.mem a b)

theorem def_increasing_iff {k n U : M.obj}
    (scope : PowerScope M n k U) (no : M.isTrans n) :
    DefIncreasing M n U ↔ LargePred M U (IncreasingWord M n) := by
  constructor
  · rintro ⟨D,hD,p⟩
    refine ⟨D,hD,fun t ht i j hj hi => ?_⟩
    have m := scope _ _ hD ht
    obtain ⟨a,b,ta,tb,ab⟩ := p _ ht _ _ hj hi
    rw [map_at m ta,map_at m tb]
    exact ab
  · rintro ⟨D,hD,p⟩
    refine ⟨D,hD,fun t ht i j hj hi => ?_⟩
    have m := scope _ _ hD ht
    exact ⟨_,_,(m.2 _ (no _ hj _ hi)).2,(m.2 _ hj).2,p _ ht _ _ hj hi⟩

theorem finite_measure_increasing {k U : M.obj} (hU : Ultra M k U)
    (hk : M.Ordinal k) (hω : M.mem M.omega k) :
    ∃ A J, M.Map J M.omega A ∧
    M.app J M.empty = M.singleton (M.singleton M.empty) ∧
    (∀ n, M.mem n M.omega → ∃ X,
        (∀ t, M.mem t X ↔ M.Map t (M.succ n) k) ∧
        FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n))) ∧
    ∀ n, M.mem n M.omega → PowerScope M n k (M.app J n) ∧
      CompleteOn M k (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) := by
  obtain ⟨A,J,mJ,base,step,loc⟩ := finite_measure_all_complete hU
  have ind : ∀ n, M.mem n M.omega → ∀ ν, M.atPair J n ν → DefIncreasing M n ν := by
    refine M.induct (M.env J) (fun q => ∀ ν, M.atPair (q 1) (q 0) ν →
      DefIncreasing M (q 0) ν) (by unfold DefIncreasing LargePred; sets16410) ?_ ?_
    · intro ν hν
      change M.atPair J M.empty ν at hν
      have e := (map_at mJ hν).symm.trans base
      rw [e]
      exact ⟨M.singleton M.empty,
        (M.laws.pair_spec _ _ _).mpr (.inl rfl),
        fun _ _ _ j hj _ => (M.laws.empty_spec j hj).elim⟩
    · intro n hn ind ν hν
      change M.atPair J (M.succ n) ν at hν
      rw [←map_at mJ hν]
      have sn := M.laws.infinity.1.2 _ hn
      obtain ⟨X,hX,spec⟩ := step _ hn
      exact (def_increasing_iff (loc _ sn).1 (M.omega_ord.2.1 _ sn)).mpr
        (increasing_successor hU hk hn hω (loc _ hn).1 hX spec
          ((def_increasing_iff (loc _ hn).1 (M.omega_ord.2.1 _ hn)).mp (ind _ (mJ.2 _ hn).2)))
  exact ⟨A,J,mJ,base,step,fun n hn => ⟨(loc _ hn).1,(loc _ hn).2,
    (def_increasing_iff (loc _ hn).1 (M.omega_ord.2.1 _ hn)).mp (ind _ hn _ (mJ.2 _ hn).2)⟩⟩

end IU13B1.Large
