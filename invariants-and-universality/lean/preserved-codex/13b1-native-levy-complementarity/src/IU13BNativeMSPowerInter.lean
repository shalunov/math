import IU13BNativeMSGroundSupport

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M : ZFCModel.{0}}

theorem power_measure_inter {k U A B : M.obj} (hk : M.Ordinal k) (hω : M.mem M.omega k)
    (complete : CompleteOn M k U) (aU : M.mem A U) (bU : M.mem B U) :
    ∃ Z, M.mem Z U ∧ M.sub Z A ∧ M.sub Z B := by
  let one := M.succ M.empty
  let two := M.succ one
  have oω : M.mem one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  have tω : M.mem two M.omega := M.laws.infinity.1.2 _ oω
  have z1 : M.mem M.empty one := (M.mem_succ _ _).mpr (.inr rfl)
  have z2 : M.mem M.empty two := (M.mem_succ _ _).mpr (.inl z1)
  have o2 : M.mem one two := (M.mem_succ _ _).mpr (.inr rfl)
  have ne : one ≠ M.empty := fun e => M.laws.empty_spec _ (e ▸ z1)
  obtain ⟨F,f⟩ := M.relate two U (push M.empty (push one (push A (M.env B))))
    (fun q => (q 0 = q 2 ∧ q 1 = q 4) ∨ (q 0 = q 3 ∧ q 1 = q 5)) (by sets16410)
  change M.Rel two U F (fun i x => (i = M.empty ∧ x = A) ∨ (i = one ∧ x = B)) at f
  obtain ⟨fm,read⟩ := f.map (by
    intro i hi
    rcases (M.mem_succ _ _).mp hi with h | rfl
    · rcases (M.mem_succ _ _).mp h with h | rfl
      · exact (M.laws.empty_spec _ h).elim
      · refine ⟨A,aU,.inl ⟨rfl,rfl⟩,fun y _ e => ?_⟩
        exact e.elim And.right (fun e => (ne e.1.symm).elim)
    · refine ⟨B,bU,.inr ⟨rfl,rfl⟩,fun y _ e => ?_⟩
      exact e.elim (fun e => (ne e.1).elim) And.right)
  obtain ⟨Z,hZ,sub⟩ := complete _ _ (hk.1 _ hω _ tω) fm
  have ea : M.app F M.empty = A :=
    (read _ z2).elim And.right (fun e => (ne e.1.symm).elim)
  have eb : M.app F one = B :=
    (read _ o2).elim (fun e => (ne e.1).elim) And.right
  exact ⟨Z,hZ,ea ▸ sub _ z2,eb ▸ sub _ o2⟩

end IU13B1.Large
