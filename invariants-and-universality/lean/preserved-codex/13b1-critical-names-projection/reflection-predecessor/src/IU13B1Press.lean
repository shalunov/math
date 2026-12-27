import IU13B1Diagonal

/-! Fodor's lemma for internal stationary subsets of ω₂. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}

def clubAt (M : ZFCModel.{u}) (κ C : M.obj) : Prop :=
  M.sub C κ ∧ (∀ x, M.mem x κ → ∃ y, M.mem y C ∧ M.mem x y) ∧
  ∀ a, M.mem a κ → accum M C a → M.mem a C

theorem club_iff {C : M.obj} : clubAt M M.omegaTwo C ↔ Club M C :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun c => ⟨c.sub,c.unb,c.closed⟩⟩

theorem press_down (h : Stationary M S) (m : M.Map f S M.omegaTwo)
    (reg : ∀ a, M.mem a S → M.mem (M.app f a) a) :
    ∃ i T, M.mem i M.omegaTwo ∧ Stationary M T ∧
      ∀ a, M.mem a T ↔ M.mem a S ∧ M.app f a = i := by
  apply Classical.byContradiction
  intro no
  obtain ⟨R,r⟩ := M.relate M.omegaTwo (M.power M.omegaTwo)
    (push M.omegaTwo (push S (M.env f)))
    (fun s => clubAt M (s 2) (s 1) ∧
      ∀ a, M.mem a (s 3) → M.atPair (s 4) a (s 0) → ¬ M.mem a (s 1))
    (by unfold clubAt accum; int16410)
  change M.Rel M.omegaTwo (M.power M.omegaTwo) R
    (fun i C => clubAt M M.omegaTwo C ∧
      ∀ a, M.mem a S → M.atPair f a i → ¬ M.mem a C) at r
  have chooseClub (i) (hi : M.mem i M.omegaTwo) :
      ∃ C, M.mem C (M.power M.omegaTwo) ∧ clubAt M M.omegaTwo C ∧
        ∀ a, M.mem a S → M.atPair f a i → ¬ M.mem a C := by
    obtain ⟨T,t⟩ := M.cut S (push f (M.env i))
      (fun s => M.atPair (s 1) (s 0) (s 2)) (by int16410)
    change ∀ a, M.mem a T ↔ M.mem a S ∧ M.atPair f a i at t
    have spec (a) : M.mem a T ↔ M.mem a S ∧ M.app f a = i := by
      rw [t]
      exact ⟨fun w => ⟨w.1,map_at m w.2⟩,fun w => ⟨w.1,w.2 ▸ (m.2 _ w.1).2⟩⟩
    apply Classical.byContradiction
    intro none
    refine no ⟨i,T,hi,⟨fun _ u => h.1 _ ((t _).mp u).1,?_⟩,spec⟩
    intro C hc
    apply Classical.byContradiction
    intro empty
    exact none ⟨C,(M.laws.power_spec _ _).mpr hc.sub,club_iff.mpr hc,
      fun a ha e k => empty ⟨a,(t _).mpr ⟨ha,e⟩,k⟩⟩
  obtain ⟨F,mF,v⟩ := select r chooseClub
  obtain ⟨X,c,x⟩ := diagonal mF (fun i hi => club_iff.mp (v i hi).1)
  obtain ⟨a,ha,t⟩ := h.2 _ c
  exact (v _ (m.2 _ ha).1).2 _ ha (m.2 _ ha).2 (x _ t _ (reg a ha))

theorem tail_club (hx : M.mem x M.omegaTwo) :
    ∃ C, Club M C ∧ ∀ a, M.mem a C → M.mem x a := by
  obtain ⟨C,h⟩ := M.cut M.omegaTwo (M.env x) (fun s => M.mem (s 1) (s 0)) (by int16410)
  change ∀ y, M.mem y C ↔ M.mem y M.omegaTwo ∧ M.mem x y at h
  refine ⟨C,⟨fun _ k => ((h _).mp k).1,?_,?_⟩,fun _ k => ((h _).mp k).2⟩
  · intro z hz
    obtain ⟨w,hw,p,q⟩ := reach hx hz
    exact ⟨w,(h _).mpr ⟨hw,p⟩,q⟩
  · intro a ha l
    obtain ⟨z,hz⟩ := l.1
    obtain ⟨y,hy,ya,_⟩ := l.2 z hz
    exact (h _).mpr ⟨ha,(ord_mem M.laws.omegaTwo_spec.1.1 ha).1 _ ya _ ((h _).mp hy).2⟩

theorem Stationary.large (h : Stationary M S) : unbounded M S := by
  intro x hx
  obtain ⟨C,c,t⟩ := tail_club hx
  obtain ⟨a,p,q⟩ := h.2 _ c
  exact ⟨a,p,t _ q⟩

end IU13B1.Reflection
