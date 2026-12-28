import IU13BNativeMSLargeSetOrder

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DefHomogeneousWord (M : ZFCModel.{0}) (k n H D : M.obj) :=
  ∀ t, SupportMap M t n k →
    (∀ i j a b, M.mem j n → M.mem i j → M.atPair t i a → M.atPair t j b → M.mem a b) →
    (∀ i a, M.mem i n → M.atPair t i a → M.mem a H) → M.mem t D

theorem def_homogeneous_word_iff {k n H D : M.obj} (nw : M.mem n M.omega) :
    DefHomogeneousWord M k n H D ↔
      ∀ t, M.Map t n k → IncreasingWord M n t → WordConcentrated M n H t → M.mem t D := by
  constructor
  · intro h t tm ti tc
    refine h _ (supportMap_iff.mpr tm) ?_ ?_
    · intro i j a b jn ij ta tb
      rw [←map_at tm ta,←map_at tm tb]
      exact ti _ _ jn ij
    · exact fun i a ni ta => map_at tm ta ▸ tc _ ni
  · intro h t tS ti tc
    have tm := supportMap_iff.mp tS
    refine h _ tm ?_ ?_
    · exact fun i j jn ij => ti _ _ _ _ jn ij
        (tm.2 _ (M.omega_ord.2.1 _ nw _ jn _ ij)).2 (tm.2 _ jn).2
    · exact fun i ni => tc _ _ ni (tm.2 _ ni).2

theorem simultaneous_word_ramsey {k U J L W Z : M.obj}
    (hU : Ultra M k U) (hω : M.mem M.omega k)
    (lm : M.Map L M.omega M.omega) (wm : M.Map W M.omega Z)
    (ramsey : ∀ n, M.mem n M.omega → WordRamsey M k U n (M.app J n))
    (p : ∀ i, M.mem i M.omega → M.mem (M.app W i) (M.app J (M.app L i))) :
    ∃ H, M.mem H U ∧ ∀ i, M.mem i M.omega →
     ∀ t, M.Map t (M.app L i) k → IncreasingWord M (M.app L i) t →
       WordConcentrated M (M.app L i) H t → M.mem t (M.app W i) := by
  obtain ⟨R,r⟩ := M.relate M.omega U (push k (push L (M.env W)))
    (fun s => ∃ n D, M.atPair (s 3) (s 0) n ∧ M.atPair (s 4) (s 0) D ∧
      DefHomogeneousWord M (s 2) n (s 1) D)
    (by unfold DefHomogeneousWord SupportMap; sets16410)
  change M.Rel M.omega U R (fun i H => ∃ n D, M.atPair L i n ∧ M.atPair W i D ∧
    DefHomogeneousWord M k n H D) at r
  obtain ⟨B,bm,pB⟩ := select r (by
    intro i iw
    have li := lm.2 _ iw
    obtain ⟨H,hH,ram⟩ := ramsey _ li.1 _ (p _ iw)
    exact ⟨H,hH,_,_,li.2,(wm.2 _ iw).2,(def_homogeneous_word_iff li.1).mpr ram⟩)
  obtain ⟨H,hH,sub⟩ := hU.complete M.omega B hω bm
  refine ⟨H,hH,fun i iw t tm ti th => ?_⟩
  obtain ⟨n,D,ln,wD,hd⟩ := pB _ iw
  rw [←map_at lm ln,←map_at wm wD] at hd
  exact (def_homogeneous_word_iff (lm.2 _ iw).1).mp hd _ tm ti (fun j ji =>
    sub _ iw _ (th _ ji))

end IU13B1.Large
