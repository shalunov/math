import IU13BNativePayloadRankGuard

namespace IU13B1.RankClock
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {f : M.obj}

/-- The play cannot stop writing: a tail of passes would have an actual
    internal set of clock values, whose foundation-minimal member
    has a strictly smaller next debt in the same set. -/
theorem native_clock_no_stops {e : M.obj} (fm : M.Map f M.omega M.omega)
    (drop : ∀ i, M.mem i M.omega → ¬ M.mem i e →
      M.mem (M.app f (M.succ i)) (M.app f i)) :
    ¬ (∃ n, M.mem n M.omega ∧ ∀ j, M.mem j e → ¬ M.mem n j) := by
  rintro ⟨n,hn,stop⟩
  obtain ⟨B,hB⟩ := M.cut M.omega (push n (push M.omega (M.env f)))
    (fun s => ∃ i, M.mem i (s 2) ∧ M.mem (s 1) i ∧ M.atPair (s 3) i (s 0))
    (by int16410)
  change ∀ y, M.mem y B ↔ M.mem y M.omega ∧
    ∃ i, M.mem i M.omega ∧ M.mem n i ∧ M.atPair f i y at hB
  have value (i : M.obj) (hi : M.mem i M.omega) (ni : M.mem n i) :
      M.mem (M.app f i) B :=
    (hB _).mpr ⟨(fm.2 _ hi).1, i, hi, ni, (fm.2 _ hi).2⟩
  have hs := M.laws.infinity.1.2 _ hn
  have ns : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨y,hy,hmin⟩ := M.laws.foundation B (nonempty_set (value _ hs ns))
  obtain ⟨_,i,hi,ni,iy⟩ := (hB _).mp hy
  have hi' := M.laws.infinity.1.2 _ hi
  have ni' : M.mem n (M.succ i) := (M.mem_succ _ _).mpr (.inl ni)
  have ne : ¬ M.mem i e := fun h => stop _ h ni
  exact hmin _ ((map_at fm iy) ▸ drop _ hi ne) (value _ hi' ni')

end IU13B1.RankClock
