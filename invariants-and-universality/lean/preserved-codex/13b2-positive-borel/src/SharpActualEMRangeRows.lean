import SharpActualEMSilverTrials
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The first n slots take values in K. The next two name the height
and mark, and all remaining slots repeat the mark. -/
def sharpEMRangeRow (V : ZFCModel.{0}) (K i A n a : V.obj) : Prop :=
  (∀ h, V.mem h n → V.mem (V.app a h) K) ∧ V.app a n = i ∧
  V.app a (V.succ n) = A ∧ ∀ h, V.mem h V.omega → ¬ V.mem h (V.succ n) → V.app a h = A

variable {V : ZFCModel.{0}} {K U i A n a b y : V.obj}

private theorem rangeShift {h : V.obj} (hw : V.mem h V.omega) (nw : V.mem n V.omega) :
    V.mem (V.succ h) (V.succ n) ↔ V.mem h n := by
  have oh := ord_mem V.omega_ord hw
  have on' := ord_mem V.omega_ord nw
  have hs : V.mem h (V.succ h) := (V.mem_succ _ _).mpr (.inr rfl)
  rw [V.mem_succ]
  constructor
  · exact fun e => e.elim (fun sn => on'.1 _ sn _ hs) (fun eq => eq ▸ hs)
  · intro hn
    rcases sharp_actual_em_receiver_compare (sharp_em_succ_ordinal oh) on' with e|sn|ns
    · exact .inr e
    · exact .inl sn
    · rcases (V.mem_succ _ _).mp ns with nh|e
      · exact (IU16410.not_self V _ (on'.1 _ hn _ nh)).elim
      · exact (IU16410.not_self V _ (e ▸ hn)).elim

private theorem rangeZero (nw : V.mem n V.omega) : V.mem V.empty (V.succ n) := by
  rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 nw with eq|zn|nz
  · exact (V.mem_succ _ _).mpr (.inr eq)
  · exact (V.mem_succ _ _).mpr (.inl zn)
  · exact (V.laws.empty_spec _ nz).elim

/-- Pushing adds exactly one free coordinate, also at a nonstandard length. -/
theorem sharp_actual_em_range_push (nw : V.mem n V.omega)
    (am : V.Map a V.omega U) (bm : V.Map b V.omega U) (push : sharpAssignmentPush V a b y) :
    sharpEMRangeRow V K i A (V.succ n) b ↔ V.mem y K ∧ sharpEMRangeRow V K i A n a := by
  have sw := V.laws.infinity.1.2 _ nw
  have head := map_at bm push.1
  have shift (h) (hw : V.mem h V.omega) : V.app b (V.succ h) = V.app a h :=
    map_at bm (push.2 _ _ _ hw rfl (am.2 _ hw).2)
  constructor
  · rintro ⟨free,atI,atA,pad⟩
    refine ⟨head ▸ free _ (rangeZero nw),?_,(shift _ nw).symm.trans atI,
      (shift _ sw).symm.trans atA,?_⟩
    · intro h hn
      have hw := V.omega_ord.1 _ nw _ hn
      exact shift h hw ▸ free _ ((rangeShift hw nw).mpr hn)
    · intro h hw nh
      exact (shift h hw).symm.trans
        (pad _ (V.laws.infinity.1.2 _ hw) (fun e => nh ((rangeShift hw sw).mp e)))
  · rintro ⟨yk,free,atI,atA,pad⟩
    refine ⟨?_,(shift _ nw).trans atI,(shift _ sw).trans atA,?_⟩
    · intro h hn
      rcases V.pred h (V.omega_ord.1 _ sw _ hn) with rfl|⟨l,lw,rfl⟩
      · exact head.symm ▸ yk
      · exact (shift _ lw).symm ▸ free _ ((rangeShift lw nw).mp hn)
    · intro h hw nh
      rcases V.pred h hw with rfl|⟨l,lw,rfl⟩
      · exact (nh (rangeZero sw)).elim
      · exact (shift l lw).trans (pad _ lw (fun e => nh ((rangeShift lw sw).mpr e)))

/-- Form the entire assignment by internal selection on omega. -/
theorem sharp_actual_em_range_pad (nw : V.mem n V.omega)
    (am : V.Map a V.omega K) (ku : V.sub K U) (iu : V.mem i U) (au : V.mem A U) :
    ∃ b, V.Map b V.omega U ∧ sharpEMRangeRow V K i A n b ∧
      ∀ h, V.mem h n → V.app a h = V.app b h := by
  obtain ⟨R,rel⟩ := V.relate V.omega U (push n (push a (push i (V.env A))))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (s 0 = s 2 → s 1 = s 4) ∧ (¬ V.mem (s 0) (s 2) → ¬ s 0 = s 2 → s 1 = s 5))
    (by int16410)
  change V.Rel V.omega U R (fun h x => (V.mem h n → V.atPair a h x) ∧
    (h = n → x = i) ∧ (¬ V.mem h n → h ≠ n → x = A)) at rel
  obtain ⟨b,bm,read⟩ := select rel (fun h hw => by
    by_cases hn : V.mem h n
    · exact ⟨_,ku _ (am.2 _ hw).1,fun _ => (am.2 _ hw).2,
        fun e => (IU16410.not_self V _ (e ▸ hn)).elim,fun no => (no hn).elim⟩
    by_cases e : h = n
    · exact ⟨i,iu,fun yes => (hn yes).elim,fun _ => rfl,fun _ no => (no e).elim⟩
    · exact ⟨A,au,fun yes => (hn yes).elim,fun yes => (e yes).elim,fun _ _ => rfl⟩)
  have same (h) (hn : V.mem h n) : V.app a h = V.app b h :=
    map_at am ((read _ (V.omega_ord.1 _ nw _ hn)).1 hn)
  have pad (h) (hw : V.mem h V.omega) (out : ¬ V.mem h (V.succ n)) : V.app b h = A :=
    (read _ hw).2.2 (fun e => out ((V.mem_succ _ _).mpr (.inl e)))
      (fun e => out ((V.mem_succ _ _).mpr (.inr e)))
  exact ⟨b,bm,⟨fun h hn => same h hn ▸ (am.2 _ (V.omega_ord.1 _ nw _ hn)).1,
    (read _ nw).2.1 rfl,pad _ (V.laws.infinity.1.2 _ nw) (IU16410.not_self V _),pad⟩,same⟩

end IU13B2.Dyadic.InternalTree.Loom
