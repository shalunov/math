import IU13BRankClockRow

set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RankClock.Native
open IU16410 IU16410.ZFCModel IU13B1.RankClock IU13B1.Projection IU13B1.Towers

variable {M : ZFCModel.{0}} {s t n m g X slots other : M.obj}

theorem rising_at_injective (o : M.sub n M.omega) (r : Rising M s n X) :
    M.InjOn s n := by
  intro i j hi hj h
  rcases M.omega_ord.2.2 _ _ (o _ hi) (o _ hj) with eq|ij|ji
  · exact eq
  · have e := r.2 _ _ _ _ (r.1.2 _ hi).2 (r.1.2 _ hj).2 ij
    exact (not_self M _ (h ▸ e)).elim
  · have e := r.2 _ _ _ _ (r.1.2 _ hj).2 (r.1.2 _ hi).2 ji
    exact (not_self M _ (h ▸ e)).elim

/-- The exact internal inverse of a rank-clock layout on the already
scheduled slots. The initial (zero) row is deliberately not a match. -/
def SlotMap (M : ZFCModel.{0}) (s n g slots : M.obj) :=
  M.Map slots n (M.succ n) ∧
    ∀ k j, M.mem k n →
      (M.atPair slots k j ↔ M.mem M.empty j ∧ M.atPair s j (M.app g k))

/-- Recover a single model-coded inverse map from the original layout.
No matching of indexes, injective sorting map, or compatible graph is
assumed; uniqueness is forced by the original row's strict increase. -/
theorem actual_slot_map (n' : M.mem n M.omega) (gm : M.Map g M.omega X)
    (rs : Rising M s (M.succ n) X) (layout : Layout M M.empty s n g) :
    ∃ f, SlotMap M s n g f ∧ Change M s f g := by
  have sn := M.laws.infinity.1.2 _ n'
  have sr := rising_at_injective (M.omega_ord.1 _ sn) rs
  obtain ⟨_,r⟩ := M.relate n (M.succ n) (push s (push g (M.env M.empty)))
    (fun u => M.mem (u 4) (u 1) ∧ ∃ x, M.atPair (u 2) (u 1) x ∧ M.atPair (u 3) (u 0) x)
    (by int16410)
  change M.Rel _ _ _ (fun k j => M.mem M.empty j ∧ ∃ x, M.atPair s j x ∧ M.atPair g k x) at r
  obtain ⟨f,fm,fp⟩ := select r (fun k hk => by
    have kg := gm.2 _ (M.omega_ord.1 _ n' _ hk)
    obtain ⟨j,hj,e⟩ := (layout _).mpr ⟨k,hk,kg.2⟩
    exact ⟨j,(pair_domain rs.1 e).1,hj,_,e,kg.2⟩)
  have read (k : M.obj) (hk : M.mem k n) :
      M.mem M.empty (M.app f k) ∧ M.atPair s (M.app f k) (M.app g k) := by
    obtain ⟨pos,x,a,b⟩ := fp _ hk
    exact ⟨pos,map_at gm b ▸ a⟩
  have slots_exact (k j : M.obj) (hk : M.mem k n) :
      M.atPair f k j ↔ M.mem M.empty j ∧ M.atPair s j (M.app g k) := by
    constructor
    · intro q
      rw [←map_at fm q]
      exact read _ hk
    · rintro ⟨_,q⟩
      have jr := (pair_domain rs.1 q).1
      have fr := fm.2 _ hk
      have e : M.app f k = j := sr _ _ fr.1 jr
        ((map_at rs.1 (read _ hk).2).trans (map_at rs.1 q).symm)
      exact e ▸ fr.2
  exact ⟨f,⟨fm,slots_exact⟩,fun k j p => by
    have hk := (pair_domain fm p).1
    exact ⟨_,(slots_exact _ _ hk |>.mp p).2,(gm.2 _ (M.omega_ord.1 _ n' _ hk)).2⟩⟩

theorem SlotMap.value (h : SlotMap M s n g slots) (rs : Rising M s (M.succ n) X)
    {k : M.obj} (hk : M.mem k n) :
    M.app s (M.app slots k) = M.app g k :=
  map_at rs.1 ((h.2 _ _ hk).mp (h.1.2 _ hk).2).2

/-- A rank label read at any two stages selects exactly the same ambient
value. This does not assert two row indices are equal after reordering. -/
theorem SlotMap.recurrence (a : SlotMap M s n g slots) (b : SlotMap M t m g other)
    (hs : Rising M s (M.succ n) X) (ht : Rising M t (M.succ m) X)
    {k : M.obj} (hn : M.mem k n) (hm : M.mem k m) :
    M.app s (M.app slots k) = M.app t (M.app other k) :=
  (a.value hs hn).trans (b.value ht hm).symm

/-- If an actual row transport maps one chosen slot, it maps it to the
unique chosen slot at the later stage. No total row transport is postulated. -/
theorem SlotMap.transport_slot (sn : M.mem m M.omega)
    (a : SlotMap M s n g slots) (b : SlotMap M t m g other)
    (hs : Rising M s (M.succ n) X) (ht : Rising M t (M.succ m) X)
    {k j : M.obj} (hn : M.mem k n) (hm : M.mem k m)
    (hj : M.atPair t j (M.app s (M.app slots k))) :
    j = M.app other k := by
  have b' := b.1.2 _ hm
  exact rising_at_injective (M.omega_ord.1 _ (M.laws.infinity.1.2 _ sn)) ht
    _ _ (pair_domain ht.1 hj).1 b'.1 ((map_at ht.1 hj).trans (a.recurrence b hs ht hn hm))

end IU13B1.RankClock.Native
