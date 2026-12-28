import SharpCrossTruthBisim
import SharpOldPaddedRanks
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- The original check map transports an actual closed truth table.
Its arrows are literal old pairs and hence admit no new endpoints. -/
theorem sharp_original_truth_table (M : Presentation O) (g : Generic O G)
    {D A L R Q H S : V.obj}
    (truth : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p) :
    let E := extension M g
    let j := check M g
    ∀ p, E.mem p (j S) ↔
      E.mem p (j D) ∧ sharpTruthStep E (j A) (j L) (j R) (j Q) (j H) (j S) p := by
  intro E j
  have up (X p : V.obj) : E.mem (j p) (j X) ↔ V.mem p X := sharp_ground_membership M g _ _
  have ed (X p q : V.obj) : E.atPair (j X) (j p) (j q) ↔ V.atPair X p q := old_edge M g _ _ _
  have edge (X p : V.obj) (x : E.obj) (h : E.atPair (j X) (j p) x) :
      ∃ q, V.atPair X p q ∧ j q = x := by
    obtain ⟨b,hb,e⟩ := ((extension_spec M g).1 _ _).mp h
    -- An arbitrary old object need not be a pair, but each member of
    -- its displayed pair image is old, including the set containing x.
    change j b = E.ordered (j p) x at e
    have sep : E.mem (E.pair (j p) x) (j b) := by
      rw [e]
      exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
    obtain ⟨d,hd,de⟩ := ((extension_spec M g).1 _ _).mp sep
    change j d = E.pair (j p) x at de
    have xm : E.mem x (j d) := by
      rw [de]
      exact (E.laws.pair_spec _ _ _).mpr (.inr rfl)
    obtain ⟨y,_,rfl⟩ := ((extension_spec M g).1 _ _).mp xm
    exact ⟨y,(ed _ _ _).mp h,rfl⟩
  have read (p : V.obj) :
      sharpTruthStep E (j A) (j L) (j R) (j Q) (j H) (j S) (j p) ↔
        sharpTruthStep V A L R Q H S p := by
    unfold sharpTruthStep
    apply or_congr (up A p)
    apply or_congr
    · constructor
      · rintro ⟨x,y,l,r,yes⟩
        obtain ⟨a,ea,rfl⟩ := edge L p x l
        obtain ⟨b,eb,rfl⟩ := edge R p y r
        exact ⟨a,b,ea,eb,fun h => (up _ _).mp (yes ((up _ _).mpr h))⟩
      · rintro ⟨a,b,l,r,yes⟩
        exact ⟨j a,j b,(ed _ _ _).mpr l,(ed _ _ _).mpr r,
          fun h => (up _ _).mpr (yes ((up _ _).mp h))⟩
    · apply and_congr (up Q p)
      constructor
      · intro h x hx
        exact (up _ _).mp (h (j x) ((ed _ _ _).mpr hx))
      · intro h x hx
        obtain ⟨a,ha,rfl⟩ := edge H p x hx
        exact (up _ _).mpr (h a ha)
  intro p
  constructor
  · intro hp
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
    obtain ⟨hd,ht⟩ := (truth x).mp hx
    exact ⟨(up _ _).mpr hd,(read _).mpr ht⟩
  · rintro ⟨hp,ht⟩
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
    exact (up _ _).mpr ((truth x).mpr ⟨hx,(read _).mp ht⟩)

end IU13B2.Dyadic.InternalTree.Loom
