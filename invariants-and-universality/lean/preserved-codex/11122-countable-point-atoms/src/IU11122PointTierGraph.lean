import IU11122PointAtomTier

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B n z q u : V.obj}

/-- The guarded row formula has the zero and one objects as parameters.
Its positive branch uses the actual event and probability graph. -/
def PointTierRow (V : ZFCModel.{0}) (S c η zero one n T : V.obj) :=
  (n = zero → T = zero) ∧
  (n ≠ zero → ∃ q, q = V.ordered one n ∧
    ∀ z, V.mem z T ↔ V.mem z S ∧ ∃ a v, (∀ y, V.mem y a ↔ y = z) ∧
      V.mem a c ∧ V.atPair η a v ∧ V.mem q v)

theorem dPointTierRow (V : ZFCModel.{0}) (S c η nilIdx unitIdx n T : Nat) :
    V.D (fun s => PointTierRow V (s S) (s c) (s η) (s nilIdx) (s unitIdx) (s n) (s T)) := by
  unfold PointTierRow
  int16410

theorem point_tier_row_iff (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) (m : N V) (hm : 0 < m) :
    PointTierRow V S c η V.empty V.one m.val T ↔
      ∀ z, V.mem z T ↔ V.mem z S ∧ V.mem (frac 1 m) (V.app η (V.singleton z)) := by
  obtain ⟨_,map⟩ := pr.2.1
  have ne := N.pos.mp hm
  have check (z) (sz : V.mem z S) :
      (∃ a v, (∀ y, V.mem y a ↔ y = z) ∧ V.mem a c ∧ V.atPair η a v ∧
        V.mem (V.ordered V.one m.val) v) ↔ V.mem (frac 1 m) (V.app η (V.singleton z)) := by
    constructor
    · rintro ⟨a,v,one,_,av,mv⟩
      have eq : a = V.singleton z := V.laws.ext _ _ fun y =>
        (one y).trans (Forcing.singleton_iff V.laws z y).symm
      rw [← eq,map_at map av]
      exact mv
    intro mq
    have me := signed_singleton hs rc sz
    exact ⟨_,_,Forcing.singleton_iff V.laws z,me,(map.2 _ me).2,mq⟩
  constructor
  · intro row
    obtain ⟨_,rfl,h⟩ := row.2 ne
    exact fun z => (h z).trans (and_congr_right (check z))
  intro test
  exact ⟨fun e => (ne e).elim,fun _ => ⟨_,rfl,fun z =>
    (test z).trans (and_congr_right (check z)).symm⟩⟩

/-- Choose all strict tiers at once inside V. The bound is checked
after selection by comparing the selected set with the bounded tier. -/
theorem point_tier_graph (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) :
    ∃ F, V.Map F V.omega (V.power S) ∧ V.app F V.empty = V.empty ∧
      (∀ m : N V, 0 < m → ∀ z, V.mem z (V.app F m.val) ↔
        V.mem z S ∧ V.mem (frac 1 m) (V.app η (V.singleton z))) ∧
      ∀ n, V.mem n V.omega → V.AtMost (V.app F n) n := by
  obtain ⟨R,rel⟩ := V.relate V.omega (V.power S)
    (push S (push c (push η (push V.empty (V.env V.one)))))
    (fun s => PointTierRow V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (dPointTierRow V 5 6 7 8 9 0 1)
  change V.Rel V.omega (V.power S) R (PointTierRow V S c η V.empty V.one) at rel
  obtain ⟨F,map,row⟩ := select rel (by
    intro n mn
    by_cases h : n = V.empty
    · subst n
      exact ⟨V.empty,(V.laws.power_spec _ _).mpr (fun z hz => (V.laws.empty_spec z hz).elim),
        fun _ => rfl,fun ne => (ne rfl).elim⟩
    let m : N V := ⟨n,mn⟩
    obtain ⟨T,test⟩ := point_mass_set hs rc pr (frac 1 m)
    exact ⟨T,(V.laws.power_spec _ _).mpr (fun z hz => ((test z).mp hz).1),
      (point_tier_row_iff hs rc pr m (N.pos.mpr h)).mpr test⟩)
  have init := (row _ V.laws.infinity.1.1).1 rfl
  have read (m : N V) (hm : 0 < m) :=
    (point_tier_row_iff hs rc pr m hm).mp (row _ m.num)
  refine ⟨F,map,init,read,?_⟩
  intro n mn
  by_cases h : n = V.empty
  · rw [h,init]
    exact V.refl_bound _
  let m : N V := ⟨n,mn⟩
  have hm : 0 < m := N.pos.mpr h
  obtain ⟨T,test,small⟩ := point_atom_tier_bound hs rc pr m hm
  have eq : V.app F n = T := V.laws.ext _ _ fun z => (read m hm z).trans (test z).symm
  rw [eq]
  exact small

end
end IU11122
