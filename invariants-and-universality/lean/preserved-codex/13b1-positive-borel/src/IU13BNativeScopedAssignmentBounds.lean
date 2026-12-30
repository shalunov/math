import IU13BNativeRule5Prefix

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- Drop the final ordinal from an actual upper assignment. The kept
values need only belong to Low. This builds a graph in the original
model, without assuming it belongs to Low or to its powerset. -/
theorem native_moving_dcp_assignment
    {Low Upper q g : V.obj}
    (incl : V.sub q V.omega) (gm : V.Map g V.omega Upper)
    (zero : V.mem V.empty Low) (zu : V.mem V.empty Upper)
    (kept : ∀ i, V.mem i q → V.mem (V.app g i) Low) :
    ∃ a, NativePaddedDcpPrefix V Low V.omega V.empty q g a ∧
      (∀ i, V.mem i q → V.app a i = V.app g i) ∧
      ∀ b, NativePaddedDcpPrefix V Low V.omega V.empty q g b → b = a := by
  obtain ⟨a,cut,prior⟩ := native_actual_padded_dcp_prefix incl gm zu
  have am : V.Map a V.omega Low := by
    refine ⟨cut.1.1,?_⟩
    intro i iw
    refine ⟨?_,(cut.1.2 _ iw).2⟩
    by_cases iq : V.mem i q
    · rw [prior _ iq]
      exact kept _ iq
    · rw [map_at cut.1 (cut.2.2 _ iw iq)]
      exact zero
  refine ⟨a,⟨am,cut.2⟩,prior,?_⟩
  intro b hb
  have agree (i : V.obj) (iw : V.mem i V.omega) : V.app b i = V.app a i := by
    by_cases iq : V.mem i q
    · obtain ⟨x,gx,bx⟩ := hb.2.1 _ iq
      rw [prior _ iq,map_at gm gx,map_at hb.1 bx]
    · exact (map_at hb.1 (hb.2.2 _ iw iq)).trans (map_at am (cut.2.2 _ iw iq)).symm
  apply V.laws.ext
  intro z
  constructor
  · intro zb
    obtain ⟨i,iw,rfl⟩ := hb.1.1 _ zb
    rw [agree _ iw]
    exact (am.2 _ iw).2
  · intro za
    obtain ⟨i,iw,rfl⟩ := am.1 _ za
    rw [← agree _ iw]
    exact (hb.1.2 _ iw).2

/-- The literal assignment belongs to the successor rank P(Low)
exactly when its retained ordered pairs belong to Low. -/
theorem native_padded_dcp_graph_rank_iff
    {Low Upper q g a : V.obj} (gm : V.Map g V.omega Upper)
    (cut : NativePaddedDcpPrefix V Low V.omega V.empty q g a)
    (pad : ∀ i, V.mem i V.omega → V.mem (V.ordered i V.empty) Low) :
    V.mem a (V.power Low) ↔
      ∀ i, V.mem i q → V.mem (V.ordered i (V.app g i)) Low := by
  rw [V.laws.power_spec]
  constructor
  · intro sub i iq
    obtain ⟨x,gx,ax⟩ := cut.2.1 _ iq
    rw [map_at gm gx]
    exact sub _ ax
  · intro edges z za
    obtain ⟨i,iw,rfl⟩ := cut.1.1 _ za
    by_cases iq : V.mem i q
    · obtain ⟨x,gx,ax⟩ := cut.2.1 _ iq
      rw [map_at cut.1 ax,← map_at gm gx]
      exact edges _ iq
    · rw [map_at cut.1 (cut.2.2 _ iw iq)]
      exact pad _ iw

/-- A graph containing an entry with value outside a transitive
rank cannot belong to its powerset. Apply this to the final β slot. -/
theorem native_external_graph_not_scoped
    {Low z n g : V.obj} (tr : V.isTrans Low) (out : ¬ V.mem z Low)
    (last : V.atPair g n z) : ¬ V.mem g (V.power Low) := by
  intro small
  have edge : V.mem (V.ordered n z) Low := (V.laws.power_spec _ _).mp small _ last
  have pair := tr _ edge (V.pair n z) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact out (tr _ pair _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))

/-- Even a retained value can be too high for its ordered pair.
Take X = V_ξ and z = ξ when β = ξ + 1. -/
theorem native_successor_slot_rank_obstruction
    {X z : V.obj} (tr : V.isTrans X) (inside : V.sub z X) (out : ¬ V.mem z X) (n : V.obj) :
    V.mem z (V.power X) ∧ ¬ V.mem (V.ordered n z) (V.power X) := by
  refine ⟨(V.laws.power_spec _ _).mpr inside,?_⟩
  intro bad
  have pair := (V.laws.power_spec _ _).mp bad (V.pair n z)
    ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact out (by
    have h : V.mem z (V.pair n z) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
    exact tr _ pair _ h)

end IU13B1.RankClock
