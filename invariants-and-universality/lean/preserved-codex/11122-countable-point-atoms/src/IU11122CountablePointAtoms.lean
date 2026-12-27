import IU11122PointTierUnion

set_option maxHeartbeats 8500000
set_option maxRecDepth 3200
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B n z q u : V.obj}

/-- Turn the internal sequence of subsets into a single binary relation
on omega times S. The characterization also excludes pairs off omega. -/
theorem point_tier_relation (map : V.Map F V.omega (V.power S)) :
    ∃ r, ∀ n z, V.atPair r n z ↔ V.mem n V.omega ∧ V.mem z (V.app F n) := by
  obtain ⟨D,prod⟩ := V.cartesian V.omega S
  obtain ⟨r,h⟩ := V.cut D (V.env F) (fun s =>
    ∃ i y T, s 0 = V.ordered i y ∧ V.atPair (s 1) i T ∧ V.mem y T) (by int16410)
  refine ⟨r,fun n z => (h (V.ordered n z)).trans ?_⟩
  constructor
  · rintro ⟨_,i,y,T,eq,it,mem⟩
    change V.ordered n z = V.ordered i y at eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    change V.atPair F n T at it
    exact ⟨(pair_domain map it).1,by rw [map_at map it]; exact mem⟩
  rintro ⟨mn,mem⟩
  have row := map.2 _ mn
  have sz := (V.laws.power_spec _ _).mp row.1 _ mem
  exact ⟨(prod _).mpr ⟨n,z,mn,sz,rfl⟩,n,z,_,rfl,row.2,mem⟩

/-- Every section restricted to the union is exactly its original
tier. The internal cover bound supplies one injection of B into omega. -/
theorem point_tier_countable (map : V.Map F V.omega (V.power S))
    (small : ∀ n, V.mem n V.omega → V.AtMost (V.app F n) n)
    (un : ∀ z, V.mem z B ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app F n)) :
    V.AtMost B V.omega := by
  obtain ⟨r,rel⟩ := point_tier_relation map
  apply cover_bound (r := r) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound V.omega)
  · intro z mz
    obtain ⟨n,mn,mem⟩ := (un z).mp mz
    exact ⟨n,mn,(rel n z).mpr ⟨mn,mem⟩⟩
  intro n mn C hc
  have eq : C = V.app F n := by
    apply V.laws.ext
    intro z
    refine (hc z).trans ?_
    exact ⟨fun h => ((rel n z).mp h.2).2,
      fun h => ⟨(un z).mpr ⟨n,mn,h⟩,(rel n z).mpr ⟨mn,h⟩⟩⟩
  rw [eq]
  exact ZFCModel.trans (small n mn) (sub_bound (V.omega_ord.1 _ mn))

/-- All points of nonzero singleton mass for one internal probability,
with a single internal sequence of bounded strict tiers and its union. -/
theorem countable_point_atoms (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) :
    ∃ F B, V.Map F V.omega (V.power S) ∧ V.app F V.empty = V.empty ∧
      (∀ m : N V, 0 < m → ∀ z, V.mem z (V.app F m.val) ↔
        V.mem z S ∧ V.mem (frac 1 m) (V.app η (V.singleton z))) ∧
      (∀ n, V.mem n V.omega → V.AtMost (V.app F n) n) ∧
      (∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty) ∧
      (∀ z, V.mem z B ↔ ∃ n, V.mem n V.omega ∧ V.mem z (V.app F n)) ∧
      V.AtMost B V.omega := by
  obtain ⟨F,map,init,read,small⟩ := point_tier_graph hs rc pr
  obtain ⟨B,un⟩ := point_tier_union map
  exact ⟨F,B,map,init,read,small,point_tier_union_iff hs rc pr init read un,un,
    point_tier_countable map small un⟩

end
end IU11122
