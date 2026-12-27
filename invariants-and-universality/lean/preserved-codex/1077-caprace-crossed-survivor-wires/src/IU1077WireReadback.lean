import IU1077WireSites
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem wire_saturation (s : D.Survivor) :
    D.Follows (D.site s.val) (D.routeWord s) (D.site (D.pair s.val)) ∧
    (D.routeWord s).length = 2 * D.bankHops s.val + 1 ∧
    (D.routeOcc s).Nodup ∧
    D.rawBankComponent (D.site s.val) = {i | i ∈ D.routeOcc s} ∧
    (∀ i j : D.Occ, D.RawBank i j → (i ∈ D.routeOcc s ↔ j ∈ D.routeOcc s)) ∧
    (∀ k : ℕ, ∀ hk : k < (D.routeWord s).length,
      D.Stroke (wireHue k) (D.wireAt s k hk.le) (D.wireAt s (k+1) hk)) ∧
    (∀ k : ℕ, ∀ hk : k ≤ (D.routeWord s).length, ∀ c : Hue, ∀ j : D.Occ,
      D.Stroke c (D.wireAt s k hk) j ↔
        (∃ h : k < (D.routeWord s).length, c = wireHue k ∧ j = D.wireAt s (k+1) h) ∨
        (∃ p : ℕ, ∃ h : p < (D.routeWord s).length,
          k = p+1 ∧ c = wireHue p ∧ j = D.wireAt s p h.le)) ∧
    (∀ i j : D.Occ, ∀ hi : i ∈ D.routeOcc s, ∀ hj : j ∈ D.routeOcc s,
      D.RawBank i j ↔ (D.wirePos s j hj).val = (D.wirePos s i hi).val + 1 ∨
        (D.wirePos s i hi).val = (D.wirePos s j hj).val + 1) :=
  ⟨(D.route_spec s).1,D.wire_odd s,(D.route_spec s).2.2.1,D.wire_component s,
    fun _ _ => D.wire_saturated s,D.wire_stroke s,D.wire_neighbors s,
    fun _ _ => D.wire_rawBank_iff s⟩

/-- Every endpoint over the survivor component belongs to exactly
one of the two nonempty classes. The invariant is index parity XOR side. -/
theorem survivor_wires (s : D.Survivor) :
    (∀ p q : D.Occ × Bool, ∀ hp : p.1 ∈ D.routeOcc s,
      Relation.EqvGen D.Crossed p q ↔
      ∃ hq : q.1 ∈ D.routeOcc s, D.wireBit s p hp = D.wireBit s q hq) ∧
    (∀ b : Bool, ∀ i ∈ D.routeOcc s, ∃! c : Bool, (i,c) ∈ D.survivorWire s b) ∧
    (∀ i ∈ D.routeOcc s, ¬ Relation.EqvGen D.Crossed (i,false) (i,true)) ∧
    (D.survivorWire s false).Nonempty ∧ (D.survivorWire s true).Nonempty ∧
    Disjoint (D.survivorWire s false) (D.survivorWire s true) ∧
    D.survivorWire s false ∪ D.survivorWire s true =
      {p : D.Occ × Bool | p.1 ∈ D.rawBankComponent (D.site s.val)} :=
  ⟨D.wire_reach_iff s,fun b _ => D.wire_slice s b,
    fun _ h e => Bool.false_ne_true ((D.wire_same_site s h _ _).mp e),D.wire_partition s⟩

/-- Both crossed directions, with no orientation restriction on a. -/
theorem crossed_sites :
    (∀ a d : D.Address, ∀ b c : Bool,
      Relation.EqvGen D.Crossed (D.site a,b) (D.site d,c) ↔
        (d = a ∧ c = b) ∨ (d = D.pair a ∧ c = !b)) ∧
    (∀ a : D.Address,
      Relation.EqvGen D.Crossed (D.site a,false) (D.site (D.pair a),true) ∧
      Relation.EqvGen D.Crossed (D.site a,true) (D.site (D.pair a),false) ∧
      ¬ Relation.EqvGen D.Crossed (D.site a,false) (D.site a,true)) ∧
    (∀ s : D.Survivor, (D.routeWord s).length = 1 →
      D.routeOcc s = [D.site s.val,D.site (D.pair s.val)] ∧
      ∀ i ∈ D.routeOcc s, D.FreeOcc i) :=
  ⟨D.wire_address_iff,D.wire_before_after,fun s h =>
    ⟨(D.wire_direct s h).2.1,(D.wire_direct s h).2.2.1⟩⟩

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
