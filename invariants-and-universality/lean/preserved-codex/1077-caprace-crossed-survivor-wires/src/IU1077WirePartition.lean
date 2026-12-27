import IU1077WireReach
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

/-- A wire consists of the entire crossed class of the named initial side. -/
def survivorWire (s : D.Survivor) (b : Bool) : Set (D.Occ × Bool) :=
  {p | Relation.EqvGen D.Crossed (D.site s.val,b) p}

theorem survivorWire_iff (s : D.Survivor) (b : Bool) (p : D.Occ × Bool) :
    p ∈ D.survivorWire s b ↔ ∃ h : p.1 ∈ D.routeOcc s, D.wireBit s p h = b := by
  change Relation.EqvGen D.Crossed (D.site s.val,b) p ↔ _
  rw [D.wire_reach_iff s _ _ (D.route_start s),(D.wire_ends_bit s b).1]
  exact exists_congr fun _ => eq_comm

theorem wire_partition (s : D.Survivor) :
    (D.survivorWire s false).Nonempty ∧ (D.survivorWire s true).Nonempty ∧
    Disjoint (D.survivorWire s false) (D.survivorWire s true) ∧
    D.survivorWire s false ∪ D.survivorWire s true =
      {p : D.Occ × Bool | p.1 ∈ D.rawBankComponent (D.site s.val)} := by
  refine ⟨⟨_,Relation.EqvGen.refl _⟩,⟨_,Relation.EqvGen.refl _⟩,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro p h₀ h₁
    obtain ⟨_,e⟩ := (D.survivorWire_iff s false p).mp h₀
    obtain ⟨_,f₁⟩ := (D.survivorWire_iff s true p).mp h₁
    exact Bool.false_ne_true (e.symm.trans f₁)
  rw [D.wire_component]
  apply Set.ext
  intro p
  rw [Set.mem_union,D.survivorWire_iff,D.survivorWire_iff]
  change _ ↔ p.1 ∈ D.routeOcc s
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  intro hp
  cases e : D.wireBit s p hp with
  | false => exact .inl ⟨hp,e⟩
  | true => exact .inr ⟨hp,e⟩

theorem wire_slice (s : D.Survivor) (b : Bool) {i : D.Occ} (hi : i ∈ D.routeOcc s) :
    ∃! c : Bool, (i,c) ∈ D.survivorWire s b := by
  let c := xor (wireParity (D.wirePos s i hi).val) b
  have mem : (i,c) ∈ D.survivorWire s b := by
    refine (D.survivorWire_iff _ _ _).mpr ⟨hi,?_⟩
    change xor (wireParity (D.wirePos s i hi).val) (xor (wireParity (D.wirePos s i hi).val) b) = b
    cases wireParity (D.wirePos s i hi).val <;> cases b <;> rfl
  refine ⟨c,mem,fun d hd => (D.wire_same_site s hi d c).mp ?_⟩
  exact .trans _ _ _ (.symm _ _ hd) mem

theorem wire_endpoint_iff (s : D.Survivor) (b c : Bool) :
    Relation.EqvGen D.Crossed (D.site s.val,b) (D.site (D.pair s.val),c) ↔ c = !b := by
  constructor
  · intro h
    have e := D.wire_invariant s h (D.route_start s) (D.route_finish s)
    rw [(D.wire_ends_bit s b).1,(D.wire_ends_bit s c).2] at e
    rw [e,Bool.not_not]
  intro h
  apply D.wire_complete s (D.route_start s) (D.route_finish s)
  rw [(D.wire_ends_bit s b).1,(D.wire_ends_bit s c).2,h,Bool.not_not]

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern
