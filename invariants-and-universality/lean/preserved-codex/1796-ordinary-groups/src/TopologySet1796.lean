import OpenPredicate1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

/-- Restrict entries of one name by a test whose actual reading is
invariant under extensional equality. No separation scheme is assumed. -/
theorem cut_iff (l : Linked H m) {x : W.{u}} (hx : Own M x) (p : W.{u} → C.{u})
    (Q : SetObj.{u} → Prop) (f : ∀ v, Own M v → (G.holds (p v) ↔ Q (read H v)))
    (c : ∀ v w, PSet.Equiv v w → (Q v ↔ Q w)) (z : SetObj.{u}) :
    z ∈ read H (Internal.cut x p) ↔ z ∈ read H x ∧ Q z := by
  rw [read,read,eval_mem,eval_mem]
  constructor
  · rintro ⟨i,hi,a,e⟩
    have h : G.holds (x.weight i ⊓ p (x.item i)) := (l.proj _).mpr a
    obtain ⟨w,t⟩ := G.inf.mp h
    exact ⟨⟨i,hi,(l.proj _).mp w,e⟩,(c _ _ e).mpr ((f _ (l.cl.item _ hx _ hi)).mp t)⟩
  · rintro ⟨⟨i,hi,w,e⟩,q⟩
    have t := (f _ (l.cl.item _ hx _ hi)).mpr ((c _ _ e).mp q)
    exact ⟨i,hi,(l.proj _).mp (G.meet ((l.proj _).mpr w) t),e⟩

theorem read_power (l : Linked H m) {x : W.{u}} (hx : Own M x) (z : SetObj.{u}) :
    z ∈ read H (Internal.powers x) ↔ z ∈ extension H ∧ z ⊆ read H x := by
  have e := inside l (m.laws.pow _ hx).1
  exact ⟨fun h => ⟨l.down e h,(l.subsets hx z (l.down e h)).mp h⟩,
    fun h => (l.subsets hx z h.1).mpr h.2⟩

abbrev opens (H : FilterOn M Cube.Condition.{u}) (D : WTests.{u}) := read H (topologyName D)

theorem topology_iff (l : Linked H m) (s : Base G d) (r : ReadsOpen G D) (z : SetObj.{u}) :
    letI := s.basis.topology
    z ∈ opens H D ↔ z ∈ extension H ∧ z ⊆ car H D ∧ IsOpen (pull H G d z) := by
  let _ := s.basis.topology
  have t := cut_iff l (m.laws.pow _ d.car).1 (testOpen D)
    (fun w => IsOpen (pull H G d w)) (fun v hv => (r.2 v hv).trans (local_iff l s hv))
    (fun _ _ e => by rw [pulls e]) z
  rw [read_power l d.car,and_assoc] at t
  exact t

theorem topo_generated (l : Linked H m) (s : Base G d) (r : ReadsOpen G D) (z : SetObj.{u}) :
    z ∈ opens H D ↔ z ∈ extension H ∧ z ⊆ car H D ∧
      ∀ x : Points G d, pt H x ∈ z → ∃ i, ∀ y : Points G d, pt H y ∈ nb H D i →
        pt H (x*y) ∈ z := by
  let _ := s.basis.topology
  rw [topology_iff l s r,generated s]
  simp only [pull,Set.mem_ofPred_eq,read_nb l]

end IU1796.OrdinaryGroups
