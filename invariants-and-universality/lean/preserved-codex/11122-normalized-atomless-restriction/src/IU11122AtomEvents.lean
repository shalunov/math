import IU11122CountablePointAtoms

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
open IU11121.Forcing (Intersection intersection cap_event)
noncomputable section
variable {V : ZFCModel.{0}} {S c η T F B R g f h u v w x y z p q r s t a b m : V.obj}
variable {A D E J K L M H I P Q : N V}

/-- The nonempty case uses a surjection in V. Repetitions of a point
have no effect on the union of this singleton-event graph. -/
theorem countable_signed_event (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub B S) (small : V.AtMost B V.omega) : V.mem B c := by
  by_cases eq : B = V.empty
  · subst B
    exact rc.1.2.2.1 _ _ _ rc.1.2.1 rc.1.2.1 (fun y =>
      iff_of_false (V.laws.empty_spec _) (fun h => h.2 h.1))
  obtain ⟨l,ml,onto⟩ := onto_of_small small (inhabited_of_ne (V := V) eq)
  obtain ⟨r,rel⟩ := V.relate V.omega c (V.env l) (fun s =>
    ∃ z, V.atPair (s 2) (s 0) z ∧ ∀ y, V.mem y (s 1) ↔ y = z) (by int16410)
  change V.Rel V.omega c r (fun n e => ∃ z, V.atPair l n z ∧ ∀ y, V.mem y e ↔ y = z) at rel
  obtain ⟨f,mf,read⟩ := select rel (by
    intro n mn
    have row := ml.2 _ mn
    exact ⟨_,signed_singleton hs rc (sub _ row.1),_,row.2,Forcing.singleton_iff V.laws _⟩)
  have test (n) (mn : V.mem n V.omega) (y) : V.mem y (V.app f n) ↔ y = V.app l n := by
    obtain ⟨z,nz,one⟩ := read n mn
    rw [map_at ml nz]
    exact one y
  apply rc.1.2.2.2 f B mf
  intro y
  constructor
  · intro my
    obtain ⟨n,mn,e⟩ := onto _ my
    exact ⟨n,mn,(test n mn y).mpr e.symm⟩
  rintro ⟨n,mn,my⟩
  rw [(test n mn y).mp my]
  exact (ml.2 _ mn).1

/-- One measurable set of all points of nonzero singleton mass,
and its measurable relative complement. -/
theorem point_atom_events (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (pr : Probability V.toSets S c η) :
    ∃ B R, (∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty) ∧
      V.AtMost B V.omega ∧ V.mem B c ∧ Diff V.toSets S B R ∧ V.mem R c := by
  obtain ⟨_,B,_,_,_,_,atoms,_,small⟩ := countable_point_atoms hs rc pr
  have mb := countable_signed_event hs rc (fun z mz => ((atoms z).mp mz).1) small
  obtain ⟨R,diff⟩ := difference V.laws S B
  exact ⟨B,R,atoms,small,mb,diff,pr.1.2.2.1 _ _ _ pr.1.2.1 mb diff⟩

/-- The intersection operator is a graph from c into c. -/
theorem event_intersections (sig : Sigma V.toSets S c) (mr : V.mem R c) :
    ∃ h, V.Map h c c ∧ ∀ a, V.mem a c → Intersection V.toSets a R (V.app h a) := by
  obtain ⟨r,rel⟩ := V.relate c c (V.env R)
    (fun s => Intersection V.toSets (s 0) (s 2) (s 1)) (by unfold Intersection; int16410)
  exact select rel (by
    intro a ma
    obtain ⟨t,cap⟩ := intersection V.laws a R
    exact ⟨_,cap_event V.laws sig ma mr cap,cap⟩)

/-- Applying the intersection graph to an increasing family preserves
both its internal index set and its union. -/
theorem intersection_chain (mh : V.Map h c c)
    (cap : ∀ a, V.mem a c → Intersection V.toSets a R (V.app h a))
    (mf : V.Map f V.omega c) (inc : Inc V.toSets f)
    (un : UnionSeq V.toSets f a) (ma : V.mem a c) :
    ∃ g, V.Map g V.omega c ∧ Inc V.toSets g ∧ UnionSeq V.toSets g (V.app h a) ∧
      ∀ n, V.mem n V.omega → V.app g n = V.app h (V.app f n) := by
  obtain ⟨g,mg,read⟩ := compose_internal mf mh
  have row (n) (mn : V.mem n V.omega) : Intersection V.toSets (V.app f n) R (V.app g n) := by
    rw [read n mn]
    exact cap _ (mf.2 _ mn).1
  refine ⟨g,mg,?_,?_,read⟩
  · intro n mn z mz
    obtain ⟨mem,rz⟩ := (row n mn z).mp mz
    exact (row _ (V.laws.infinity.1.2 _ mn) z).mpr ⟨inc n mn z mem,rz⟩
  intro z
  rw [cap _ ma z,un z]
  constructor
  · rintro ⟨⟨n,mn,mem⟩,rz⟩
    exact ⟨n,mn,(row n mn z).mpr ⟨mem,rz⟩⟩
  rintro ⟨n,mn,mz⟩
  obtain ⟨mem,rz⟩ := (row n mn z).mp mz
  exact ⟨⟨n,mn,mem⟩,rz⟩

end
end IU11122
