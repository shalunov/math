import IU11122SignedRegularRays

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}

/-- The generated membership sigma algebra, with all internal omega unions. -/
theorem signed_line_regularity (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (ma : V.mem a c) :
    LineRegular V S c η a := by
  obtain ⟨R,read⟩ := regular_class law.1
  have sub := rc.2.2 R (regular_sigma hs law.1 read)
    (fun _ ray => (read _).mpr (regular_signed_ray hs rc law ray))
  exact (read _).mp (sub _ ma)

/-- The closed approximant is b, with the actual open complement v.
The whole excess u \ b has mass at most the requested reciprocal. -/
theorem closed_open_enclosure (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (ma : V.mem a c) (hm : 0 < M) :
    ∃ b v u e, V.mem b c ∧ V.mem v c ∧ V.mem u c ∧ V.mem e c ∧
      Diff V.toSets S v b ∧ OpenOnLine V S v ∧ OpenOnLine V S u ∧
      V.sub b a ∧ V.sub a u ∧ Diff V.toSets u b e ∧ Small V η e M.val := by
  obtain ⟨u,v,w,mu,ou,mv,ov,mw,sm,up,lo,err⟩ :=
    (signed_line_regularity hs rc law ma).2 _ hm
  obtain ⟨b,db⟩ := difference V.laws S v
  have mb := law.1.1.2.2.1 _ _ _ law.1.1.2.1 mv db
  obtain ⟨e,de⟩ := difference V.laws u b
  have me := law.1.1.2.2.1 _ _ _ mu mb de
  refine ⟨b,v,u,e,mb,mv,mu,me,db,ov,ou,?_,up,de,small_lower law.1 me mw ?_ sm⟩
  · intro z mz
    obtain ⟨sz,no⟩ := (db _).mp mz
    exact Classical.byContradiction fun miss => no (lo _ sz miss)
  intro z mz
  obtain ⟨zu,no⟩ := (de _).mp mz
  have sz := (V.laws.power_spec _ _).mp (law.1.1.1 _ mu) _ zu
  exact err z zu (Classical.byContradiction fun miss => no ((db _).mpr ⟨sz,miss⟩))

theorem null_open_enclosure (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (ma : V.mem a c) (zero : V.app η a = V.empty) (sub : V.sub Z a) (hm : 0 < M) :
    ∃ u, V.mem u c ∧ OpenOnLine V S u ∧ V.sub Z u ∧ Small V η u M.val := by
  obtain ⟨b,v,u,e,_,_,mu,me,_,_,ou,ba,au,de,sm⟩ :=
    closed_open_enclosure hs rc law ma hm
  refine ⟨u,mu,ou,fun z h => au _ (sub z h),fun bad => sm ?_⟩
  exact measure_le_off_patch law.1 mu me ma zero (fun z _ no m =>
    (de z).mpr ⟨m,fun h => no (ba _ h)⟩) _ bad

theorem signed_length_open_sandwich (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η) (sub : V.sub Z S) :
    (LebesgueLengthNull V Z → ¬ NoNullHull V c η Z) ∧
    (¬ NoNullHull V c η Z ↔ ∀ m : N V, 0 < m →
      ∃ u, V.mem u c ∧ OpenOnLine V S u ∧ V.sub Z u ∧ Small V η u m.val) := by
  refine ⟨fun n pos => pos (length_null_hull hs rc law sub n),?_,?_⟩
  · intro nn
    obtain ⟨a,ma,no,za⟩ := Classical.byContradiction nn
    exact fun _ hm => null_open_enclosure hs rc law ma no za hm
  intro p pos
  obtain ⟨g,mg,encl,small⟩ := reciprocal_enclosures law.1 sub (by
    intro m hm
    obtain ⟨u,mu,_,zu,sm⟩ := p _ hm
    exact ⟨u,mu,zu,sm⟩)
  obtain ⟨u,mu,rd⟩ := cover_intersection law.1.1 mg
  refine pos ⟨u,mu,?_,fun z h => (rd _).mpr ⟨sub z h,fun n mn => encl n mn _ h⟩⟩
  by_contra ne
  obtain ⟨m,hm,mem⟩ := (nonempty_reciprocal_iff (law.1.2.2.1 _ mu)).mp ne
  exact small m hm (measure_mono law.1 mu (mg.2 _ m.num).1
    (fun z mz => ((rd _).mp mz).2 _ m.num) _ mem)

end
end IU11122
