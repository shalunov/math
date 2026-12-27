import IU11122ReciprocalCovers

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- De Morgan intersection of an actual omega-sequence in the given sigma algebra. -/
theorem cover_intersection (sig : Sigma V.toSets S c) (mf : V.Map F V.omega c) :
    ∃ H, V.mem H c ∧ ∀ z, V.mem z H ↔ V.mem z S ∧
      ∀ n, V.mem n V.omega → V.mem z (V.app F n) := by
  obtain ⟨r,rel⟩ := V.relate V.omega c (push F (V.env S)) (fun s =>
    ∃ a, V.atPair (s 2) (s 0) a ∧ Diff V.toSets (s 3) a (s 1)) (by unfold Diff; int16410)
  change V.Rel V.omega c r (fun n d =>
    ∃ a, V.atPair F n a ∧ Diff V.toSets S a d) at rel
  obtain ⟨g,mg,sel⟩ := select rel (by
    intro n mn
    obtain ⟨d,dif⟩ := difference V.laws S (V.app F n)
    have row := mf.2 n mn
    exact ⟨d,sig.2.2.1 _ _ _ sig.2.1 row.1 dif,_,row.2,dif⟩)
  have row (n) (mn : V.mem n V.omega) : Diff V.toSets S (V.app F n) (V.app g n) := by
    obtain ⟨_,na,dif⟩ := sel n mn
    rw [map_at mf na]
    exact dif
  obtain ⟨U,mU,un⟩ := union_event sig mg
  obtain ⟨H,dif⟩ := difference V.laws S U
  refine ⟨H,sig.2.2.1 _ _ _ sig.2.1 mU dif,fun z => (dif z).trans ?_⟩
  constructor
  · rintro ⟨sz,out⟩
    refine ⟨sz,fun n mn => ?_⟩
    exact Classical.byContradiction fun miss =>
      out ((un z).mpr ⟨n,mn,(row n mn z).mpr ⟨sz,miss⟩⟩)
  rintro ⟨sz,alln⟩
  refine ⟨sz,fun hit => ?_⟩
  obtain ⟨n,mn,mgz⟩ := (un z).mp hit
  exact ((row n mn z).mp mgz).2 (alln n mn)

/-- A nonzero intersection mass would contain a reciprocal in the cut,
which is impossible already at the corresponding internal row. -/
theorem universal_null_hull (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets S c h) (atom : Atomless V.toSets S h) :
    ∃ H, V.mem H c ∧ V.sub Z H ∧ V.app h H = V.empty := by
  obtain ⟨F,mF,encl,small⟩ := reciprocal_covers sub null pr atom
  obtain ⟨H,mH,read⟩ := cover_intersection pr.1 mF
  refine ⟨H,mH,fun z mz => (read z).mpr ⟨sub _ mz,fun n mn => encl n mn _ mz⟩,?_⟩
  by_contra ne
  obtain ⟨m,pos,mem⟩ := (nonempty_reciprocal_iff (pr.2.2.1 _ mH)).mp ne
  obtain ⟨e,we,lt⟩ := small m pos
  have le := measure_mono pr mH (mF.2 _ m.num).1
    (fun z mz => ((read z).mp mz).2 _ m.num)
  have low := (we _).mp (lt.1 _ (le _ mem))
  exact rat_irrefl low.1 low.2

/-- The target event lies off the exact point atoms. In the zero case
the whole residual set is available. In the positive case only the
restriction of the null hull to that set is used. -/
theorem off_atom_hull (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets S c η) :
    ∃ B H, (∀ z, V.mem z B ↔ V.mem z S ∧ V.app η (V.singleton z) ≠ V.empty) ∧
      V.AtMost B V.omega ∧ V.mem B c ∧ V.mem H c ∧ V.app η H = V.empty ∧
      Disjoint V.toSets H B ∧ (∀ z, V.mem z Z → ¬ V.mem z B → V.mem z H) := by
  obtain ⟨B,R,g,law,cases⟩ := atomless_restriction hs rc pr
  rcases cases with ⟨zero,_⟩ | ⟨_,h,ph,ah,div⟩
  · exact ⟨B,R,law.atoms,law.small,law.measurable,law.rest,zero,
      fun z mz => ((law.diff z).mp mz).2,
      fun z mz nz => (law.diff z).mpr ⟨sub z mz,nz⟩⟩
  obtain ⟨L,mL,encl,zh⟩ := universal_null_hull sub null ph ah
  obtain ⟨H,mH,cap,eq⟩ := law.value L mL
  refine ⟨B,H,law.atoms,law.small,law.measurable,mH,eq.symm.trans ((div L mL).2.mp zh),?_,?_⟩
  · exact fun z mz => ((law.diff z).mp ((cap z).mp mz).2).2
  exact fun z mz nz => (cap z).mpr ⟨encl z mz,(law.diff z).mpr ⟨sub z mz,nz⟩⟩

end
end IU11122
