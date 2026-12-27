import IU11122NullPatchUnion

set_option maxHeartbeats 12000000
set_option maxRecDepth 3800
open IU16410 IU16410.ZFCModel IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b μ S c η Z h f F A B T N' D E R H K u v w x y z g n : V.obj}

/-- Countably many internally countable sets. The section of the
graph relation over the union is the whole corresponding row. -/
theorem symbol_atom_union (me : V.Map E V.omega (V.power S))
    (small : ∀ n, V.mem n V.omega → V.AtMost (V.app E n) V.omega) :
    ∃ B, UnionSeq V.toSets E B ∧ V.AtMost B V.omega := by
  obtain ⟨B,un⟩ := point_tier_union me
  obtain ⟨r,rel⟩ := point_tier_relation me
  refine ⟨B,un,?_⟩
  apply cover_bound (r := r) ⟨V.omega_card,.inl rfl⟩ (V.refl_bound V.omega)
  · intro z mz
    obtain ⟨n,mn,mem⟩ := (un z).mp mz
    exact ⟨n,mn,(rel n z).mpr ⟨mn,mem⟩⟩
  intro n mn L hl
  have eq : L = V.app E n := by
    apply V.laws.ext
    intro z
    refine (hl z).trans ?_
    exact ⟨fun h => ((rel n z).mp h.2).2,
      fun h => ⟨(un z).mpr ⟨n,mn,h⟩,(rel n z).mpr ⟨mn,h⟩⟩⟩
  rw [eq]
  exact small n mn

/-- Coordinate thinning for one internal family and one source probability.
E and D are the atom and patch graphs. B and H are their respective unions.
C is the single countable subset of Z used on every retained coordinate.
Z is not required to be measurable. -/
theorem coordinate_thinning (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (rc : Rays V S c) (sub : V.sub Z S) (null : UniversallyNullOn V S c Z)
    (pr : Probability V.toSets X b μ) (map : V.Map F V.omega K)
    (meas : ∀ n, V.mem n V.omega → Meas V.toSets X b S c (V.app F n)) :
    ∃ E D B H C, V.Map E V.omega (V.power S) ∧ V.Map D V.omega b ∧
      (∀ n, V.mem n V.omega → SymbolPatch V X b μ S c Z (V.app F n) (V.app E n) (V.app D n)) ∧
      UnionSeq V.toSets E B ∧ V.AtMost B V.omega ∧ V.mem B c ∧
      UnionSeq V.toSets D H ∧ V.mem H b ∧ V.app μ H = V.empty ∧
      (∀ z, V.mem z C ↔ V.mem z Z ∧ V.mem z B) ∧
      V.sub C Z ∧ V.AtMost C V.omega ∧ V.mem C c ∧
      ∀ x, V.mem x X → ¬ V.mem x H → ∀ n, V.mem n V.omega →
        (V.mem (V.app (V.app F n) x) Z ↔ V.mem (V.app (V.app F n) x) C) := by
  obtain ⟨E,D,me,md,rows⟩ := symbol_patch_roster hs rc sub null pr map meas
  obtain ⟨B,ub,small⟩ := symbol_atom_union me (fun n mn => (rows n mn).small)
  obtain ⟨H,mh,uh,zero⟩ := null_patch_union pr md (fun n mn => (rows n mn).zero)
  have mc : V.Map E V.omega c :=
    ⟨me.1,fun n mn => ⟨(rows n mn).atoms_event,(me.2 _ mn).2⟩⟩
  have mb := rc.1.2.2.2 _ _ mc ub
  obtain ⟨C,cap⟩ := Forcing.intersection V.laws Z B
  have cz : V.sub C Z := fun z mz => ((cap z).mp mz).1
  have cb : V.sub C B := fun z mz => ((cap z).mp mz).2
  have count := ZFCModel.trans (sub_bound cb) small
  have event := countable_signed_event hs rc (fun z mz => sub z (cz z mz)) count
  refine ⟨E,D,B,H,C,me,md,rows,ub,small,mb,uh,mh,zero,cap,cz,count,event,?_⟩
  intro x mx out n mn
  refine ⟨fun mz => (cap _).mpr ⟨mz,(ub _).mpr ⟨n,mn,?_⟩⟩,cz _⟩
  exact symbol_retained (rows n mn) mx (fun hit => out ((uh x).mpr ⟨n,mn,hit⟩)) mz

end
end IU11122
