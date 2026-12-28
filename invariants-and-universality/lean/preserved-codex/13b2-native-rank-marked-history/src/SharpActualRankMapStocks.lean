import UpperRankModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- The literal inclusion of the actual Vκ body into its ambient
model, using the true transitivity of the existing rank hierarchy.
This is a set inclusion, not an elementarity premise. -/
noncomputable def sharpActualRankView : Inclusion V M :=
  ⟨Subtype.val,fun _ _ e => Subtype.ext e,fun a x => ⟨fun z =>
      ⟨⟨x,v.trans h.1.1 (at_top _ _) _ a.property _ z⟩,z,rfl⟩,
      fun ⟨_b,k,eq⟩ => show M.mem x a.val from eq ▸ k⟩⟩

/-- All ambient subobjects of an actual rank-model object are
present, with literal power-set readback. -/
theorem sharp_actual_rank_powerset (X : (V).obj) :
    ∀ a, M.mem a ((V).power X).val ↔ M.sub a X.val :=
  M.laws.power_spec X.val

/-- The actual graph space in Vκ is literally the full ambient
graph space on its same source and target, not merely the set of
externally standard or already chosen finite graphs. This applies in
particular to the original whole-ω assignment space of a marked
satisfaction frame. -/
theorem sharp_actual_rank_map_space (X Y : (V).obj) :
    ∃ D : (V).obj,
      (∀ f : (V).obj, (V).mem f D ↔ (V).Map f X Y) ∧
      ∀ f, M.mem f D.val ↔ M.Map f X.val Y.val := by
  obtain ⟨D,ds⟩ := (V).map_space X Y
  refine ⟨D,ds,fun f => ⟨?_,?_⟩⟩
  · intro df
    let f' : (V).obj := ⟨f,v.trans h.1.1 (at_top _ _) _ D.property _ df⟩
    exact (RankSets.map_iff h v f' X Y).mp ((ds f').mp df)
  · intro fm
    let f' : (V).obj := ⟨f,rank_map_mem h v X.property Y.property fm⟩
    exact (ds f').mpr ((RankSets.map_iff h v f' X Y).mpr fm)

/-- The canonical assignment stock on the actual internal ω is
therefore a single set with both rank and ambient interpretations. -/
theorem sharp_actual_rank_assignment_stock (U : (V).obj) :
    ∃ D : (V).obj,
      (∀ f : (V).obj, (V).mem f D ↔ (V).Map f (V).omega U) ∧
      ∀ f, M.mem f D.val ↔ M.Map f M.omega U.val :=
  sharp_actual_rank_map_space h v (V).omega U

end IU13B2.Dyadic.InternalTree.Loom
