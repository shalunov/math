import SharpOriginalOrdinals
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

/-- The internally constructed old-mark class has no new members in
the true original forcing extension, since all extension ordinals
are checked old ordinals and its whole stage graphs agree. -/
theorem sharp_ground_constructible_class (M : Presentation O) (g : Generic O S)
    (B : V.obj) (x : (extension M g).obj) :
    sharpLiteralConstructible (extension M g) (check M g B) x ↔
      ∃ u, sharpLiteralConstructible V B u ∧ check M g u = x := by
  constructor
  · rintro ⟨a,z,oa,hz,xz⟩
    obtain ⟨a₀,oa₀,rfl⟩ := sharp_original_no_new_ordinals M g a oa
    obtain ⟨F,Fh⟩ := sharp_actual_marked_history_base V B a₀ oa₀
    obtain ⟨_,_,rfl,m,r⟩ := Fh
    have atTop := (m.2 a₀ ((V.mem_succ _ _).mpr (.inr rfl))).2
    have oldLast : relativeLast V (sharpMarkedDefBase V B) a₀ (V.app F a₀) :=
      ⟨F,⟨_,_,rfl,m,r⟩,atTop⟩
    have eq := sharp_ground_marked_last_absolute M g oa₀ oldLast hz
    obtain ⟨u,hu,hx⟩ := ((extension_spec M g).1 _ _).mp (eq ▸ xz)
    exact ⟨u,⟨a₀,_,oa₀,oldLast,hu⟩,hx⟩
  · rintro ⟨u,⟨a,y,oa,h,uy⟩,rfl⟩
    obtain ⟨F,Fh,edge⟩ := h
    exact ⟨check M g a,check M g y,sharp_checked_ordinal M g oa,
      ⟨check M g F,sharp_ground_marked_history M g _ _ _ Fh,
        (old_edge M g _ _ _).mpr edge⟩,(sharp_ground_membership M g _ _).mpr uy⟩

end IU13B2.Dyadic.InternalTree.Loom
