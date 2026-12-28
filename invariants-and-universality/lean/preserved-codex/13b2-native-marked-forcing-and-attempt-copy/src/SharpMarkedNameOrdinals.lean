import SharpMarkedLabels
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

theorem sharp_marked_ground_point_in_name_image (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) {x : V.obj}
    (xc : sharpLiteralConstructible V B x) :
    sharpMarkedGenericImage M g B (check M g x) := by
  obtain ⟨u,uc,h⟩ := sharp_marked_labels_total pc xc
  exact ⟨u,uc,(check_eq M g h).symm⟩

theorem sharp_marked_name_image_all_original_ordinals (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier)
    {a : (extension M g).obj} (oa : (extension M g).Ordinal a) :
    sharpMarkedGenericImage M g B a := by
  obtain ⟨γ,og,rfl⟩ := sharp_original_no_new_ordinals M g a oa
  exact sharp_marked_ground_point_in_name_image M g pc (sharp_literal_constructible_all_ordinals V B og)

theorem sharp_marked_original_generic_label (M : Presentation O)
    (pc : sharpLiteralConstructible V B M.carrier) :
    ∃ N, sharpLiteralConstructible V B N ∧ genericLabel V M.carrier N := by
  obtain ⟨T,tc,ht,all⟩ := sharp_marked_label_family pc pc (fun p hp =>
    sharp_marked_original_table_total pc (sharp_literal_constructible_transitive V B _ _ pc hp))
  obtain ⟨Y,yc,ry⟩ := sharp_marked_restricted_range pc tc
  obtain ⟨R,rc,rr⟩ := sharp_marked_actual_product yc pc
  let w := push T (push Y (V.env M.carrier))
  have wc (n : Nat) : sharpLiteralConstructible V B (w n) := by
    rcases n with _|_|n
    · exact tc
    · exact yc
    · exact pc
  obtain ⟨N,nc,rn⟩ := sharp_marked_separation V B R rc sharpBConverse.compile w (fun n _ => wc n)
  have rows (u p : V.obj) : V.atPair N u p ↔ V.mem p M.carrier ∧ V.atPair T p u := by
    constructor
    · intro h
      obtain ⟨zr,i⟩ := (rn _).mp h
      have zc := sharp_literal_constructible_transitive V B _ _ rc zr
      obtain ⟨x,y,_,yp,eq,t⟩ := (sharp_bconverse_sat _ T Y M.carrier).mp
        ((sharp_sat_bounded _ _ (sharp_marked_push_in wc zc)).mp i)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨yp,t⟩
    · rintro ⟨pp,h⟩
      have uy := (ry u).mpr ⟨p,pp,h⟩
      have zc := sharp_marked_ordered (sharp_literal_constructible_transitive V B _ _ yc uy)
        (sharp_literal_constructible_transitive V B _ _ pc pp)
      exact (rn _).mpr ⟨(rr _).mpr ⟨u,p,uy,pp,rfl⟩,
        (sharp_sat_bounded _ _ (sharp_marked_push_in wc zc)).mpr
          ((sharp_bconverse_sat _ T Y M.carrier).mpr ⟨u,p,uy,pp,rfl,h⟩)⟩
  refine ⟨N,nc,?_,?_⟩
  · intro p pp
    obtain ⟨u,h⟩ := all p pp
    exact ⟨u,(rows u p).mpr ⟨pp,h⟩⟩
  · intro u p h
    exact ⟨T,ht,((rows u p).mp h).2⟩

theorem sharp_marked_original_filter_in_name_image (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) :
    sharpMarkedGenericImage M g B (filterObj M g) := by
  obtain ⟨N,nc,n⟩ := sharp_marked_original_generic_label M pc
  exact ⟨N,nc,label_interpretation M n g⟩

end IU13B2.Dyadic.InternalTree.Loom
