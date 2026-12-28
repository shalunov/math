import SharpOldPaddedTables
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- A new parser's genuine old-index bounded rank fragment can be
recovered and padded by zero as one total old rank map. -/
theorem sharp_old_padded_ranks (M : Presentation O) (g : Generic O G)
    {b : V.obj} (hb : V.mem b V.omega) {y : (extension M g).obj}
    (map : (extension M g).Map y (extension M g).omega (extension M g).omega) :
    ∃ K, V.Map K V.omega V.omega ∧
      ∀ i j, V.mem i b →
        (V.atPair K i j ↔ (extension M g).atPair y (check M g i) (check M g j)) := by
  let E := extension M g
  let k := check M g
  have om : E.omega = k V.omega := rfl
  obtain ⟨r,rr⟩ := E.relate (k b) (k V.omega) (E.env y)
    (fun s => E.atPair (s 2) (s 0) (s 1)) (by int16410)
  change E.Rel (k b) (k V.omega) r (fun i j => E.atPair y i j) at rr
  have ext_n (i : E.obj) (hi : E.mem i (k b)) : E.mem i E.omega :=
    E.omega_ord.1 _ (om.symm ▸ (sharp_ground_membership M g _ _).mpr hb) _ hi
  obtain ⟨mr,read⟩ := rr.map (fun i hi =>
    ⟨_,om ▸ (map.2 i (ext_n i hi)).1,(map.2 i (ext_n i hi)).2,
      fun j _ h => (map_at map h).symm⟩)
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨F,_,f⟩ := sharp_old_finite_assignment M g p
    ((sharp_ground_membership M g _ _).mpr hb) mr
  have mf : V.Map F b V.omega :=
    (sharp_original_map_iff M g _ _ _).mpr (f.symm ▸ mr)
  obtain ⟨K,kr⟩ := V.relate V.omega V.omega (push b (push F (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega V.omega K (fun i j =>
    (V.mem i b ∧ V.atPair F i j) ∨ (¬ V.mem i b ∧ j = V.empty)) at kr
  obtain ⟨km,_⟩ := kr.map (fun i _ => by
    by_cases hi : V.mem i b
    · refine ⟨_,(mf.2 i hi).1,.inl ⟨hi,(mf.2 i hi).2⟩,?_⟩
      rintro j _ (⟨_,h⟩|⟨no,_⟩)
      · exact (map_at mf h).symm
      · exact (no hi).elim
    · refine ⟨V.empty,V.laws.infinity.1.1,.inr ⟨hi,rfl⟩,?_⟩
      rintro j _ (⟨yes,_⟩|⟨_,e⟩)
      · exact (hi yes).elim
      · exact e)
  have eq (i j : V.obj) (hi : V.mem i b) (hj : V.mem j V.omega) :
      V.atPair K i j ↔ E.atPair y (k i) (k j) := by
    have hi' := (sharp_ground_membership M g _ _).mpr hi
    have hj' := (sharp_ground_membership M g _ _).mpr hj
    refine (kr.2 _ _ (V.omega_ord.1 _ hb _ hi) hj).trans ?_
    have read' : V.atPair F i j ↔ E.atPair y (k i) (k j) := by
      refine ((old_edge M g _ _ _).symm).trans ?_
      change E.atPair (k F) (k i) (k j) ↔ _
      have f' : k F = r := f
      rw [f']
      exact rr.2 _ _ hi' hj'
    exact ⟨fun h => h.elim (fun e => read'.mp e.2) (fun e => (e.1 hi).elim),
      fun h => .inl ⟨hi,read'.mpr h⟩⟩
  refine ⟨K,km,fun i j hi => ⟨fun e => ?_,fun e => ?_⟩⟩
  · exact (eq i j hi (pair_domain km e).2).mp e
  · have hj' := (pair_domain map e).2
    have inK : E.mem (k j) (k V.omega) := by rw [← om]; exact hj'
    have hj : V.mem j V.omega := (sharp_ground_membership M g _ _).mp inK
    exact (eq i j hi hj).mpr e

end IU13B2.Dyadic.InternalTree.Loom
