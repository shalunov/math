import SharpPairedFrameTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

theorem sharp_check_ordered (M : Presentation O) (g : Generic O G) (a b : V.obj) :
    check M g (V.ordered a b) = (extension M g).ordered (check M g a) (check M g b) := by
  simp only [Sets.ordered,Sets.singleton,sharp_ground_pair M g]
  rfl

theorem sharp_ground_product (M : Presentation O) (g : Generic O G)
    {C A D : V.obj} (p : V.Product C A D) :
    (extension M g).Product (check M g C) (check M g A) (check M g D) := by
  let E := extension M g
  let j := check M g
  intro z
  constructor
  · intro hz
    obtain ⟨z₀,hz₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hz
    obtain ⟨c,a,hc,ha,rfl⟩ := (p _).mp hz₀
    exact ⟨j c,j a,(sharp_ground_membership M g _ _).mpr hc,
      (sharp_ground_membership M g _ _).mpr ha,sharp_check_ordered M g _ _⟩
  · rintro ⟨c,a,hc,ha,rfl⟩
    obtain ⟨i,hi,rfl⟩ := ((extension_spec M g).1 _ _).mp hc
    obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp ha
    change E.mem (E.ordered (j i) (j x)) (j D)
    rw [← sharp_check_ordered M g]
    exact (sharp_ground_membership M g _ _).mpr ((p _).mpr ⟨i,x,hi,hx,rfl⟩)

theorem sharp_ground_atom_iff (M : Presentation O) (g : Generic O G)
    (EL ER ML MR Mk Par c a : V.obj) :
    sharpAtomic (extension M g) (check M g EL) (check M g ER)
      (check M g ML) (check M g MR) (check M g Mk) (check M g Par)
      (check M g c) (check M g a) ↔ sharpAtomic V EL ER ML MR Mk Par c a := by
  let j := check M g
  constructor
  · intro h
    rcases h with ⟨i,k,x,li,rk,ai,ak⟩|⟨i,k,x,y,li,rk,ai,ak,xy⟩|⟨i,x,mi,ai,xp⟩
    · obtain ⟨i₀,li₀,rfl⟩ := sharp_old_edge_target M g EL c i li
      obtain ⟨k₀,rk₀,rfl⟩ := sharp_old_edge_target M g ER c k rk
      obtain ⟨x₀,ai₀,rfl⟩ := sharp_old_edge_target M g a i₀ x ai
      exact .inl ⟨i₀,k₀,x₀,li₀,rk₀,ai₀,(old_edge M g _ _ _).mp ak⟩
    · obtain ⟨i₀,li₀,rfl⟩ := sharp_old_edge_target M g ML c i li
      obtain ⟨k₀,rk₀,rfl⟩ := sharp_old_edge_target M g MR c k rk
      obtain ⟨x₀,ai₀,rfl⟩ := sharp_old_edge_target M g a i₀ x ai
      obtain ⟨y₀,ak₀,rfl⟩ := sharp_old_edge_target M g a k₀ y ak
      exact .inr (.inl ⟨i₀,k₀,x₀,y₀,li₀,rk₀,ai₀,ak₀,(sharp_ground_membership M g _ _).mp xy⟩)
    · obtain ⟨i₀,mi₀,rfl⟩ := sharp_old_edge_target M g Mk c i mi
      obtain ⟨x₀,ai₀,rfl⟩ := sharp_old_edge_target M g a i₀ x ai
      exact .inr (.inr ⟨i₀,x₀,mi₀,ai₀,(sharp_ground_membership M g _ _).mp xp⟩)
  · intro h
    rcases h with ⟨i,k,x,li,rk,ai,ak⟩|⟨i,k,x,y,li,rk,ai,ak,xy⟩|⟨i,x,mi,ai,xp⟩
    · exact .inl ⟨j i,j k,j x,(old_edge M g _ _ _).mpr li,(old_edge M g _ _ _).mpr rk,
        (old_edge M g _ _ _).mpr ai,(old_edge M g _ _ _).mpr ak⟩
    · exact .inr (.inl ⟨j i,j k,j x,j y,(old_edge M g _ _ _).mpr li,(old_edge M g _ _ _).mpr rk,
        (old_edge M g _ _ _).mpr ai,(old_edge M g _ _ _).mpr ak,(sharp_ground_membership M g _ _).mpr xy⟩)
    · exact .inr (.inr ⟨j i,j x,(old_edge M g _ _ _).mpr mi,(old_edge M g _ _ _).mpr ai,
        (sharp_ground_membership M g _ _).mpr xp⟩)

theorem sharp_check_rank_decreases (M : Presentation O) (g : Generic O G)
    {D K L R H : V.obj} (km : V.Map K D V.omega) (d : sharpChildren V D K L R H) :
    sharpChildren (extension M g) (check M g D) (check M g K)
      (check M g L) (check M g R) (check M g H) := by
  let E := extension M g
  let j := check M g
  have om : E.omega = j V.omega := rfl
  have mk : E.Map (j K) (j D) E.omega := om.symm ▸ (sharp_original_map_iff M g _ _ _).mp km
  intro i y hi edge
  obtain ⟨i₀,iD,rfl⟩ := ((extension_spec M g).1 _ _).mp hi
  have matchEdge : ∃ y₀, (V.atPair L i₀ y₀ ∨ V.atPair R i₀ y₀ ∨ V.atPair H i₀ y₀) ∧
      j y₀ = y := by
    rcases edge with e|e|e
    · obtain ⟨y',h,r⟩ := sharp_old_edge_target M g L i₀ y e
      exact ⟨_,.inl h,r⟩
    · obtain ⟨y',h,r⟩ := sharp_old_edge_target M g R i₀ y e
      exact ⟨_,.inr (.inl h),r⟩
    · obtain ⟨y',h,r⟩ := sharp_old_edge_target M g H i₀ y e
      exact ⟨_,.inr (.inr h),r⟩
  obtain ⟨y₀,ey,rfl⟩ := matchEdge
  obtain ⟨yd,less⟩ := d i₀ y₀ iD ey
  have app (a : V.obj) (ha : V.mem a D) : E.app (j K) (j a) = j (V.app K a) :=
    map_at mk ((old_edge M g _ _ _).mpr (km.2 _ ha).2)
  exact ⟨(sharp_ground_membership M g _ _).mpr yd,by
    change E.mem (E.app (j K) (j y₀)) (E.app (j K) (j i₀))
    rw [app y₀ yd,app i₀ iD]
    exact (sharp_ground_membership M g _ _).mpr less⟩

end IU13B2.Dyadic.InternalTree.Loom
