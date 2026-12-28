import SharpGroundDefOldRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

theorem sharp_check_succ (M : Presentation O) (g : Generic O S) (a : V.obj) :
    check M g (V.succ a) = (extension M g).succ (check M g a) := by
  simp only [Sets.succ,Sets.singleton,sharp_ground_union M g,sharp_ground_pair M g]
  rfl

theorem sharp_checked_ordinal (M : Presentation O) (g : Generic O S) {a : V.obj}
    (h : V.Ordinal a) : (extension M g).Ordinal (check M g a) := by
  let E := extension M g
  let j := check M g
  have trans (i : V.obj) (hi : V.isTrans i) : E.isTrans (j i) := by
    intro x hx y hy
    obtain ⟨x₀,hx₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
    exact (sharp_ground_membership M g _ _).mpr (hi _ hx₀ _ hy₀)
  refine ⟨trans _ h.1,?_,?_⟩
  · intro x hx
    obtain ⟨x₀,hx₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    exact trans _ (h.2.1 _ hx₀)
  · intro x y hx hy
    obtain ⟨x₀,hx₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
    rcases h.2.2 _ _ hx₀ hy₀ with e|e|e
    · exact .inl (congrArg j e)
    · exact .inr (.inl ((sharp_ground_membership M g _ _).mpr e))
    · exact .inr (.inr ((sharp_ground_membership M g _ _).mpr e))

/-- Exact transfer of the entire corrected marked history for a checked
old mark, over an arbitrary old internal ordinal of the original model. -/
theorem sharp_ground_marked_history (M : Presentation O) (g : Generic O S) (Par a F : V.obj)
    (h : relativeHistory V (sharpMarkedDefBase V Par) a F) :
    relativeHistory (extension M g) (sharpMarkedDefBase (extension M g) (check M g Par))
      (check M g a) (check M g F) := by
  let E := extension M g
  let j := check M g
  obtain ⟨_,W,rfl,m,rule⟩ := h
  refine ⟨j (V.succ a),j W,sharp_check_succ M g _,
    (sharp_original_map_iff M g _ _ _).mp m,?_⟩
  intro i z e
  have oldIndex : ∃ i₀, j i₀ = i := by
    have fm : E.Map (j F) (j (V.succ a)) (j W) := (sharp_original_map_iff M g _ _ _).mp m
    obtain ⟨x,_,r⟩ := fm.1 _ e
    obtain e' := (ordered_inj (M := E) r).1
    have xi : E.mem x (j (V.succ a)) := (pair_domain fm e).1 |> fun h => e' ▸ h
    obtain ⟨x₀,_,rfl⟩ := ((extension_spec M g).1 _ _).mp xi
    exact ⟨x₀,e'.symm⟩
  obtain ⟨i₀,rfl⟩ := oldIndex
  obtain ⟨z₀,ez,rfl⟩ := sharp_old_edge_target M g F i₀ z e
  obtain ⟨next,limit⟩ := rule _ _ ez
  constructor
  · intro b y hb bsucc edge
    obtain ⟨b₀,bOld,rfl⟩ := ((extension_spec M g).1 _ _).mp hb
    obtain ⟨y₀,ey,rfl⟩ := sharp_old_edge_target M g F b₀ y edge
    have hsucc := (extension_spec M g).2.1 (bsucc.trans (sharp_check_succ M g _).symm)
    have step := next _ _ bOld hsucc ey
    obtain ⟨z',zz,_⟩ := sharp_marked_def_base_exists_unique E (j Par) (j y₀)
    have eq := sharp_marked_def_base_absolute M g y₀ Par z₀ z' step zz
    exact eq ▸ zz
  · intro no
    have n₀ : ¬ ∃ b, V.mem b i₀ ∧ i₀ = V.succ b := by
      rintro ⟨b,hb,e⟩
      exact no ⟨j b,(sharp_ground_membership M g _ _).mpr hb,
        (congrArg j e).trans (sharp_check_succ M g _ )⟩
    intro u
    constructor
    · intro hu
      obtain ⟨u₀,hu₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hu
      obtain ⟨b,y,hb,ef,hy⟩ := (limit n₀ u₀).mp hu₀
      exact ⟨j b,j y,(sharp_ground_membership M g _ _).mpr hb,
        (old_edge M g _ _ _).mpr ef,(sharp_ground_membership M g _ _).mpr hy⟩
    · rintro ⟨b,y,hb,ef,hy⟩
      obtain ⟨b₀,hb₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hb
      obtain ⟨y₀,ey,rfl⟩ := sharp_old_edge_target M g F b₀ y ef
      obtain ⟨u₀,hu₀,rfl⟩ := ((extension_spec M g).1 _ _).mp hy
      exact (sharp_ground_membership M g _ _).mpr
        ((limit n₀ u₀).mpr ⟨b₀,y₀,hb₀,ey,hu₀⟩)

/-- Exact same stage/value, not merely some extension history. -/
theorem sharp_ground_marked_last_absolute (M : Presentation O) (g : Generic O S)
    {Par a x : V.obj} (oa : V.Ordinal a)
    (h : relativeLast V (sharpMarkedDefBase V Par) a x)
    {y : (extension M g).obj}
    (k : relativeLast (extension M g) (sharpMarkedDefBase (extension M g) (check M g Par))
      (check M g a) y) : y = check M g x := by
  let E := extension M g
  let j := check M g
  have succ (a : E.obj) : E.mem a (E.succ a) := (E.mem_succ _ _).mpr (.inr rfl)
  have one (c x y : E.obj) (hx : sharpMarkedDefBase E (j Par) c x)
      (hy : sharpMarkedDefBase E (j Par) c y) : x = y := by
    obtain ⟨p,_,uni⟩ := sharp_marked_def_base_exists_unique E (j Par) c
    exact (uni _ hx).trans (uni _ hy).symm
  obtain ⟨F,Fh,edge⟩ := h
  obtain ⟨K,Kh,edge'⟩ := k
  have Fh' := sharp_ground_marked_history M g _ _ _ Fh
  have ord := sharp_checked_ordinal M g oa
  have same := relative_history_coherent ord ord one Kh Fh' _ (succ (j a)) (succ (j a))
  obtain ⟨_,w,rfl,m,_⟩ := Kh
  obtain ⟨_,w',rfl,m',_⟩ := Fh'
  exact (map_at m edge').symm.trans (same.trans (map_at m' ((old_edge M g _ _ _).mpr edge)))

end IU13B2.Dyadic.InternalTree.Loom
