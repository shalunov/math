import SharpGroundDefNoNewRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

theorem sharp_check_tag_at (M : Presentation O) (g : Generic O S) (e t i j : V.obj) :
    sharpTagAt (extension M g) (check M g e) (check M g t) (check M g i) (check M g j) ↔
      sharpTagAt V e t i j := by
  constructor
  · rintro ⟨A,a,h⟩
    obtain ⟨B,e,rfl⟩ := sharp_old_edge_target M g _ _ _ a
    exact ⟨B,e,(old_edge M g _ _ _).mp h⟩
  · rintro ⟨B,e,h⟩
    exact ⟨check M g B,(old_edge M g _ _ _).mpr e,(old_edge M g _ _ _).mpr h⟩

theorem sharp_check_literal_grammar (M : Presentation O) (g : Generic O S)
    {e : V.obj}
    (gr : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e) :
    sharpCodeGrammar (extension M g) (extension M g).omega
      (sharpLiteralMasks (extension M g)) (check M g e) := by
  let E := extension M g
  let j := check M g
  have oldNat (x : E.obj) (h : E.mem x E.omega) : ∃ y, V.mem y V.omega ∧ j y = x :=
    ((extension_spec M g).1 _ _).mp h
  have oldRead (t : V.obj) (i x : E.obj) (h : sharpTagAt E (j e) (j t) i x) :
      ∃ i₀ x₀, j i₀ = i ∧ j x₀ = x ∧ sharpTagAt V e t i₀ x₀ := by
    obtain ⟨A,a,r⟩ := h
    obtain ⟨B,ba,rfl⟩ := sharp_old_edge_target M g _ _ _ a
    obtain ⟨w,wB,e⟩ := ((extension_spec M g).1 _ _).mp r
    have pairMem : E.mem (E.singleton i) (j w) := by
      change j w = E.ordered i x at e
      rw [e]
      exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨z,_,f⟩ := ((extension_spec M g).1 _ _).mp pairMem
    have im : E.mem i (j z) := by
      change j z = E.singleton i at f
      rw [f]
      exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨i₀,_,rfl⟩ := ((extension_spec M g).1 _ _).mp im
    obtain ⟨x₀,br,rfl⟩ := sharp_old_edge_target M g _ _ _ r
    exact ⟨_,_,rfl,rfl,B,ba,br⟩
  have inNat (x : V.obj) (h : V.mem x V.omega) : E.mem (j x) E.omega :=
    (sharp_ground_membership M g _ _).mpr h
  constructor
  · intro tag i x y ht ex ey
    obtain ⟨t,tω,rfl⟩ := oldNat tag ht
    obtain ⟨a,b,rfl,rfl,ex₀⟩ := oldRead t i x ex
    obtain ⟨a',b',ea,rfl,ey₀⟩ := oldRead t (j a) y ey
    have e := (extension_spec M g).2.1 ea
    subst a'
    exact congrArg j (gr.1 _ _ _ _ tω ex₀ ey₀)
  · intro i hi
    obtain ⟨i₀,iω,rfl⟩ := oldNat i hi
    obtain ⟨m,hm,r⟩ := gr.2 i₀ iω
    refine ⟨j m,(sharp_ground_literal_masks M g) ▸ (sharp_ground_membership M g _ _).mpr hm,?_⟩
    intro t ht
    obtain ⟨t₀,tω,rfl⟩ := oldNat t ht
    constructor
    · rintro ⟨x,e⟩
      obtain ⟨i',x',h,rfl,rd⟩ := oldRead t₀ (j i₀) x e
      have eq := (extension_spec M g).2.1 h
      subst i'
      exact (sharp_ground_membership M g _ _).mpr ((r _ tω).mp ⟨x',rd⟩)
    · intro h
      obtain ⟨x,rd⟩ := (r _ tω).mpr ((sharp_ground_membership M g _ _).mp h)
      exact ⟨j x,(sharp_check_tag_at M g _ _ _ _).mpr rd⟩

theorem sharp_check_literal_ranks (M : Presentation O) (g : Generic O S)
    {e k : V.obj} (dec : sharpParserRanks V (sharpChildrenTags V) e k) :
    sharpParserRanks (extension M g) (sharpChildrenTags (extension M g)) (check M g e) (check M g k) := by
  let E := extension M g
  let j := check M g
  intro t i r a b ht read ia rb
  have tags : j (sharpChildrenTags V) = sharpChildrenTags E := sharp_ground_children_tags M g
  have ht' : E.mem t (j (sharpChildrenTags V)) := tags.symm ▸ ht
  obtain ⟨t₀,tC,rfl⟩ := ((extension_spec M g).1 _ _).mp ht'
  -- Both indices occur in an old checked rank graph. Recover the sources
  -- from its ordered pair, then recover its old values.
  have source (x y : E.obj) (h : E.atPair (j k) x y) : ∃ x₀, j x₀ = x := by
    obtain ⟨w,_,eq⟩ := ((extension_spec M g).1 _ _).mp h
    change j w = E.ordered x y at eq
    have hx : E.mem (E.singleton x) (j w) := by
      rw [eq]
      exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨z,_,zE⟩ := ((extension_spec M g).1 _ _).mp hx
    change j z = E.singleton x at zE
    have inZ : E.mem x (j z) := by
      rw [zE]
      exact (E.laws.pair_spec _ _ _).mpr (.inl rfl)
    obtain ⟨x₀,_,e⟩ := ((extension_spec M g).1 _ _).mp inZ
    exact ⟨x₀,e⟩
  obtain ⟨i₀,rfl⟩ := source i a ia
  obtain ⟨r₀,rfl⟩ := source r b rb
  obtain ⟨a₀,hA,rfl⟩ := sharp_old_edge_target M g _ _ _ ia
  obtain ⟨b₀,hB,rfl⟩ := sharp_old_edge_target M g _ _ _ rb
  exact (sharp_ground_membership M g _ _).mpr
    (dec _ _ _ _ _ tC ((sharp_check_tag_at M g _ _ _ _).mp read) hA hB)

theorem sharp_check_parser_table_map (M : Presentation O) (g : Generic O S)
    {P e : V.obj} (m : V.Map e V.omega (V.power P)) :
    (extension M g).Map (check M g e) (extension M g).omega
      ((extension M g).power (check M g P)) := by
  let E := extension M g
  let j := check M g
  have mm : E.Map (j e) E.omega (j (V.power P)) := (sharp_original_map_iff M g _ _ _).mp m
  refine ⟨mm.1,?_⟩
  intro a ha
  obtain ⟨hb,hc⟩ := mm.2 a ha
  refine ⟨(E.laws.power_spec _ _).mpr ?_,hc⟩
  obtain ⟨B,hB,eq⟩ := ((extension_spec M g).1 _ _).mp hb
  change j B = E.app (j e) a at eq
  change E.sub (E.app (j e) a) (j P)
  rw [← eq]
  intro p hp
  obtain ⟨x,hx,rfl⟩ := ((extension_spec M g).1 _ _).mp hp
  exact (sharp_ground_membership M g _ _).mpr ((V.laws.power_spec _ _).mp hB _ hx)

end IU13B2.Dyadic.InternalTree.Loom
