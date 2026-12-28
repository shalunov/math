import SharpRootedLiteralReads
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- Each actual extension parser root has an old grammar-valid parser
record, with exact all-tag agreement on one closed old rooted scope. -/
theorem sharp_ground_rooted_parser_bounded (M : Presentation O) (g : Generic O G)
    {P e rank : (extension M g).obj}
    (pairs : (extension M g).Product (extension M g).omega (extension M g).omega P)
    (data : (extension M g).Map e (extension M g).omega ((extension M g).power P))
    (rmap : (extension M g).Map rank (extension M g).omega (extension M g).omega)
    (grammar : sharpCodeGrammar (extension M g) (extension M g).omega
      (sharpLiteralMasks (extension M g)) e)
    (ranks : sharpParserRanks (extension M g) (sharpChildrenTags (extension M g)) e rank)
    {i : (extension M g).obj} (hi : (extension M g).mem i (extension M g).omega) :
    ∃ p e₀ k₀ i₀ C b,
      V.Product V.omega V.omega p ∧ V.Map e₀ V.omega (V.power p) ∧
      V.Map k₀ V.omega V.omega ∧ V.mem i₀ V.omega ∧ V.mem i₀ C ∧ check M g i₀ = i ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e₀ ∧
      sharpParserRanks V (sharpChildrenTags V) e₀ k₀ ∧
      (∀ t u v, V.mem t V.omega → V.mem u C → V.mem v V.omega →
        (sharpTagAt V e₀ t u v ↔ sharpTagAt (extension M g) e
          (check M g t) (check M g u) (check M g v))) ∧
      (∀ t u v, V.mem u C → sharpTagAt V e₀ t u v →
        V.mem v V.omega ∧ (V.mem t (sharpChildrenTags V) → V.mem v C)) ∧
      V.mem b V.omega ∧ V.sub C b ∧
      (∀ t u v, V.mem u C → sharpTagAt (extension M g) e
        (check M g t) (check M g u) (check M g v) → V.mem v b) := by
  let E := extension M g
  let j := check M g
  have om : E.omega = j V.omega := rfl
  have oldNat (x : E.obj) (hx : E.mem x E.omega) :
      ∃ y, V.mem y V.omega ∧ j y = x := by
    apply ((extension_spec M g).1 _ _).mp
    change E.mem x (j V.omega)
    rw [← om]
    exact hx
  have inNat (x : V.obj) (hx : V.mem x V.omega) : E.mem (j x) E.omega := by
    rw [om]
    exact (sharp_ground_membership M g _ _).mpr hx
  obtain ⟨C',b',ic,bc,sub,sc⟩ := sharp_rooted_literal_reads pairs data rmap grammar ranks hi
  obtain ⟨b,hb,be⟩ := oldNat b' bc
  have sub' : E.sub C' (j b) := fun x hx => be.symm ▸ sub x hx
  obtain ⟨C,cb,hC⟩ := sharp_old_finite_subset M g hb sub'
  obtain ⟨i₀,hi₀,ie⟩ := oldNat i hi
  have iC : V.mem i₀ C := by
    apply (sharp_ground_membership M g _ _).mp
    change E.mem (j i₀) (j C)
    have hC' : j C = C' := hC
    rw [hC',ie]
    exact ic
  obtain ⟨B,readB⟩ := sharp_old_scoped_tags M g (sharp_tag_natural V 8) hb hb e
  obtain ⟨J,jp⟩ := V.cartesian b b
  obtain ⟨Q,qp⟩ := V.cartesian (sharpTag V 8) J
  obtain ⟨A,ac⟩ := V.cut Q (V.env B) (fun s => V.mem (s 0) (s 1)) (by int16410)
  change ∀ x, V.mem x A ↔ V.mem x Q ∧ V.mem x B at ac
  obtain ⟨p,pp⟩ := V.cartesian V.omega V.omega
  obtain ⟨e₀,em,read0⟩ := sharp_old_padded_tables A C p pp
  obtain ⟨k₀,km,readK⟩ := sharp_old_padded_ranks M g hb rmap
  have inScope (u : V.obj) (hu : V.mem u C) : E.mem (j u) C' :=
    hC ▸ (sharp_ground_membership M g _ _).mpr hu
  have carry (t u v : V.obj) (hu : V.mem u C)
      (h : sharpTagAt E e (j t) (j u) (j v)) :
      V.mem t (sharpTag V 8) ∧ V.mem v b ∧
      (V.mem t (sharpChildrenTags V) → V.mem v C) := by
    obtain ⟨a0,a1,a2⟩ := sc _ _ _ (inScope u hu) h
    have tag_eq : j (sharpTag V 8) = sharpTag E 8 := sharp_ground_tag M g 8
    have ta : E.mem (j t) (j (sharpTag V 8)) := by rw [tag_eq]; exact a0
    have vb : E.mem (j v) (j b) := be.symm ▸ a1
    refine ⟨(sharp_ground_membership M g _ _).mp ta,(sharp_ground_membership M g _ _).mp vb,?_⟩
    intro ht
    have hm : E.mem (j t) (sharpChildrenTags E) :=
      (sharp_ground_children_tags M g) ▸ (sharp_ground_membership M g _ _).mpr ht
    exact (sharp_ground_membership M g _ _).mp (hC.symm ▸ a2 hm)
  have reads (t u v : V.obj) (ht : V.mem t V.omega) (hu : V.mem u C)
      (hv : V.mem v V.omega) :
      sharpTagAt V e₀ t u v ↔ sharpTagAt E e (j t) (j u) (j v) := by
    have ub := cb u hu
    rw [read0 t u v ht (V.omega_ord.1 _ hb _ ub) hv,sharpRecoveredTag,ac]
    constructor
    · rintro ⟨_,q,r⟩
      obtain ⟨t',z,ht',hz,eq⟩ := (qp _).mp q
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨u',v',hu',hv',eq⟩ := (jp _).mp hz
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (readB t u v ht' hu' hv').mp r
    · intro h
      obtain ⟨tb,vb,_⟩ := carry _ _ _ hu h
      exact ⟨hu,(qp _).mpr ⟨t,_,tb,(jp _).mpr ⟨u,v,ub,vb,rfl⟩,rfl⟩,
        (readB t u v tb ub vb).mpr h⟩
  have old_read (t u v : V.obj) (h : sharpTagAt V e₀ t u v) :
      V.mem u C ∧ V.mem v V.omega ∧ (V.mem t (sharpChildrenTags V) → V.mem v C) := by
    obtain ⟨ht,hu,hv⟩ := sharp_tag_index_range pp em h
    have hc := ((read0 t u v ht hu hv).mp h).1
    exact ⟨hc,hv,(carry _ _ _ hc ((reads _ _ _ ht hc hv).mp h)).2.2⟩
  refine ⟨p,e₀,k₀,i₀,C,b,pp,em,km,hi₀,iC,ie,?_,?_,reads,?_,hb,cb,?_⟩
  · constructor
    · intro t u v w ht av aw
      obtain ⟨hu,hv,_⟩ := old_read _ _ _ av
      obtain ⟨_,hw,_⟩ := old_read _ _ _ aw
      have e := grammar.1 _ _ _ _ (inNat t ht)
        ((reads t u v ht hu hv).mp av) ((reads t u w ht hu hw).mp aw)
      exact (extension_spec M g).2.1 e
    · intro u hu
      by_cases uc : V.mem u C
      · obtain ⟨m,hm,row⟩ := grammar.2 (j u) (inNat u hu)
        have masks : j (sharpLiteralMasks V) = sharpLiteralMasks E := sharp_ground_literal_masks M g
        obtain ⟨m₀,hm₀,eq⟩ := ((extension_spec M g).1 _ _).mp (masks.symm ▸ hm)
        refine ⟨m₀,hm₀,fun t ht => ?_⟩
        constructor
        · rintro ⟨v,hv⟩
          have vω := (old_read _ _ _ hv).2.1
          have nm : E.mem (j t) m := (row _ (inNat t ht)).mp
            ⟨j v,(reads _ _ _ ht uc vω).mp hv⟩
          exact (sharp_ground_membership M g _ _).mp (eq.symm ▸ nm)
        · intro tm
          have tm' : E.mem (j t) m := eq ▸ (sharp_ground_membership M g _ _).mpr tm
          obtain ⟨v,hv⟩ := (row _ (inNat t ht)).mpr tm'
          have vω := (sharp_tag_index_range pairs data hv).2.2
          obtain ⟨v₀,v₀ω,rfl⟩ := oldNat v vω
          exact ⟨v₀,(reads _ _ _ ht uc v₀ω).mpr hv⟩
      · refine ⟨V.empty,sharp_empty_mask V,fun t _ => ?_⟩
        exact ⟨fun ⟨v,h⟩ => (uc (old_read _ _ _ h).1).elim,fun h => (V.laws.empty_spec t h).elim⟩
  · intro t u v a' b'' ht h au bu
    obtain ⟨uc,vω,close⟩ := old_read _ _ _ h
    have vc := close ht
    have tω := (sharp_tag_index_range pp em h).1
    have et : E.mem (j t) (sharpChildrenTags E) :=
      (sharp_ground_children_tags M g) ▸ (sharp_ground_membership M g _ _).mpr ht
    exact (sharp_ground_membership M g _ _).mp
      (ranks _ _ _ _ _ et ((reads _ _ _ tω uc vω).mp h)
        ((readK u a' (cb _ uc)).mp au) ((readK v b'' (cb _ vc)).mp bu))
  · intro t u v _ h
    exact (old_read _ _ _ h).2
  · intro t u v hu h
    exact (carry t u v hu h).2.1

end IU13B2.Dyadic.InternalTree.Loom
