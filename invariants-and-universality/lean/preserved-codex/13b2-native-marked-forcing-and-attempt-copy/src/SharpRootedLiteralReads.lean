import SharpLiteralMaskCheck
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {P e k : V.obj}

theorem sharp_tag_index_range (p : V.Product V.omega V.omega P)
    (data : V.Map e V.omega (V.power P)) {tag i j : V.obj}
    (h : sharpTagAt V e tag i j) : V.mem tag V.omega ∧ V.mem i V.omega ∧ V.mem j V.omega := by
  obtain ⟨A,a,q⟩ := h
  obtain ⟨ht,hA⟩ := pair_domain data a
  obtain ⟨i',j',hi,hj,he⟩ := (p _).mp ((V.laws.power_spec _ _).mp hA _ q)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) he
  exact ⟨ht,hi,hj⟩

/-- Every literal read at a rooted node lies in the same finite grid:
all eight tags, source/operand bounds, and closure for child links. -/
theorem sharp_rooted_literal_reads
    (pairs : V.Product V.omega V.omega P)
    (data : V.Map e V.omega (V.power P)) (rank : V.Map k V.omega V.omega)
    (grammar : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e)
    (decrease : sharpParserRanks V (sharpChildrenTags V) e k)
    {i : V.obj} (hi : V.mem i V.omega) :
    ∃ C b, V.mem i C ∧ V.mem b V.omega ∧ V.sub C b ∧
      ∀ t u v, V.mem u C → sharpTagAt V e t u v →
        V.mem t (sharpTag V 8) ∧ V.mem v b ∧
        (V.mem t (sharpChildrenTags V) → V.mem v C) := by
  obtain ⟨L,R,H,At,l,r,h,a,scope⟩ := sharp_decoded_root_scope pairs data rank grammar decrease
  obtain ⟨C,b,ic,bc,closed⟩ := scope i hi
  refine ⟨C,b,ic,bc,fun x hx => (closed x hx).1,?_⟩
  intro t u v hu read
  obtain ⟨hb,ch,atom⟩ := closed u hu
  obtain ⟨tω,uω,vω⟩ := sharp_tag_index_range pairs data read
  obtain ⟨m,hm,act⟩ := grammar.2 u uω
  have actm := (act t tω).mp ⟨v,read⟩
  have child (ct : V.mem t (sharpChildrenTags V)) : V.mem v C := by
    unfold sharpChildrenTags at ct
    obtain ⟨w,ww,tw⟩ := (V.laws.union_spec _ _).mp ct
    rcases (V.laws.pair_spec _ _ _).mp ww with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp tw with rfl|rfl
      · exact ch _ (.inl ((l.2 _ _ uω vω).mpr read))
      · exact ch _ (.inr (.inl ((r.2 _ _ uω vω).mpr read)))
    · have eq := ((V.laws.pair_spec _ _ _).mp tw).elim id id
      subst t
      exact ch _ (.inr (.inr ((h.2 _ _ uω vω).mpr read)))
  have vb : V.mem v b := by
    have ar (h' : t = sharpTag V 0 ∨ t = sharpTag V 1 ∨ t = sharpTag V 2 ∨
        t = sharpTag V 3 ∨ t = sharpTag V 4) : V.mem v b :=
      atom _ ((a.2 _ _ uω vω).mpr ⟨t,h',read⟩)
    rcases sharp_literal_mask_tags hm actm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ar (.inl rfl)
    · exact ar (.inr (.inl rfl))
    · exact ar (.inr (.inr (.inl rfl)))
    · exact ar (.inr (.inr (.inr (.inl rfl))))
    · exact ar (.inr (.inr (.inr (.inr rfl))))
    · exact (closed v (child (sharp_child_tags V).1)).1
    · exact (closed v (child (sharp_child_tags V).2.1)).1
    · exact (closed v (child (sharp_child_tags V).2.2)).1
  exact ⟨sharp_active_tag_bound grammar tω uω read,vb,child⟩

end IU13B2.Dyadic.InternalTree.Loom
