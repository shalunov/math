import SharpMarkedCommonStage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Par : V.obj}

theorem sharp_marked_stage_transitive {a A : V.obj} (oa : V.Ordinal a)
    (h : relativeLast V (sharpMarkedDefBase V Par) a A) : V.isTrans A := by
  obtain ⟨F,hF,e⟩ := h
  exact (sharp_marked_stages_good oa hF _ _ e).1

theorem sharp_marked_stage_is_member {a A : V.obj} (oa : V.Ordinal a)
    (h : relativeLast V (sharpMarkedDefBase V Par) a A) : sharpLiteralConstructible V Par A := by
  obtain ⟨W,w,step⟩ := sharp_marked_next oa h
  refine ⟨_,W,sharp_succ_ordinal oa,w,?_⟩
  rcases step with ⟨rfl,rfl⟩|⟨ne,st⟩
  · exact (V.laws.pair_spec _ _ _).mpr (.inl rfl)
  · obtain ⟨t,ta⟩ : ∃ t, V.mem t A := Classical.byContradiction fun h =>
      ne (V.laws.ext _ _ fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,fun hx => (V.laws.empty_spec _ hx).elim⟩)
    obtain ⟨g,gm,_⟩ := sharp_constant_assignment V ta
    obtain ⟨B,b,rb⟩ := sharp_ordinary_def_row st (.eq 0 0) gm
    have e : B = A := V.laws.ext _ _ fun x => by simpa [sharpClassSat,push] using rb x
    exact e ▸ b

theorem sharp_marked_pair {x y : V.obj}
    (hx : sharpLiteralConstructible V Par x) (hy : sharpLiteralConstructible V Par y) :
    sharpLiteralConstructible V Par (V.pair x y) := by
  obtain ⟨a,A,oa,h,xA,yA⟩ := sharp_marked_two_members hx hy
  obtain ⟨W,w,step⟩ := sharp_marked_next oa h
  refine ⟨_,W,sharp_succ_ordinal oa,w,?_⟩
  rcases step with ⟨nil,_⟩|⟨_,st⟩
  · rw [nil] at xA
    exact (V.laws.empty_spec _ xA).elim
  · obtain ⟨g,gm,gy⟩ := sharp_constant_assignment V yA
    obtain ⟨j,jm,pj⟩ := sharp_assignment_push_exists xA gm
    obtain ⟨B,b,rb⟩ := sharp_ordinary_def_row st (sharpOrdOr (.eq 0 1) (.eq 0 2)) jm
    have e : B = V.pair x y := V.laws.ext _ _ fun z => by
      rw [rb,V.laws.pair_spec,sharp_external_env_push V gm jm pj]
      simp [sharpClassSat,sharpOrdOr,push,sharpExternalEnv,map_at gm (gy _ (sharp_tag_natural V 0))]
      constructor
      · rintro ⟨_,h⟩
        by_cases e : z = x
        · exact .inl e
        · exact .inr (h e)
      · intro h
        exact ⟨h.elim (fun e => e.symm ▸ xA) (fun e => e.symm ▸ yA),
          fun e => h.elim (fun z => (e z).elim) id⟩
    exact e ▸ b

private def ordExists (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot

private theorem ord_class_exists (r : V.obj → V.obj → Prop) (C : V.obj → Prop)
    (s : Nat → V.obj) (p : Formula) :
    sharpClassSat r C s (ordExists p) ↔ ∃ x, C x ∧ sharpClassSat r C (push x s) p := by
  classical
  unfold ordExists
  simp only [sharpClassSat]
  exact ⟨fun h => Classical.byContradiction (fun n => h (fun x hx hi => n ⟨x,hx,hi⟩)),
    fun ⟨x,hx,hp⟩ n => n x hx hp⟩

theorem sharp_marked_union {x : V.obj}
    (hx : sharpLiteralConstructible V Par x) :
    sharpLiteralConstructible V Par (V.sUnion x) := by
  obtain ⟨a,A,oa,h,xA⟩ := hx
  obtain ⟨W,w,step⟩ := sharp_marked_next oa h
  refine ⟨_,W,sharp_succ_ordinal oa,w,?_⟩
  have t := sharp_marked_stage_transitive oa h
  rcases step with ⟨nil,_⟩|⟨_,st⟩
  · rw [nil] at xA
    exact (V.laws.empty_spec _ xA).elim
  · obtain ⟨g,gm,gx⟩ := sharp_constant_assignment V xA
    obtain ⟨B,b,rb⟩ := sharp_ordinary_def_row st (ordExists
      (sharpOrdAnd (.mem 0 2) (.mem 1 0))) gm
    have e : B = V.sUnion x := V.laws.ext _ _ fun z => by
      rw [rb,V.laws.union_spec,ord_class_exists]
      simp only [sharpOrdAnd,sharpClassSat,push,sharpExternalEnv,map_at gm (gx _ (sharp_tag_natural V 0))]
      simp only [imp_false,not_imp,not_not]
      exact ⟨fun ⟨_,y,_,yx,zy⟩ => ⟨y,yx,zy⟩,
        fun ⟨y,yx,zy⟩ => ⟨t _ (t _ xA _ yx) _ zy,y,t _ xA _ yx,yx,zy⟩⟩
    exact e ▸ b

end IU13B2.Dyadic.InternalTree.Loom
