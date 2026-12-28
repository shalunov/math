import SharpMarkedPower
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_mark_mask (V : ZFCModel.{0}) :
    V.mem (V.singleton (sharpTag V 4)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem sharp_mark_root_program {P : V.obj} (p : V.Product V.omega V.omega P) :
    ∃ e k, V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      ∀ t u v, (sharpTagAt V e t u v ↔ u = V.empty ∧ t = sharpTag V 4 ∧ v = V.empty) := by
  obtain ⟨e,em,er⟩ := sharp_finite_literal_table V p [(4,0,0)]
  obtain ⟨k,km,_⟩ := sharp_finite_literal_rank V [] (by simp)
  have read (t u v : V.obj) : sharpTagAt V e t u v ↔
      u = V.empty ∧ t = sharpTag V 4 ∧ v = V.empty := by
    rw [er]
    simp only [List.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨a,i,b,⟨rfl,rfl,rfl⟩,ht,hu,hv⟩
      exact ⟨hu,ht,hv⟩
    · rintro ⟨hu,ht,hv⟩
      exact ⟨4,0,0,⟨rfl,rfl,rfl⟩,ht,hu,hv⟩
  refine ⟨e,k,em,km,?_,?_,read⟩
  · constructor
    · exact fun t u a b _ h j => ((read t u a).mp h).2.2.trans (((read t u b).mp j).2.2.symm)
    · intro u hu
      by_cases e : u = V.empty
      · subst u
        refine ⟨_,sharp_mark_mask V,fun t _ => ?_⟩
        exact ⟨fun ⟨v,r⟩ => (V.laws.pair_spec _ _ _).mpr (.inl ((read _ _ _).mp r).2.1),
          fun t4 => ⟨_,(read _ _ _).mpr ⟨rfl,((V.laws.pair_spec _ _ _).mp t4).elim id id,rfl⟩⟩⟩
      · exact ⟨V.empty,sharp_empty_mask V,fun t _ =>
          ⟨fun ⟨v,r⟩ => (e ((read _ _ _).mp r).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩⟩
  · intro t u v ρ σ ht r _ _
    have t4 := ((read _ _ _).mp r).2.1
    exact (sharp_atomic_tag_not_child V (show 4 < 5 by decide) (t4 ▸ ht)).elim

theorem sharp_marked_intersect_parameter {Par U W : V.obj}
    (step : sharpMarkedDefBase V Par U W) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧ V.mem x Par := by
  rcases step with ⟨rfl,rfl⟩|⟨ne,step⟩
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      fun x => ⟨fun h => (V.laws.empty_spec _ h).elim,And.left⟩⟩
  obtain ⟨a,ha⟩ : ∃ a, V.mem a U := Classical.byContradiction fun h =>
    ne (V.laws.ext _ _ fun x => ⟨fun hx => (h ⟨x,hx⟩).elim,fun hx => (V.laws.empty_spec _ hx).elim⟩)
  obtain ⟨P,G,Entry,W',syn,real,env,input,endRows⟩ := sharp_native_parser_frame V U Par
  obtain ⟨z,_,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
  have eq := (uniq W step).trans (uniq W' real).symm
  subst W
  obtain ⟨e,k,em,km,gram,ranks,parse⟩ := sharp_mark_root_program syn.1
  let c := V.ordered (V.ordered e k) V.empty
  have hc : V.mem c G.C := (syn.2.1 _).mpr ⟨e,k,_,em,km,V.laws.infinity.1.1,rfl,ranks,gram⟩
  obtain ⟨g,gm,_⟩ := sharp_constant_assignment V ha
  have ge := (env g).mpr gm
  obtain ⟨A,hA⟩ := V.cut U (V.env Par) (fun s => V.mem (s 0) (s 1)) (D.atom V 0 1)
  change ∀ x, V.mem x A ↔ V.mem x U ∧ V.mem x Par at hA
  refine ⟨A,(endRows A).mpr ⟨_,(G.nodes _).mpr ⟨c,g,hc,ge,rfl⟩,?_⟩,hA⟩
  have clean (t : V.obj) (ht : t = sharpTag V 5 ∨ t = sharpTag V 6 ∨ t = sharpTag V 7)
      (j : V.obj) (h : sharpTagAt V e t V.empty j) : False := by
    have t4 := ((parse _ _ _).mp h).2.1
    rcases ht with e|e|e
    · exact sharp_distinct_tags V (show 5 ≠ 4 by decide) (e.symm.trans t4)
    · exact sharp_distinct_tags V (show 6 ≠ 4 by decide) (e.symm.trans t4)
    · exact sharp_distinct_tags V (show 7 ≠ 4 by decide) (e.symm.trans t4)
  have F (t : Nat) (R : V.obj) (r : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t)))
      (j : V.obj) : V.atPair R c j ↔ t = 4 ∧ j = V.empty := by
    have read (hj : V.mem j V.omega) := (r.2 _ _ hc hj).trans
      ((sharp_literal_root_read V e k V.empty (sharpTag V t) j).trans (parse _ _ _))
    exact ⟨fun h => let q := (read (sharp_rel_bound_cross r h).2).mp h
      ⟨sharp_tag_injective V q.2.1,q.2.2⟩,fun ⟨e,hj⟩ => by
        subst t
        subst j
        exact (read V.laws.infinity.1.1).mpr ⟨rfl,rfl,rfl⟩⟩
  have ss := syn
  obtain ⟨_,_,el,_er,ml,_mr,mark,_,_,_⟩ := ss
  intro x
  rw [hA]
  apply and_congr_right
  intro xU
  obtain ⟨t,ht,push⟩ := G.closure g x ge xU
  have tr := sharp_root_atomic_truth G syn clean hc ht
  rw [sharp_row_read_after_push G input hc ge ht xU push,tr]
  constructor
  · intro xp
    exact .inr (.inr ⟨V.empty,x,(F 4 _ mark _).mpr ⟨rfl,rfl⟩,push.1,xp⟩)
  · rintro (⟨i,j,y,li,_,_,_⟩|⟨i,j,y,z,li,_,_,_,_⟩|⟨i,y,mi,ty,yp⟩)
    · exact ((by decide : 0 ≠ 4) ((F 0 _ el _).mp li).1).elim
    · exact ((by decide : 2 ≠ 4) ((F 2 _ ml _).mp li).1).elim
    · have eq := ((F 4 _ mark _).mp mi).2
      subst i
      have yx := (map_at (G.env _ ht) ty).symm.trans (map_at (G.env _ ht) push.1)
      exact yx ▸ yp

theorem sharp_marked_own_parameter {Par bound : V.obj} (o : V.Ordinal bound)
    (sub : V.sub Par bound) : sharpLiteralConstructible V Par Par := by
  have each (x : V.obj) (h : V.mem x Par) : sharpLiteralConstructible V Par x :=
    sharp_literal_constructible_all_ordinals V Par (ord_mem o (sub _ h))
  obtain ⟨a,A,oa,ha,sA⟩ := sharp_marked_bounded_collection each
  obtain ⟨W,w,step⟩ := sharp_marked_next oa ha
  obtain ⟨B,b,rb⟩ := sharp_marked_intersect_parameter step
  have eq : B = Par := V.laws.ext _ _ fun x => (rb x).trans ⟨And.right,fun h => ⟨sA _ h,h⟩⟩
  exact ⟨_,W,sharp_succ_ordinal oa,w,eq ▸ b⟩
end IU13B2.Dyadic.InternalTree.Loom
