import SharpActualEMCompiler
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

-- The single marked instruction is adapted from SharpMarkedOwnParameter
-- and SharpAtomicRootPrograms with the isolated internal finite tables.
private theorem sharp_em_atomic_tag_not_child (V : ZFCModel.{0}) {a : Nat} (ha : a < 5) :
    ¬ V.mem (sharpTag V a) (sharpChildrenTags V) := by
  intro h
  unfold sharpChildrenTags at h
  obtain ⟨x,hx,ha'⟩ := (V.laws.union_spec _ _).mp h
  rcases (V.laws.pair_spec _ _ _).mp hx with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp ha' with e|e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
    · exact emCompiler_sharp_distinct_tags V (by omega) e
  · have e := ((V.laws.pair_spec _ _ _).mp ha').elim id id
    exact emCompiler_sharp_distinct_tags V (by omega) e

private theorem sharp_em_mark_mask (V : ZFCModel.{0}) :
    V.mem (V.singleton (sharpTag V 4)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

private theorem sharp_em_mark_root_program {P : V.obj} (p : V.Product V.omega V.omega P) :
    ∃ e k, V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      ∀ t u v, (sharpTagAt V e t u v ↔ u = V.empty ∧ t = sharpTag V 4 ∧ v = V.empty) := by
  obtain ⟨e,em,er⟩ := emCompiler_sharp_finite_literal_table V p [(4,0,0)]
  obtain ⟨k,km,_⟩ := emCompiler_sharp_finite_literal_rank V [] (by simp)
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
        refine ⟨_,sharp_em_mark_mask V,fun t _ => ?_⟩
        exact ⟨fun ⟨v,r⟩ => (V.laws.pair_spec _ _ _).mpr (.inl ((read _ _ _).mp r).2.1),
          fun t4 => ⟨_,(read _ _ _).mpr ⟨rfl,((V.laws.pair_spec _ _ _).mp t4).elim id id,rfl⟩⟩⟩
      · exact ⟨V.empty,emCompiler_sharp_empty_mask V,fun t _ =>
          ⟨fun ⟨v,r⟩ => (e ((read _ _ _).mp r).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩⟩
  · intro t u v ρ σ ht r _ _
    have t4 := ((read _ _ _).mp r).2.1
    exact (sharp_em_atomic_tag_not_child V (show 4 < 5 by decide) (t4 ▸ ht)).elim

/-- A single index for this decoder reads membership in the original
parameter on every terminal row and for every initial assignment. -/
theorem sharp_em_marked_row_index (G : SharpEMDecoder V) :
    ∃ c, V.mem c G.C ∧ ∀ {U Par E D I S R W : V.obj},
      SharpEMReads G U Par E D I S R W →
      ∀ g x, V.Map g V.omega U → V.mem x U →
        (V.atPair R (V.ordered c g) x ↔ V.mem x Par) := by
  obtain ⟨e,k,em,km,gram,ranks,parse⟩ := sharp_em_mark_root_program G.literal.1
  let c := V.ordered (V.ordered e k) V.empty
  have hc : V.mem c G.C := (G.literal.2.1 _).mpr
    ⟨e,k,_,em,km,V.laws.infinity.1.1,rfl,ranks,gram⟩
  have atom (t : Nat) (R : V.obj) (r : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V t)))
      (j : V.obj) : V.atPair R c j ↔ t = 4 ∧ j = V.empty := by
    have read (hj : V.mem j V.omega) := (r.2 _ _ hc hj).trans
      ((emCompiler_sharp_literal_root_read V e k V.empty (sharpTag V t) j).trans (parse _ _ _))
    exact ⟨fun h => let q := (read (emCompiler_sharp_rel_bound_cross r h).2).mp h
      ⟨emCompiler_sharp_tag_injective V q.2.1,q.2.2⟩,fun ⟨eq,hj⟩ => by
        subst t
        subst j
        exact (read V.laws.infinity.1.1).mpr ⟨rfl,rfl,rfl⟩⟩
  have child (t : Nat) (nt : t ≠ 4) (R : V.obj)
      (r : V.Rel G.C G.C R (sharpChildRead V (sharpTag V t)))
      (j : V.obj) (edge : V.atPair R c j) : False := by
    have dj := (emCompiler_sharp_rel_bound_cross r edge).2
    obtain ⟨i,_,rd⟩ := (emCompiler_sharp_literal_child_read V e k V.empty (sharpTag V t) j).mp
      ((r.2 _ _ hc dj).mp edge)
    exact nt (emCompiler_sharp_tag_injective V ((parse _ _ _).mp rd).2.1)
  obtain ⟨_,_,el,_,ml,_,mark,fl,_,body⟩ := G.literal
  refine ⟨c,hc,?_⟩
  intro U Par E D I S R W J g x gm xu
  rw [J.inst _ _ _ hc gm xu]
  constructor
  · rintro ⟨a,am,up,yes⟩
    rcases (J.step _ _ hc am).mp yes with atomic|implication|universal
    · rcases atomic with ⟨i,j,y,li,_,_,_⟩|⟨i,j,y,z,li,_,_,_,_⟩|⟨i,y,mi,ty,yp⟩
      · exact ((by decide : 0 ≠ 4) ((atom 0 _ el _).mp li).1).elim
      · exact ((by decide : 2 ≠ 4) ((atom 2 _ ml _).mp li).1).elim
      · have eq := ((atom 4 _ mark _).mp mi).2
        subst i
        have yx := (map_at am ty).symm.trans (map_at am up.1)
        exact yx ▸ yp
    · obtain ⟨d,_,_,_,left,_,_⟩ := implication
      exact (child 5 (by decide) _ fl d left).elim
    · obtain ⟨⟨d,_,b⟩,_⟩ := universal
      exact (child 7 (by decide) _ body d b).elim
  · intro xp
    obtain ⟨a,am,up⟩ := sharp_assignment_push_exists xu gm
    exact ⟨a,am,up,(J.step _ _ hc am).mpr
      (.inl (.inr (.inr ⟨V.empty,x,(atom 4 _ mark _).mpr ⟨rfl,rfl⟩,up.1,xp⟩)))⟩

/-- The literal marked Def step contains exactly the intersection
with its own predicate as one of the collected rows. -/
theorem sharp_em_marked_intersect_parameter {Par U W : V.obj}
    (step : sharpMarkedDefBase V Par U W) :
    ∃ B, V.mem B W ∧ ∀ x, V.mem x B ↔ V.mem x U ∧ V.mem x Par := by
  rcases step with ⟨rfl,rfl⟩|⟨ne,step⟩
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
      fun x => ⟨fun h => (V.laws.empty_spec _ h).elim,And.left⟩⟩
  obtain ⟨x,xu⟩ : ∃ x, V.mem x U := Classical.byContradiction fun h =>
    ne (V.laws.ext _ _ fun y => ⟨fun hy => (h ⟨y,hy⟩).elim,fun hy => (V.laws.empty_spec _ hy).elim⟩)
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨E,D,I,S,R,W',J⟩ := sharp_actual_em_literal_rows G U Par
  obtain ⟨_,_,uniq⟩ := sharp_literal_marked_def_exists_unique V Par U
  have same := (uniq W step).trans (uniq W' J.literal).symm
  subst W
  obtain ⟨c,cc,read⟩ := sharp_em_marked_row_index G
  obtain ⟨g,rg⟩ := V.relate V.omega U (V.env x) (fun u => u 1 = u 2) (by int16410)
  obtain ⟨gm,_⟩ := rg.map (fun _ _ => ⟨_,xu,rfl,fun _ _ h => h⟩)
  obtain ⟨B,rb⟩ := V.cut U (V.env Par) (fun s => V.mem (s 0) (s 1)) (ZFCModel.D.atom V 0 1)
  change ∀ y, V.mem y B ↔ V.mem y U ∧ V.mem y Par at rb
  exact ⟨B,(J.collect _).mpr ⟨_,(J.nodes _).mpr ⟨c,g,cc,(J.env _).mpr gm,rfl⟩,
    fun y => (rb y).trans (and_congr_right fun yu => (read J g y gm yu).symm)⟩,rb⟩

end IU13B2.Dyadic.InternalTree.Loom
