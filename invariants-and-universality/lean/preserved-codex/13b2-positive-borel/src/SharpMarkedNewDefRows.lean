import SharpMarkedNewDefClosed
import SharpMarkedBankFrameExact
import SharpMarkedDirectSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_marked_new_def_step_rows (M : Presentation O) (g : Generic O S)
    (G : SharpGroundGrammarBank V) {B : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (gc : sharpLiteralConstructible V B G.data)
    {U A W : (extension M g).obj} (uc : sharpMarkedGenericImage M g B U)
    (defn : sharpLiteralMarkedDef (extension M g) A U W)
    (J : SharpTruthFrame (extension M g) U A)
    (jC : J.C = check M g G.C) (js : SharpFrameRootSyntax J)
    (je : sharpMarkedGenericImage M g B J.E) (jsat : sharpMarkedGenericImage M g B J.S)
    (jenv : ∀ a, (extension M g).mem a J.E ↔ sharpMarkedGenericImage M g B a ∧
        (extension M g).Map a (extension M g).omega U) :
    ∀ X, (extension M g).mem X W ↔ sharpMarkedGenericImage M g B X ∧
      ∃ c a, (extension M g).mem c J.C ∧ (extension M g).mem a J.E ∧ sharpFrameDefines J c a X := by
  let E := extension M g
  let j := check M g
  let I := sharpMarkedGenericImage M g B
  let Z := sharp_marked_name_image_ZF M g pc lc
  have literal := defn
  obtain ⟨P,N,Entry,W',ns,real,nenv,input,rows⟩ := sharp_native_parser_frame E U A
  obtain ⟨z,_,uniq⟩ := sharp_literal_marked_def_exists_unique E A U
  have same : W = W' := (uniq _ literal).trans (uniq _ real).symm
  subst W'
  have nrows := sharp_native_rows_iff_frame_rows N input rows
  have jc : I J.C := jC.symm ▸ sharp_marked_ground_point_in_name_image M g pc
    (sharp_literal_constructible_transitive V B _ _ gc ((sharp_list_set_iff V _ _).mpr (by simp)))
  obtain ⟨W₀,wc,rw⟩ := sharp_inner_frame_def_rows Z J uc jc je jsat
  have P0 : j G.P = P := E.laws.ext _ _ fun z =>
    ((sharp_ground_product M g G.grammar.1) z).trans (ns.1 z).symm
  have oldNat (v : E.obj) (vω : E.mem v E.omega) : ∃ n, V.mem n V.omega ∧ j n = v :=
    ((extension_spec M g).1 _ _).mp vω
  have natIn (n : V.obj) (nω : V.mem n V.omega) : E.mem (j n) E.omega :=
    (sharp_ground_membership M g _ _).mpr nω
  have ncode (e k : V.obj) (dm : V.Map e V.omega (V.power G.P)) (rm : V.Map k V.omega V.omega)
      (r : sharpParserRanks V (sharpChildrenTags V) e k)
      (gr : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e) (u : E.obj) (uω : E.mem u E.omega) :
      E.mem (E.ordered (E.ordered (j e) (j k)) u) N.C :=
    (ns.2.1 _).mpr ⟨_,_,_,P0 ▸ sharp_check_parser_table_map M g dm,
      (sharp_original_map_iff M g _ _ _).mp rm,uω,rfl,sharp_check_literal_ranks M g r,
      sharp_check_literal_grammar M g gr⟩
  have jcode (e k : V.obj) (dm : V.Map e V.omega (V.power G.P)) (rm : V.Map k V.omega V.omega)
      (r : sharpParserRanks V (sharpChildrenTags V) e k)
      (gr : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e) (u : E.obj) (uω : E.mem u E.omega) :
      E.mem (E.ordered (E.ordered (j e) (j k)) u) J.C := by
    obtain ⟨v,vω,rfl⟩ := oldNat u uω
    have fold : j (V.ordered (V.ordered e k) v) = E.ordered (E.ordered (j e) (j k)) (j v) :=
      (sharp_check_ordered M g _ _).trans
        (congrArg (fun w => E.ordered w (j v)) (sharp_check_ordered M g e k))
    exact fold ▸ jC.symm ▸ (sharp_ground_membership M g _ _).mpr ((G.grammar.2.1 _).mpr
      ⟨e,k,v,dm,rm,vω,rfl,r,gr⟩)
  have neq : W = W₀ := E.laws.ext _ _ fun X => by
    rw [nrows,rw]
    constructor
    · rintro ⟨c,a,cc,ae,h⟩
      obtain ⟨e,k,u,dm,rm,uo,rfl,r,gr⟩ := (ns.2.1 c).mp cc
      obtain ⟨P',e₀,k₀,u₀,C,b,p',dm',rm',u₀o,u₀C,uEq,gr',r',reads,closed,bo,Cb,bounds⟩ :=
        sharp_ground_rooted_parser_bounded M g ns.1 dm rm gr r uo
      have sameP := V.laws.ext P' G.P fun z => (p' z).trans (G.grammar.1 z).symm
      subst P'
      let c₀ := E.ordered (E.ordered (j e₀) (j k₀)) (j u₀)
      have c₀C := jcode e₀ k₀ dm' rm' r' gr' _ (natIn _ u₀o)
      have one (v : E.obj) (vc : E.mem v (j C)) : E.mem (E.ordered (E.ordered e k) v) N.C := by
        obtain ⟨i,ic,rfl⟩ := ((extension_spec M g).1 _ _).mp vc
        exact (ns.2.1 _).mpr ⟨e,k,j i,dm,rm,natIn _ (V.omega_ord.1 _ bo _ (Cb _ ic)),rfl,r,gr⟩
      have two (v : E.obj) (vc : E.mem v (j C)) :
          E.mem (E.ordered (E.ordered (j e₀) (j k₀)) v) J.C := by
        obtain ⟨i,ic,rfl⟩ := ((extension_spec M g).1 _ _).mp vc
        exact jcode e₀ k₀ dm' rm' r' gr' _ (natIn _ (V.omega_ord.1 _ bo _ (Cb _ ic)))
      have rd (t v z : E.obj) (tagω : E.mem t E.omega) (vc : E.mem v (j C)) (zo : E.mem z E.omega) :
          sharpTagAt E e t v z ↔ sharpTagAt E (j e₀) t v z := by
        obtain ⟨t',t'o,rfl⟩ := oldNat t tagω
        obtain ⟨v',v'C,rfl⟩ := ((extension_spec M g).1 _ _).mp vc
        obtain ⟨z',z'o,rfl⟩ := oldNat z zo
        exact (reads _ _ _ t'o v'C z'o).symm.trans (sharp_check_tag_at M g _ _ _ _).symm
      have bounded (t v z : E.obj) (vc : E.mem v (j C)) (h : sharpTagAt E e t v z) : E.mem z (j b) := by
        obtain ⟨tagω,_,zo⟩ := sharp_tag_index_range ns.1 dm h
        obtain ⟨t',_,rfl⟩ := oldNat t tagω
        obtain ⟨i,ic,rfl⟩ := ((extension_spec M g).1 _ _).mp vc
        obtain ⟨z',_,rfl⟩ := oldNat z zo
        exact (sharp_ground_membership M g _ _).mpr (bounds _ _ _ ic h)
      have shut (t v z : E.obj) (vc : E.mem v (j C))
          (h : sharpTagAt E (j e₀) t v z) (tag : E.mem t (sharpChildrenTags E)) : E.mem z (j C) := by
        have dm₀ : E.Map (j e₀) E.omega (E.power P) := P0 ▸ sharp_check_parser_table_map M g dm'
        obtain ⟨tagω,_,zo⟩ := sharp_tag_index_range ns.1 dm₀ h
        obtain ⟨t',_,rfl⟩ := oldNat t tagω
        obtain ⟨i,ic,rfl⟩ := ((extension_spec M g).1 _ _).mp vc
        obtain ⟨z',_,rfl⟩ := oldNat z zo
        exact (sharp_ground_membership M g _ _).mpr ((closed _ _ _ ic ((sharp_check_tag_at M g _ _ _ _).mp h)).2
          ((sharp_ground_membership M g _ _).mp ((sharp_ground_children_tags M g).symm ▸ tag)))
      obtain ⟨Q,matchQ,rQ⟩ := sharp_marked_root_frame_match N J (sharp_root_syntax_of_literal ns) js
        one two (natIn b bo) rd bounded shut
      obtain ⟨a₀,ai,am,aag⟩ := sharp_marked_assignment_replace_prefix M g pc lc uc (N.env a ae) (natIn b bo)
      have a₀E := (jenv _).mpr ⟨ai,am⟩
      have root : E.atPair Q (E.ordered (E.ordered e k) u) c₀ :=
        uEq ▸ rQ _ ((sharp_ground_membership M g _ _).mpr u₀C)
      have defJ := (sharp_frame_rows_agree N J matchQ cc c₀C ae a₀E root aag X).mp h
      exact ⟨sharp_inner_row_member Z J uc je jsat (Z.transitive _ _ jc c₀C) a₀E defJ,
        c₀,a₀,c₀C,a₀E,defJ⟩
    · rintro ⟨_,c,a,cc,ae,h⟩
      obtain ⟨c₀,c₀C,eq⟩ := ((extension_spec M g).1 _ _).mp (jC ▸ cc)
      obtain ⟨e,k,u,dm,rm,uo,oldEq,r,gr⟩ := (G.grammar.2.1 c₀).mp c₀C
      have cEq : c = E.ordered (E.ordered (j e) (j k)) (j u) := eq.symm.trans ((congrArg j oldEq).trans
        ((sharp_check_ordered M g _ _).trans (congrArg (fun w => E.ordered w (j u)) (sharp_check_ordered M g e k))))
      subst c
      rw [cEq] at cc h
      have cN := ncode e k dm rm r gr _ (natIn _ uo)
      have aN : E.mem a N.E := (nenv a).mpr (J.env a ae)
      have dm₀ : E.Map (j e) E.omega (E.power P) := P0 ▸ sharp_check_parser_table_map M g dm
      obtain ⟨C,b,cu,bo,Cb,closed⟩ := sharp_rooted_literal_reads ns.1 dm₀
        ((sharp_original_map_iff M g _ _ _).mp rm) (sharp_check_literal_grammar M g gr)
        (sharp_check_literal_ranks M g r) (natIn u uo)
      obtain ⟨Q,pr,rpr⟩ := sharp_marked_root_frame_match N J (sharp_root_syntax_of_literal ns) js
        (fun v vc => ncode e k dm rm r gr v (E.omega_ord.1 _ bo _ (Cb _ vc)))
        (fun v vc => jcode e k dm rm r gr v (E.omega_ord.1 _ bo _ (Cb _ vc)))
        bo (fun _ _ _ _ _ _ => Iff.rfl)
        (fun _ _ _ vc h => (closed _ _ _ vc h).2.1) (fun _ _ _ vc h => (closed _ _ _ vc h).2.2)
      exact ⟨_,a,cN,aN,(sharp_frame_rows_agree N J pr cN cc aN ae (rpr _ cu)
        (fun _ _ _ => Iff.rfl) X).mpr h⟩
  exact neq.symm ▸ rw

end IU13B2.Dyadic.InternalTree.Loom
