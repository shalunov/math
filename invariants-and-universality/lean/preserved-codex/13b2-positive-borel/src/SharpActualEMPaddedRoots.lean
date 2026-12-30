import SharpActualEMMountClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Only internally many nodes and operand positions are used. The
rank outside this interval is the empty ordinal. -/
def sharpEMPadded (V : ZFCModel.{0}) (e k : V.obj) : Prop :=
  ∃ b, V.mem b V.omega ∧
    (∀ t u v, sharpTagAt V e t u v → V.mem t (sharpTag V 8) ∧ V.mem u b ∧ V.mem v b) ∧
    ∀ i, V.mem i V.omega → ¬ V.mem i b → V.atPair k i V.empty

def sharpEMPaddedCodes (V : ZFCModel.{0}) (P C : V.obj) : Prop :=
  ∀ c, V.mem c C ↔ ∃ e k i,
    V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧ V.mem i V.omega ∧
    c = V.ordered (V.ordered e k) i ∧ sharpParserRanks V (sharpChildrenTags V) e k ∧
    sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧ sharpEMPadded V e k

private theorem emPaddedRank {b k : V.obj} (km : V.Map k V.omega V.omega) :
    ∃ k', V.Map k' V.omega V.omega ∧
      (∀ i y, V.mem i b → (V.atPair k i y ↔ V.atPair k' i y)) ∧
      ∀ i, V.mem i V.omega → ¬ V.mem i b → V.atPair k' i V.empty := by
  obtain ⟨l,r⟩ := V.relate V.omega V.omega (push b (push k (V.env V.empty)))
    (fun s => (V.mem (s 0) (s 2) ∧ V.atPair (s 3) (s 0) (s 1)) ∨
      (¬ V.mem (s 0) (s 2) ∧ s 1 = s 4)) (by int16410)
  change V.Rel V.omega V.omega l (fun i y =>
    (V.mem i b ∧ V.atPair k i y) ∨ (¬ V.mem i b ∧ y = V.empty)) at r
  obtain ⟨lm,_⟩ := r.map (fun i io => by
    by_cases ib : V.mem i b
    · exact ⟨_,(km.2 _ io).1,.inl ⟨ib,(km.2 _ io).2⟩,fun _ _ h =>
        h.elim (fun q => (map_at km q.2).symm) (fun q => (q.1 ib).elim)⟩
    · exact ⟨_,V.laws.infinity.1.1,.inr ⟨ib,rfl⟩,fun _ _ h =>
        h.elim (fun q => (ib q.1).elim) And.right⟩)
  refine ⟨l,lm,?_,fun i io ib => (r.2 _ _ io V.laws.infinity.1.1).mpr (.inr ⟨ib,rfl⟩)⟩
  intro i y ib
  constructor
  · intro ky
    obtain ⟨io,yo⟩ := pair_domain km ky
    exact (r.2 _ _ io yo).mpr (.inl ⟨ib,ky⟩)
  · intro ly
    obtain ⟨io,yo⟩ := pair_domain lm ly
    exact ((r.2 _ _ io yo).mp ly).elim And.right (fun q => (q.1 ib).elim)

/-- Rebuild the given bounded subdiagram in the ambient model even
when b is nonstandard. Neither e nor k has to belong to the hull. -/
theorem sharp_actual_em_padded_fingerprint
    {P e k i B b D : V.obj} (pairs : V.Product V.omega V.omega P)
    (em : V.Map e V.omega (V.power P)) (km : V.Map k V.omega V.omega)
    (rank : sharpParserRanks V (sharpChildrenTags V) e k)
    (grammar : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e)
    (fp : sharpSyntaxFingerprint V e i B b D) :
    ∃ e' k', V.Map e' V.omega (V.power P) ∧ V.Map k' V.omega V.omega ∧
      sharpParserRanks V (sharpChildrenTags V) e' k' ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e' ∧
      sharpEMPadded V e' k' ∧ sharpSyntaxFingerprint V e' i B b D := by
  obtain ⟨ib,bo,sub,read,grid⟩ := fp
  obtain ⟨e',me,rd⟩ := emCompiler_sharp_old_padded_tables D B P pairs
  obtain ⟨k',mk,agr,tail⟩ := emPaddedRank (b := b) km
  have sameRank (u x : V.obj) (ub : V.mem u B) :
      V.atPair k u x ↔ V.atPair k' u x := agr _ _ (sub _ ub)
  have got (t u v : V.obj) (h : sharpTagAt V e' t u v) :
      V.mem u B ∧ V.mem (V.ordered t (V.ordered u v)) D := by
    obtain ⟨to',uo,vo⟩ := emCompiler_sharp_tag_index_range pairs me h
    exact (rd t u v to' uo vo).mp h
  have read' (t u v : V.obj) (ub : V.mem u B) :
      sharpTagAt V e' t u v ↔ V.mem (V.ordered t (V.ordered u v)) D := by
    refine ⟨fun h => (got _ _ _ h).2,fun h => ?_⟩
    obtain ⟨to',uo,vo⟩ := emCompiler_sharp_tag_index_range pairs em ((read _ _ _ ub).mpr h)
    exact (rd t u v to' uo vo).mpr ⟨ub,h⟩
  have same (t u v : V.obj) (ub : V.mem u B) :
      sharpTagAt V e' t u v ↔ sharpTagAt V e t u v :=
    (read' _ _ _ ub).trans (read _ _ _ ub).symm
  have pad : sharpEMPadded V e' k' := by
    refine ⟨b,bo,?_,tail⟩
    intro t u v h
    obtain ⟨ub,q⟩ := got _ _ _ h
    exact ⟨(grid _ _ _ q).1,sub _ ub,(grid _ _ _ q).2.2.1⟩
  refine ⟨e',k',me,mk,?_,?_,pad,ib,bo,sub,read',grid⟩
  · intro t u v x y ht h ux vy
    obtain ⟨ub,record⟩ := got _ _ _ h
    have vb := (grid _ _ _ record).2.2.2 ht
    exact rank _ _ _ _ _ ht ((same _ _ _ ub).mp h)
      ((sameRank _ _ ub).mpr ux) ((sameRank _ _ vb).mpr vy)
  · constructor
    · intro t u v z ht a d
      have ub := (got _ _ _ a).1
      exact grammar.1 _ _ _ _ ht ((same _ _ _ ub).mp a) ((same _ _ _ ub).mp d)
    · intro u uo
      by_cases ub : V.mem u B
      · obtain ⟨m,hm,r⟩ := grammar.2 u uo
        exact ⟨m,hm,fun t to' => (exists_congr fun v => same t u v ub).trans (r _ to')⟩
      · exact ⟨V.empty,emCompiler_sharp_empty_mask V,fun t _ =>
          ⟨fun ⟨_,h⟩ => (ub (got _ _ _ h).1).elim,fun h => (V.laws.empty_spec _ h).elim⟩⟩

/-- Coverage of all legal rooted fingerprints by the restricted bank. -/
theorem sharp_actual_em_padded_roots {P C : V.obj}
    (p : V.Product V.omega V.omega P) (stock : sharpEMPaddedCodes V P C) :
    SharpEMParserRoots V C := by
  constructor
  · intro c cc
    obtain ⟨e,k,i,em,km,io,eq,r,g,pad⟩ := (stock _).mp cc
    exact ⟨P,e,k,i,p,em,km,io,eq,r,g,fun j jo =>
      (stock _).mpr ⟨e,k,j,em,km,jo,rfl,r,g,pad⟩⟩
  · intro Q e k i B b D q em km r g fp
    have eq := V.laws.ext Q P fun z => (q z).trans (p z).symm
    subst Q
    obtain ⟨e',k',me,mk,r',g',pad,fp'⟩ :=
      sharp_actual_em_padded_fingerprint p em km r g fp
    exact ⟨e',k',fp',fun j jb =>
      (stock _).mpr ⟨e',k',j,me,mk,V.omega_ord.1 _ fp.2.1 _ (fp.2.2.1 _ jb),rfl,r',g',pad⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
