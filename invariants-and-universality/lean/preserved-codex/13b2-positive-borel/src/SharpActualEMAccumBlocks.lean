import SharpActualEMDepthBase
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {H : V.obj → Prop} {d k F X t l y : V.obj}

/-- The union of the values of F strictly before position l. -/
private def emAccumRow (V : ZFCModel.{0}) (F l y : V.obj) : Prop :=
  ∀ b, V.mem b y ↔ ∃ h x, V.mem h l ∧ V.atPair F h x ∧ V.mem b x

private theorem emAccumRowExists (fm : V.Map F d X) (ot : V.Ordinal t)
    (bound : ∀ h, V.mem h d → V.mem (V.app F h) t) (ld : V.sub l d) :
    ∃ y, V.mem y (V.power t) ∧ emAccumRow V F l y := by
  obtain ⟨y,cut⟩ := V.cut t (push F (V.env l))
    (fun s => ∃ h x, V.mem h (s 2) ∧ V.atPair (s 1) h x ∧ V.mem (s 0) x) (by int16410)
  change ∀ b, V.mem b y ↔ V.mem b t ∧
    ∃ h x, V.mem h l ∧ V.atPair F h x ∧ V.mem b x at cut
  refine ⟨y,(V.laws.power_spec _ _).mpr (fun b by' => ((cut b).mp by').1),fun b => ?_⟩
  refine ⟨fun by' => ((cut b).mp by').2,fun h => (cut _).mpr ⟨?_,h⟩⟩
  obtain ⟨q,x,ql,qx,bx⟩ := h
  exact ot.1 _ (bound _ (ld _ ql)) _ (map_at fm qx ▸ bx)

private theorem emAccumRowFacts (ord : ∀ i, H i → V.Ordinal i)
    (fm : V.Map F d X)
    (pts : ∀ h, V.mem h d → H (V.app F h) ∧ V.mem V.omega (V.app F h) ∧ V.mem k (V.app F h))
    (inc : ∀ h m, V.mem h d → V.mem m d → V.mem h m → V.mem (V.app F h) (V.app F m))
    (ld : V.sub l d) (zero : V.mem V.empty l)
    (lim : ∀ h, V.mem h l → ∃ m, V.mem m l ∧ V.mem h m) (row : emAccumRow V F l y) :
    sharpEMAccum V H y ∧ V.mem k y ∧ ∀ h, V.mem h l → V.mem (V.app F h) y := by
  have below (h) (hl : V.mem h l) : V.mem (V.app F h) y := by
    obtain ⟨m,ml,hm⟩ := lim h hl
    exact (row _).mpr ⟨m,_,ml,(fm.2 _ (ld _ ml)).2,inc _ _ (ld _ hl) (ld _ ml) hm⟩
  have cof (b) (by' : V.mem b y) : ∃ x, H x ∧ V.mem b x ∧ V.mem x y := by
    obtain ⟨h,x,hl,hx,bx⟩ := (row _).mp by'
    rw [← map_at fm hx] at bx
    exact ⟨_,(pts _ (ld _ hl)).1,bx,below _ hl⟩
  have member (b) (by' : V.mem b y) : V.Ordinal b := by
    obtain ⟨x,hx,bx,_⟩ := cof b by'
    exact ord_mem (ord _ hx) bx
  have oy : V.Ordinal y := by
    refine ⟨?_,fun b by' => (member _ by').1,
      fun b c by' cy => sharp_actual_em_receiver_compare (member _ by') (member _ cy)⟩
    intro b by' c cb
    obtain ⟨h,x,hl,hx,bx⟩ := (row _).mp by'
    have ox : V.Ordinal x := map_at fm hx ▸ ord _ (pts _ (ld _ hl)).1
    exact (row _).mpr ⟨h,x,hl,hx,ox.1 _ bx _ cb⟩
  obtain ⟨_,w,z⟩ := pts _ (ld _ zero)
  exact ⟨⟨oy,oy.1 _ (below _ zero) _ w,cof⟩,oy.1 _ (below _ zero) _ z,below⟩

private theorem emAccumHeight (V : ZFCModel.{0}) {k : V.obj} (ok : V.Ordinal k) :
    ∃ r, V.Ordinal r ∧ V.mem V.omega r ∧ V.mem k r :=
  sharp_actual_em_receiver_above_two (J := V.Ordinal) (fun _ o => o)
    (fun a oa => ⟨V.succ a,sharp_em_succ_ordinal oa,(V.mem_succ _ _).mpr (.inr rfl)⟩)
    V.omega_ord ok

/-- First obtain arbitrarily high limit indices using the unions of
internal omega blocks. Only the class of indices needs a definition. -/
private theorem emAccumIndices (ord : ∀ i, H i → V.Ordinal i) (blocks : longBlocks V H) :
    longBlocks V (fun l => V.Ordinal l ∧ ∀ h, V.mem h l → ∃ m, V.mem m l ∧ V.mem h m) := by
  refine sharp_actual_em_unbounded_blocks
    ⟨fun _ l => V.Ordinal l ∧ ∀ h, V.mem h l → ∃ m, V.mem m l ∧ V.mem h m,
      V.empty,?_,fun _ => Iff.rfl⟩ (fun _ h => h.1) ?_
  · intro _ _
    unfold Sets.Ordinal Sets.isTrans Sets.sub
    int16410
  intro k ok
  obtain ⟨r,orr,wr,kr⟩ := emAccumHeight V ok
  obtain ⟨t,ot,_,F,X,fm,pts,inc⟩ := sharp_actual_em_interval ord blocks V.omega_ord orr
  have idw : V.sub V.omega V.omega := fun _ h => h
  obtain ⟨y,_,row⟩ := emAccumRowExists fm ot (fun h hw => (pts h hw).2.2) idw
  have high (h) (hw : V.mem h V.omega) := (ord _ (pts h hw).1).1 _ (pts h hw).2.1
  obtain ⟨⟨oy,_,cof⟩,ky,_⟩ := emAccumRowFacts ord fm
    (fun h hw => ⟨(pts h hw).1,high h hw _ wr,high h hw _ kr⟩) inc idw V.laws.infinity.1.1
    (fun h hw => ⟨_,V.laws.infinity.1.2 _ hw,(V.mem_succ _ _).mpr (.inr rfl)⟩) row
  refine ⟨y,⟨oy,?_⟩,ky⟩
  intro b by'
  obtain ⟨x,_,bx,xy⟩ := cof b by'
  exact ⟨x,xy,bx⟩

/-- Take the suprema of initial segments of a single H-block at a
strictly increasing internal list of limit positions. The graph uses
only the two block maps, so H may be an arbitrary external predicate. -/
theorem sharp_actual_em_accum_blocks {V : ZFCModel.{0}} {H : V.obj → Prop}
    (ord : ∀ i, H i → V.Ordinal i) (blocks : longBlocks V H) :
    longBlocks V (sharpEMAccum V H) := by
  intro d k od ok
  obtain ⟨D,oD,_,E,W,em,indices,rise⟩ := sharp_actual_em_interval
    (fun _ h => h.1) (emAccumIndices ord blocks) od V.omega_ord
  obtain ⟨r,orr,wr,kr⟩ := emAccumHeight V ok
  obtain ⟨t,ot,_,F,X,fm,pts,inc⟩ := sharp_actual_em_interval ord blocks oD orr
  have inside (i) (id' : V.mem i d) := (indices i id').2.2
  have sub (i) (id' : V.mem i d) : V.sub (V.app E i) D := oD.1 _ (inside i id')
  obtain ⟨R,rel⟩ := V.relate d (V.power t) (push E (V.env F))
    (fun s => ∀ l, V.atPair (s 2) (s 0) l → emAccumRow V (s 3) l (s 1))
    (by unfold emAccumRow; int16410)
  change V.Rel d (V.power t) R (fun i y => ∀ l, V.atPair E i l → emAccumRow V F l y) at rel
  obtain ⟨G,gm,read⟩ := select rel (fun i id' => by
    obtain ⟨y,yt,row⟩ := emAccumRowExists fm ot (fun h hd => (pts h hd).2.2) (sub i id')
    exact ⟨y,yt,fun l il => map_at em il ▸ row⟩)
  have row (i) (id' : V.mem i d) := read i id' _ (em.2 _ id').2
  have high (h) (hd : V.mem h D) := (ord _ (pts h hd).1).1 _ (pts h hd).2.1
  have facts (i) (id' : V.mem i d) := emAccumRowFacts ord fm
    (fun h hd => ⟨(pts h hd).1,high h hd _ wr,high h hd _ kr⟩) inc (sub i id')
    ((indices i id').1.1.1 _ (indices i id').2.1 _ V.laws.infinity.1.1)
    (indices i id').1.2 (row i id')
  refine ⟨G,_,gm,fun i id' => ⟨(facts i id').1,(facts i id').2.1⟩,?_⟩
  intro i j id' jd ij
  have hi := inside i id'
  have ofi := ord _ (pts _ hi).1
  have le : V.sub (V.app G i) (V.app F (V.app E i)) := by
    intro b bi
    obtain ⟨h,x,hl,hx,bx⟩ := (row i id' _).mp bi
    rw [← map_at fm hx] at bx
    exact ofi.1 _ (inc _ _ (sub _ id' _ hl) hi hl) _ bx
  have lt := (facts j jd).2.2 _ (rise _ _ id' jd ij)
  rcases sharp_em_transitive_subordinal (facts i id').1.1.1 ofi le with e|m
  · exact e.symm ▸ lt
  · exact (facts j jd).1.1.1 _ lt _ m

end IU13B2.Dyadic.InternalTree.Loom
