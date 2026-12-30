import SharpActualEMTupleImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B γ w i b v z : V.obj}

/-- A set X of points varying in one chosen position z of an ordinal
context of length v. All the other positions are held fixed. Its
sections at the listed cuts have literally the same truth values. -/
structure SharpEMContext (V : ZFCModel.{0}) (B : V.obj) (P : V.obj → Prop)
    (i b v z u K d X : V.obj) : Prop where
  height : V.Ordinal u
  bound : V.mem b u
  anchor : V.mem i u
  level : relativeLast V (sharpMarkedDefBase V B) u K
  points : ∀ x, V.mem x X → P x ∧ V.mem i x ∧ V.mem b x ∧ V.mem x u
  blocks : longBlocks V (fun j => (P j ∧ sharpEMCutSlice V B K j d) ∧ V.mem u j)
  sections : ∀ x y, V.mem x X → V.mem y X →
    ∃ s t, V.app s z = x ∧ V.app t z = y ∧ (∀ h, V.mem h v → h ≠ z → V.app s h = V.app t h) ∧
      ∀ j U O C E S, V.mem u j → sharpEMCutSlice V B K j d → sharpEMCutFrame V B j U O C E S →
        sharpEMFrameLater V U (fun h => P h ∧ V.mem h j) i v s ∧
        sharpEMFrameLater V U (fun h => P h ∧ V.mem h j) i v t ∧
        sharpEMTupleAgreement V B i v U C S s t

/-- Choose one common slice after fixing a long moving family but before
selecting the homogeneous fiber. This gives a common subclass of actual
point cuts for the entire fiber. No access to the generating caps is used. -/
theorem SharpEMCandidateFacts.context (h : SharpEMCandidateFacts V B γ w)
    (pi : sharpEMWordPoint V B w i) (ob : V.Ordinal b)
    (ov : V.Ordinal v) (zv : V.mem z v) (L : V.obj) :
    ∃ u K d X, (¬ V.AtMost X L) ∧ SharpEMContext V B (sharpEMWordPoint V B w) i b v z u K d X := by
  let P := sharpEMWordPoint V B w
  have ord (j : V.obj) (pj : P j) : V.Ordinal j ∧ V.mem γ j :=
    ⟨(h.points _ pj).1,(h.points _ pj).2.1⟩
  obtain ⟨G⟩ := sharp_actual_em_decoder V
  obtain ⟨δ,oδ,repeat'⟩ := sharp_actual_em_tuple_repeat V B i v G.C L
  obtain ⟨u,F,D,ou,bu,iu,fm,rows,step⟩ := sharp_actual_em_tuple_block ord h.blocks pi ov zv oδ ob
  obtain ⟨K,level,tr,bk,uk,_⟩ := sharp_actual_em_history_level h.mark ou (ou.1 _ iu _ (ord _ pi).2)
  obtain ⟨d,blocks,_⟩ := h.refine ou level
  have ik := uk i iu
  have later (r : V.obj) (rd : V.mem r δ) :=
    sharp_actual_em_later_cut (rows r rd).1 (show V.sub u u from fun _ p => p) uk
  obtain ⟨T,A,large,cls⟩ := repeat' K d F D tr bk ik fm (fun _ rd => (later _ rd).1)
  obtain ⟨X,big,img⟩ := sharp_actual_em_tuple_image oδ fm zv large (fun _ ra => (cls _ ra).1)
    (fun _ rd => (rows _ rd).1.1) (fun _ _ rd td e => (step _ _ rd td e).1)
  refine ⟨u,K,d,X,big,ou,bu,iu,level,?_,
    sharp_actual_em_high_blocks (fun _ p => (ord _ p.1).1) blocks ou,?_⟩
  · intro x xx
    obtain ⟨r,ra,rfl⟩ := (img _).mp xx
    obtain ⟨l,high⟩ := rows _ (cls _ ra).1
    exact ⟨(l.2.1 z zv).1.1,(high z zv).1,(high z zv).2,(l.2.1 z zv).1.2⟩
  intro x y xx yx
  obtain ⟨r,ra,rfl⟩ := (img _).mp xx
  obtain ⟨t,ta,rfl⟩ := (img _).mp yx
  obtain ⟨rd,hr⟩ := cls _ ra
  obtain ⟨td,ht⟩ := cls _ ta
  refine ⟨V.app F r,V.app F t,rfl,rfl,?_,?_⟩
  · intro a av ne
    rcases oδ.2.2 _ _ rd td with rfl|rt|ts
    · rfl
    · exact (step _ _ rd td rt).2 a av ne
    · exact ((step _ _ td rd ts).2 a av ne).symm
  intro j U O C E S uj slice cut
  have oj := cut.1.1
  have sub := oj.1 _ uj
  obtain ⟨_,_,ju,_⟩ := sharp_actual_em_history_mark h.mark oj
    (sub _ (ou.1 _ iu _ (ord _ pi).2)) (sharp_actual_em_order_last cut.1.2)
  have a := sharp_actual_em_tuple_sections fm (later _ rd) (later _ td) hr ht
  exact ⟨sharp_actual_em_later_cut (rows _ rd).1 sub ju,
    sharp_actual_em_later_cut (rows _ td).1 sub ju,
    sharp_actual_em_tuple_lift G bk (tr _ ik) (later _ rd).1 (later _ td).1 a slice cut⟩

end IU13B2.Dyadic.InternalTree.Loom
