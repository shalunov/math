import SharpActualRankCodeCarrier

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "D" => M.app H κ

private theorem moved_first_components {c : (V).obj} {e k i g : M.obj}
    (gdef : g = M.ordered e k) (cdef : c.val = M.ordered g i) :
    M.mem e D ∧ M.mem k D ∧ M.mem i D ∧ M.mem g D := by
  have r : M.mem (M.ordered g i) D := cdef ▸ c.property
  obtain ⟨hg,hi⟩ := sharp_actual_rank_ordered_components h v r
  have r' : M.mem (M.ordered e k) D := gdef ▸ hg
  obtain ⟨he,hk⟩ := sharp_actual_rank_ordered_components h v r'
  exact ⟨he,hk,hi,hg⟩

theorem sharp_actual_rank_original_root_read (t c j : (V).obj) :
    sharpRootRead V t c j ↔ sharpRootRead M t.val c.val j.val := by
  constructor
  · rintro ⟨e,k,i,g,ge,ce,read⟩
    exact ⟨e.val,k.val,i.val,g.val,congrArg Subtype.val ge,congrArg Subtype.val ce,
      (sharp_actual_rank_tag_read h v e t i j).mp read⟩
  · rintro ⟨e,k,i,g,ge,ce,read⟩
    obtain ⟨er,kr,ir,gr⟩ := moved_first_components h v ge ce
    let e' : (V).obj := ⟨e,er⟩
    let k' : (V).obj := ⟨k,kr⟩
    let i' : (V).obj := ⟨i,ir⟩
    let g' : (V).obj := ⟨g,gr⟩
    exact ⟨e',k',i',g',Subtype.ext ge,Subtype.ext ce,
      (sharp_actual_rank_tag_read h v e' t i' j).mpr read⟩

theorem sharp_actual_rank_original_child_read (t c d : (V).obj) :
    sharpChildRead V t c d ↔ sharpChildRead M t.val c.val d.val := by
  constructor
  · rintro ⟨e,k,i,j,g,ge,ce,de,read⟩
    exact ⟨e.val,k.val,i.val,j.val,g.val,congrArg Subtype.val ge,congrArg Subtype.val ce,
      congrArg Subtype.val de,(sharp_actual_rank_tag_read h v e t i j).mp read⟩
  · rintro ⟨e,k,i,j,g,ge,ce,de,read⟩
    obtain ⟨er,kr,ir,gr⟩ := moved_first_components h v ge ce
    have jr := (sharp_actual_rank_ordered_components h v (de ▸ d.property)).2
    let e' : (V).obj := ⟨e,er⟩
    let k' : (V).obj := ⟨k,kr⟩
    let i' : (V).obj := ⟨i,ir⟩
    let j' : (V).obj := ⟨j,jr⟩
    let g' : (V).obj := ⟨g,gr⟩
    exact ⟨e',k',i',j',g',Subtype.ext ge,Subtype.ext ce,Subtype.ext de,
      (sharp_actual_rank_tag_read h v e' t i' j').mpr read⟩

/-- Any literal rank relation with pointwise absolute column reads
is exactly the corresponding ambient typed relation. -/
theorem sharp_actual_rank_relation (X Y R : (V).obj)
    {reads : (V).obj → (V).obj → Prop} {larger : M.obj → M.obj → Prop}
    (abs : ∀ a b, (V).mem a X → (V).mem b Y → (reads a b ↔ larger a.val b.val))
    (r : (V).Rel X Y R reads) : M.Rel X.val Y.val R.val larger := by
  constructor
  · intro p hp
    let p' : (V).obj := ⟨p,sharp_actual_rank_member h v R hp⟩
    obtain ⟨a,b,ha,hb,e⟩ := r.1 p' hp
    exact ⟨a.val,b.val,ha,hb,congrArg Subtype.val e⟩
  · intro a b ha hb
    let a' : (V).obj := ⟨a,sharp_actual_rank_member h v X ha⟩
    let b' : (V).obj := ⟨b,sharp_actual_rank_member h v Y hb⟩
    exact (r.2 a' b' ha hb).trans (abs a' b' ha hb)

/-- The entire rank-model parser is quite literally the ambient parser
on the same code stock and the eight original grammar read relations.
No standard-formula gloss and no supplied ambient interpretation. -/
theorem sharp_actual_rank_literal_syntax
    (P C EL ER ML MR A L R B : (V).obj)
    (syn : sharpLiteralSyntax V P C EL ER ML MR A L R B) :
    sharpLiteralSyntax M P.val C.val EL.val ER.val ML.val MR.val A.val L.val R.val B.val := by
  obtain ⟨p,code,el,er,ml,mr,a,l,r,b⟩ := syn
  have atom (tag X : (V).obj) (hx : (V).Rel C (V).omega X (sharpRootRead V tag)) :
      M.Rel C.val M.omega X.val (sharpRootRead M tag.val) :=
    sharp_actual_rank_relation h v C (V).omega X
      (fun c j _ _ => sharp_actual_rank_original_root_read h v tag c j) hx
  have child (tag X : (V).obj) (hx : (V).Rel C C X (sharpChildRead V tag)) :
      M.Rel C.val C.val X.val (sharpChildRead M tag.val) :=
    sharp_actual_rank_relation h v C C X
      (fun c d _ _ => sharp_actual_rank_original_child_read h v tag c d) hx
  exact ⟨(sharp_actual_rank_product h v (V).omega (V).omega P).mp p,
    sharp_actual_rank_literal_code_stock h v P C code,
    atom _ _ el,atom _ _ er,atom _ _ ml,atom _ _ mr,atom _ _ a,
    child _ _ l,child _ _ r,child _ _ b⟩

end IU13B2.Dyadic.InternalTree.Loom
