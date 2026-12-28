import IU4102HiddenKeyDigits
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage
open IU4101LookupBank IU4101RankLabelledDemands IU4101FirstSuccessorRestriction IU4101FiniteRenderBorel
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000

namespace Hidden
open IU4101RenderVectors

theorem collect_both {f g : M.obj → N M → N M} (df : Internal f) (dg : Internal g)
    {d t : M.obj} {a b n m : N M}
    (len : lo (IU4101RenderVectors.collect f d a n) = lo (IU4101RenderVectors.collect g t b m))
    (each : ∀ j, j < lo (IU4101RenderVectors.collect f d a n) →
      look (IU4101RenderVectors.collect f d a n) j = look (IU4101RenderVectors.collect g t b m) j) :
    IU4101RenderVectors.collect f d a n = IU4101RenderVectors.collect g t b m := by
  rw [collect_length df,collect_length dg] at len
  subst m
  rw [collect_length df] at each
  let R (k : N M) := k ≤ n →
    IU4101RenderVectors.collect f d a k = IU4101RenderVectors.collect g t b k
  have code : D (base M) (fun x => R (asN M x)) := by
    let i := Num.norm (V.root M)
    exact ((i.eq (Num.const n)).or (i.lt (Num.const n))).imp
      ((IU4101RenderVectors.collect_code df (V.const d) (Num.const a) i).eq
        (IU4101RenderVectors.collect_code dg (V.const t) (Num.const b) i))
  apply D.ind (r:=R) code _ _ n (IU823FO.refl _)
  · intro _
    rw [IU4101RenderVectors.collect_zero df,IU4101RenderVectors.collect_zero dg]
  intro j ih le
  have hit := Sle.mp le
  have h := each _ hit
  rw [collect_read df _ _ _ _ hit,collect_read dg _ _ _ _ hit] at h
  rw [IU4101RenderVectors.collect_succ df,IU4101RenderVectors.collect_succ dg,ih (.inr hit),h]


variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}
variable {a b u z j : N M}

def selected (s : Setting M) (d : M.obj) (u q U : N M) :=
  filterIndex s.P s.B s.C s.E d u U (triples q)

theorem selected_read (d : M.obj) (u q U j : N M) :
    (∃ l, l < lo (selected s d u q U) ∧ look (selected s d u q U) l = j) ↔
    j < lo (triples q) ∧ Seen s.P s.B s.C s.E d u U (triples q) j :=
  member_positions (seen_test s d u U q) _ _

theorem selected_constant (d : M.obj) (u q c U n : N M) :
    selected s d u (refill q c n) U = selected s d u q U := by
  unfold selected filterIndex
  rw [(refilled q c n).2.2.2.2.2]
  apply positions_congr_inside (seen_test s _ _ _ _) (seen_test s _ _ _ _)
  intro j hj
  have key : lo (look (triples (refill q c n)) j) = lo (look (triples q) j) :=
    (refilled_row q c n hj).1
  simp only [IU4101RecordKeyFilter.Seen,keyAt,key]

def renderTag (s : Setting M) (d : M.obj) (u z q c U j : N M) :=
  cp (keyPlaces s d u U (lo (oldTriple q j)))
    (cp (tagNumber q c j) (render s d u z U (hi (hi (oldTriple q j)))))

def tagged (s : Setting M) (d : M.obj) (u z q c U : N M) :=
  let w := selected s d u q U
  tab (lo w) (fun j => renderTag s d u z q c U (look w j))

theorem selected_code (d : M.obj) (u q : N M) {v : Γ → N M} (dv : Num A v) :
    Num A (fun t => selected s d u q (v t)) :=
  filter_index_code s.P s.B s.C s.E (V.const d) (Num.const u) dv (Num.const _)

theorem render_tag_code (d : M.obj) (u z q c : N M) {v j : Γ → N M} (dv : Num A v) (dj : Num A j) :
    Num A (fun t => renderTag s d u z q c (v t) (j t)) :=
  let r := old_triple_code (Num.const q) dj
  let k := key_positions_code s.P s.B s.C s.E (V.const d) ((Num.const u).cp (dv.cp r.lo))
  let w := word_render_code s.P s.T s.B s.C s.E (V.const d)
    ((Num.const u).cp ((Num.const z).cp (dv.cp r.hi.hi)))
  k.cp ((tag_code (Num.const q) (Num.const c) dj).cp w)

theorem tagged_code (d : M.obj) (u z q c : N M) {v : Γ → N M} (dv : Num A v) :
    Num A (fun t => tagged s d u z q c (v t)) :=
  let w := selected_code s d u q dv
  w.lo.tab (render_tag_code s d u z q c dv.up (w.up.look (Num.norm (V.last A))))

theorem refilled_read (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z)
    (d : M.obj) (c U n : N M) :
    let w := selected s d u a U
    let out := rowsOf s d (refill a c n) U
    lo out = lo w ∧ ∀ j, j < lo w →
      look out j = renderCell n (renderTag s d u z a c U (look w j)) := by
  obtain ⟨ms,mr,_⟩ := refilled a c n
  have read := rows_read s au (ms.trans sr) (mr.trans rr) d U
  have eq := selected_constant s d u a c U n
  unfold selected at eq
  rw [eq] at read
  intro w out
  refine ⟨read.1,?_⟩
  intro j hj
  have old := ((selected_read s d u a U _).mp ⟨j,hj,rfl⟩).1
  obtain ⟨x,y,z'⟩ := refilled_row a c n old
  rw [show look out j = displayedRow s d u z U (refill a c n) (look w j) from read.2 _ hj]
  simp only [w,displayedRow,renderCell,renderTag,lo_cp,hi_cp,x,y,z']

theorem refilled_rows (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z)
    (d : M.obj) (c U n : N M) :
    rowsOf s d (refill a c n) U = evalDown n (tagged s d u z a c U) := by
  let w := selected s d u a U
  let t := tagged s d u z a c U
  have len : lo t = lo w := lo_tab _ _
  have f := refilled_read s au sr rr d c U n
  apply collect_both (render_triple_code s.P s.T s.B s.C s.E) cell_code
  · rw [collect_length cell_code]
    exact f.1.trans len.symm
  change ∀ j, j < lo (rowsOf s d (refill a c n) U) →
    look (rowsOf s d (refill a c n) U) j = look (evalDown n t) j
  rw [f.1]
  intro j hj
  have tag : look t j = renderTag s d u z a c U (look w j) := look_tab (a:=fun i => renderTag s d u z a c U (look w i))
    (graph_exists (render_tag_code s d u z a c (Num.const U)
      ((Num.const w).look (Num.norm (V.root M))))) hj
  rw [f.2 j hj,evalDown,collect_read cell_code _ _ _ _ (len.symm ▸ hj)]
  simp only [collectCell,lo_cp,hi_cp,tag]
  rfl

def lower (s : Setting M) (d : M.obj) (u z a c L : N M) :=
  down z (lo L) (integer a) (parentAt s d u z a (hi L))
    (render s d u z (hi L) (main a)) (tagged s d u z a c (hi L))

theorem lower_code (d : M.obj) (u z a c : N M) {L : Γ → N M} (dl : Num A L) :
    Num A (fun t => lower s d u z a c (L t)) := by
  let r (w : N M) := word_render_code s.P s.T s.B s.C s.E (V.const d)
    ((Num.const u).cp ((Num.const z).cp (dl.hi.cp (Num.const w))))
  have p : Num A (fun t => parentAt s d u z a (hi (L t))) :=
    Num.cond ((Num.const (lo (parentPart a))).eq (Num.const 0)) (Num.const (cp 0 0))
      ((Num.const 1).cp ((Num.const (parentLabel a)).cp (r (liftedParent s.P a))))
  exact (Num.const 0).cp ((Num.const z).cp (dl.lo.cp ((Num.const (integer a)).cp
    (p.cp ((r (main a)).cp (tagged_code s d u z a c dl.hi))))))

theorem eval_lower (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z)
    (d : M.obj) (c L n : N M) :
    eval n (lower s d u z a c L) = edgeWord z (lo L)
      (restriction s.P s.T s.B s.C s.E d (withTests (refill a c n) (hi L))) := by
  obtain ⟨ms,mr,pa,sc,mn,_⟩ := refilled a c n
  rw [lower,eval_down,fields_trial s (ms.trans sr) (mr.trans rr),sc,mn,refilled_rows s au sr rr]
  simp only [parentAt,parentLabel,liftedParent,parentWord,parentRank,pa,mr]

end Hidden
#print axioms Hidden.refilled_rows
#print axioms Hidden.lower_code
#print axioms Hidden.eval_lower
end IU4102PreparedSplit
