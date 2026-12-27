import FlaggedDescending16410

/-! Reduction to a genuine adjacent same-arm pair for a raw multipliable
tape, from the actual end values alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

structure FactorTape (L R U : GroupCode M) (Q d e x y n l r c p q u : M.obj) : Prop where
  left : M.Map l n U.carrier
  right : M.Map r n U.carrier
  cost : M.Map c n Q
  paired : MultipliableTape M L R d e n l r c
  scanL : WordScan U l n p
  scanR : WordScan U r n q
  totalL : M.app p n = x
  totalR : M.app q n = y
  tape : BudgetTape M c n Q u

theorem canonical_flags {n r A : M.obj} (B : M.obj) (R : M.Map r n A) :
    ∃ flags, M.Map flags n M.two ∧ Canonical M B flags n r := by
  obtain ⟨p,rel⟩ := M.relate n M.two (push r (push B (M.env M.empty)))
    (fun t => ∃ a, M.atPair (t 2) (t 0) a ∧
      ((t 1 = t 4 → M.mem a (t 3)) ∧ (M.mem a (t 3) → t 1 = t 4))) (by sets16410)
  change M.Rel n M.two p (fun i k => ∃ a, M.atPair r i a ∧
    ((k = M.empty → M.mem a B) ∧ (M.mem a B → k = M.empty))) at rel
  obtain ⟨f,F,h⟩ := select rel (fun i hi => by
    by_cases b : M.mem (M.app r i) B
    · exact ⟨M.empty,(M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))),
        _,(R.2 _ hi).2,fun _ => b,fun _ => rfl⟩
    exact ⟨M.one,(M.mem_succ _ _).mpr (.inr rfl),_,(R.2 _ hi).2,
      fun e => (M.succ_ne _ e).elim,fun m => (b m).elim⟩)
  refine ⟨f,F,?_⟩
  intro i hi
  obtain ⟨a,ia,fw,bw⟩ := h _ hi
  rw [map_at R ia]
  exact ⟨fw,bw⟩

theorem normalize_factor_tape {A C D E f g h d e p v Q n x l r c s q u : M.obj}
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ac : M.sub A C) (ad : M.sub A D) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (JL : LiteralInclusion Base.group S.group p) (JR : LiteralInclusion Base.group V.group v)
    (IB : LiteralInclusion Base.group T.group f)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v)
    (Qprod : M.Product M.omega M.omega Q) (hn : M.mem n M.omega) (long : M.mem M.one n)
    (H : FactorTape S.group V.group T.group Q d e x T.group.id n l r c s q u)
    (into : M.mem x S.group.carrier ∨ M.mem x V.group.carrier)
    (b : Radius M) (slack : ∀ a : Radius M, M.app u n = M.ordered a.num a.den → a.le b ∧ ¬b.le a) :
    ∃ l' r' c' s' q' u', FactorTape S.group V.group T.group Q d e x T.group.id n l' r' c' s' q' u' ∧
      Neighbors S.group V.group d e n l' r' c' ∧ Terminal M M.omega M.empty M.one n u' b.num b.den := by
  obtain ⟨flags,F,init⟩ := canonical_flags Base.group.carrier H.right
  obtain ⟨tags,W⟩ := factor_tags (L := S.group) (R := V.group) (U := T.group) H.right (fun i hi =>
    (H.paired i hi).imp (fun ⟨_,_,_,a,_⟩ => a) (fun ⟨_,_,_,a,_⟩ => a))
  obtain ⟨N,space,parent,depth,paths,lo,hi,value,tree,localLaw⟩ :=
    signed_balanced_evaluation_tree Base S V T ac ad cb db overlap hn W H.scanR F
      (fun i hi => (init i hi).mp) H.totalR
  have start : SlimStepState M Base.group S.group V.group T.group d e n flags c N space parent depth paths
      lo hi x T.group.id l r s q value :=
    ⟨H.left,H.right,H.scanL,H.scanR,tree,localLaw,H.paired,H.totalL,H.totalR⟩
  obtain ⟨_,_,_,_,_,canonical,state,slim⟩ :=
    flagged_descending IB IL IR JL.sub JR.sub DL DR hn F H.cost init start
  obtain ⟨_,_,_,_,_,next,values,_,simple⟩ :=
    slim_to_simple_signed IB IL IR JL.sub JR.sub DL DR hn F H.cost state canonical
  have core := pivot_core_of_slim_step next (fun t ht => (values _ ht).trans (slim _ ht)) H.cost H.tape
  obtain ⟨_,_,_,_,final,near,budget⟩ := simple_tape_neighbors Base S V T (fun i a => cb _ (ac i a))
    cb db overlap IB JL JR IL IR DL DR same Qprod hn long core simple into b slack
  exact ⟨_,_,_,_,_,_,⟨final.leftWord,final.rightWord,final.costMap,final.paired,final.leftScan,
    final.rightScan,final.leftValue,final.rightValue,final.budget⟩,near,budget⟩
end IU16410.DouchaMixed
