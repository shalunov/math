import FactorReturn16410

/-! The row criterion in the signed non-shortening argument. A simple
right column together with a left value in either factor yields two
adjacent rows charged in the same factor, after at most one splice. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 19000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {B L R U : GroupCode M}
variable {n l r costs d e p v i : M.obj}

def Neighbors (L R : GroupCode M) (d e n l r costs : M.obj) : Prop :=
  ∃ i, M.mem i n ∧ M.mem (M.succ i) n ∧
    ((SameFactorCut M L d (M.app l i) (M.app r i) (M.app costs i) ∧
      SameFactorCut M L d (M.app l (M.succ i)) (M.app r (M.succ i)) (M.app costs (M.succ i))) ∨
     (SameFactorCut M R e (M.app l i) (M.app r i) (M.app costs i) ∧
      SameFactorCut M R e (M.app l (M.succ i)) (M.app r (M.succ i)) (M.app costs (M.succ i))))

theorem both_base_neighbors (JL : LiteralInclusion B L p) (JR : LiteralInclusion B R v)
    (same : Agrees M B.carrier d e p v)
    (hn : M.mem n M.omega) (long : M.mem M.one n)
    (P : MultipliableTape M L R d e n l r costs)
    (hi : M.mem i n) (x : M.mem (M.app l i) B.carrier) (y : M.mem (M.app r i) B.carrier) :
    Neighbors L R d e n l r costs := by
  have both : SameFactorCut M L d (M.app l i) (M.app r i) (M.app costs i) ∧
      SameFactorCut M R e (M.app l i) (M.app r i) (M.app costs i) := by
    have a (q : Radius M) := same _ _ x y q
    simp only [JL.read _ x,JL.read _ y,JR.read _ x,JR.read _ y] at a
    rcases P i hi with ⟨q,c,u,w,k⟩|⟨q,c,u,w,k⟩
    · exact ⟨⟨q,c,u,w,k⟩,⟨q,c,JR.sub _ x,JR.sub _ y,(a _).mp k⟩⟩
    exact ⟨⟨q,c,JL.sub _ x,JL.sub _ y,(a _).mpr k⟩,⟨q,c,u,w,k⟩⟩
  rcases M.pred i (budget_omega_down hn hi) with eq|⟨j,_,eq⟩
  · subst i
    refine ⟨_,hi,long,?_⟩
    exact (P _ long).imp (fun a => ⟨both.1,a⟩) (fun a => ⟨both.2,a⟩)
  subst i
  have jn := insertion_predecessor_row hn ((M.mem_succ _ _).mpr (.inl hi))
  exact ⟨j,jn,hi,(P _ jn).imp (fun a => ⟨a,both.1⟩) (fun a => ⟨a,both.2⟩)⟩

theorem reducible_or_base {A C D E f g h s : M.obj}
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (IB : LiteralInclusion Base.group T.group f)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (hn : M.mem n M.omega) (long : M.mem M.one n)
    (W : M.Map l n T.group.carrier) (P : WordScan T.group l n s)
    (C0 : MultipliableTape M S.group V.group d e n l r costs)
    (into : M.mem (M.app s n) S.group.carrier ∨ M.mem (M.app s n) V.group.carrier) :
    Neighbors S.group V.group d e n l r costs ∨ ∃ j, M.mem j n ∧ M.mem (M.app l j) Base.group.carrier := by
  apply Classical.byContradiction
  intro no
  have outside (j) (hj : M.mem j n) (h : M.mem (M.app l j) Base.group.carrier) : False :=
    no (.inr ⟨_,hj,h⟩)
  obtain ⟨tags,H⟩ := factor_tags (L := S.group) (R := V.group) (U := T.group) W (fun j hj => by
    exact (C0 j hj).imp (fun ⟨_,_,a,_⟩ => a) (fun ⟨_,_,a,_⟩ => a))
  have ov := signed_factor_overlap Base S V T ab IL.sub overlap
  have charged (j) (hj : M.mem j n) :
      (M.app tags j = M.empty ∧ SameFactorCut M S.group d (M.app l j) (M.app r j) (M.app costs j)) ∨
      (M.app tags j = M.one ∧ SameFactorCut M V.group e (M.app l j) (M.app r j) (M.app costs j)) := by
    rcases H.factor _ hj with ⟨z,a⟩|⟨o,a⟩
    · refine .inl ⟨z,(C0 j hj).resolve_right ?_⟩
      rintro ⟨_,_,b,_⟩
      exact outside _ hj (ov _ a b)
    · refine .inr ⟨o,(C0 j hj).resolve_left ?_⟩
      rintro ⟨_,_,b,_⟩
      exact outside _ hj (ov _ b a)
  refine long_alternation Base S V T ab cb db overlap IB IL IR hn long
    ⟨W,H.tagsMap,H.factor,?_,?_⟩ P into
  · intro j jn eq
    have h := insertion_predecessor_row hn ((M.mem_succ _ _).mpr (.inl jn))
    rcases charged _ h with ⟨z,c⟩|⟨o,c⟩ <;> rcases charged _ jn with ⟨z',c'⟩|⟨o',c'⟩
    · exact no (.inl ⟨j,h,jn,.inl ⟨c,c'⟩⟩)
    · exact M.succ_ne M.empty (o'.symm.trans (eq.symm.trans z))
    · exact M.succ_ne M.empty (o.symm.trans (eq.trans z'))
    exact no (.inl ⟨j,h,jn,.inr ⟨c,c'⟩⟩)
  · rintro j hj ⟨a,ha,hit⟩
    exact outside _ hj (((IB.read _ ha).symm.trans (map_at IB.embed.1.1 hit)) ▸ ha)

theorem simple_tape_neighbors {A C D E f g h Q N space parent depth paths lo hi val x s q old : M.obj}
    (Base : SignedGroupChart M A) (S : SignedGroupChart M C)
    (V : SignedGroupChart M D) (T : SignedGroupChart M E)
    (ab : M.sub A E) (cb : M.sub C E) (db : M.sub D E)
    (overlap : ∀ a, M.mem a C → M.mem a D → M.mem a A)
    (IB : LiteralInclusion Base.group T.group f)
    (JL : LiteralInclusion Base.group S.group p) (JR : LiteralInclusion Base.group V.group v)
    (IL : LiteralInclusion S.group T.group g) (IR : LiteralInclusion V.group T.group h)
    (DL : MetricCuts S.group d) (DR : MetricCuts V.group e)
    (same : Agrees M Base.group.carrier d e p v)
    (Qprod : M.Product M.omega M.omega Q) (hn : M.mem n M.omega) (long : M.mem M.one n)
    (H : PivotCoreState M Base.group S.group V.group T.group d e n Q N space parent depth paths lo hi val
      x T.group.id l r s q costs old)
    (simple : ∀ i, M.mem i n → M.mem (M.app r i) Base.group.carrier → M.app r i = T.group.id)
    (into : M.mem x S.group.carrier ∨ M.mem x V.group.carrier)
    (b : Radius M) (slack : ∀ a : Radius M, M.app old n = M.ordered a.num a.den → a.le b ∧ ¬b.le a) :
    ∃ pat ps charge totals, PivotCoreState M Base.group S.group V.group T.group d e n Q N space parent depth
      paths lo hi val x T.group.id l pat s ps charge totals ∧ Neighbors S.group V.group d e n l pat charge ∧
      Terminal M M.omega M.empty M.one n totals b.num b.den := by
  have tm : Terminal M M.omega M.empty M.one n old b.num b.den := by
    have nz := nonempty_set long
    obtain ⟨a,c⟩ := positive_code_radius (budget_terminal_positive hn nz H.budget)
    exact .inr ⟨nz,_,_,_,rfl,c ▸ (H.budget.graph.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2,
      radius_valid a,(compare_iff _ _).mpr (slack _ c).1⟩
  rcases reducible_or_base Base S V T ab cb db overlap IB IL IR hn long H.leftWord H.leftScan
      H.paired (H.leftValue.symm ▸ into) with near|⟨j,hj,u⟩
  · exact ⟨_,_,_,_,H,near,tm⟩
  by_cases z : M.app r j = T.group.id
  · have y : M.mem (M.app r j) Base.group.carrier := (z.trans (literal_unit IB).symm).symm ▸ Base.group.unit_mem
    exact ⟨_,_,_,_,H,both_base_neighbors JL JR same hn long H.paired hj u y,tm⟩
  have ov := signed_factor_overlap Base S V T ab IL.sub overlap
  obtain ⟨a,c,replace⟩ := pivot_away IB IL IR DL DR Qprod hn H simple ov hj z
  obtain ⟨_,_,_,_,H',eq,cost⟩ := replace b (slack a c).1 (slack a c).2
  exact ⟨_,_,_,_,H',both_base_neighbors JL JR same hn long H'.paired hj u (eq.symm ▸ u),cost⟩
end IU16410.DouchaMixed
