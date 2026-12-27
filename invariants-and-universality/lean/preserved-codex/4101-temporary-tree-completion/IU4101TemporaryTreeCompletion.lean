import IU4101ActualAddressDepth

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FrozenAncestors IU4101SingleMatching IU4101SingleTreeDock
open IU4101FiniteTreeExtension IU4101OrderedTemporaryCompletion IU4101ActualAddressDepth
open IU4101FreeSlotAction IU4101ConeSupport IU4102.Native Classical
noncomputable section
namespace IU4101TemporaryTreeCompletion
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 90000000
set_option maxRecDepth 19000

def sorted (P : RawPlan M) (L : M.obj) (w : N M) := IU4101DepthSort.sort (key P L) w

theorem sorted_meets (P : RawPlan M) (L : M.obj) (w p q : N M) :
    Meets (sorted P L w) p q ↔ Meets w p q :=
  (IU4101DepthSort.actual_sorted_roster (key_code P L) w).2 (cp p q)

theorem depth_comparison (P : RawPlan M) (L : M.obj) (w : N M) {i j p q s t : N M}
    (ij : i < j) (jw : j < lo (sorted P L w))
    (pEq : look (sorted P L w) i = cp p q) (sEq : look (sorted P L w) j = cp s t) :
    depth P.a L (rank P.I (lo p)) ≤ depth P.a L (rank P.I (lo s)) := by
  have h := (IU4101DepthSort.actual_sorted_roster (key_code P L) w).1 i j ij jw
  change key P L (look (sorted P L w) i) ≤ key P L (look (sorted P L w) j) at h
  rw [pEq,sEq,key,lo_cp,key,lo_cp] at h
  exact h

theorem earlier_match {P : RawPlan M} {L : M.obj} {w j p q s t : N M}
    (_jw : j < lo (sorted P L w)) (pq : look (sorted P L w) j = cp p q)
    (st : Meets w s t) (earlier : depth P.a L (rank P.I (lo s)) < depth P.a L (rank P.I (lo p))) :
    Meets (take (sorted P L w) j) s t := by
  obtain ⟨i,iw,eq⟩ := (sorted_meets P L w s t).mpr st
  have ij : i < j := by
    rcases IU823FO.total i j with (same|lt)|gt
    · have e := (cp_inj ((same ▸ eq).symm.trans pq)).1
      exact (ne_of_lt earlier (congrArg (fun n => depth P.a L (rank P.I (lo n))) e)).elim
    · exact lt
    · exact (nlt (depth_comparison P L w gt iw pq eq) earlier).elim
  exact (take_meets _ _ _ _).mpr ⟨i,ij,eq⟩

def ClosedShape (P : RawPlan M) (L W : M.obj) (w : N M) :=
  Shape P.a L W P.I w ∧ TargetClosed P L W w ∧
    ∀ p q, Meets w p q → active P (lo p)

theorem early_closed {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {w : N M} (shape : ClosedShape P L W w)
    {j : N M} (jw : j ≤ lo (sorted P L w)) :
    TargetClosed P L W (take (sorted P L w) j) := by
  intro p q pq i ia ip u ua n h b ha nh desc
  obtain ⟨k,kj,ke⟩ := (take_meets _ _ _ _).mp pq
  have kw : k < lo (sorted P L w) := tll kj jw
  have old := (sorted_meets P L w p q).mp ⟨k,kw,ke⟩
  have same := shape.1.2.1 p q old
  have ri := (active_read (P:=P) ip).1
  rcases descend_cases trees ua nh desc with less|⟨sameI,sameB⟩
  · obtain ⟨f,fm⟩ := shape.2.1 p q old i ia ip u ua n h b ha nh desc
    have lf : lo f = h := (shape.1.2.1 f _ fm).trans (lo_cp _ _)
    have hD := depth_read trees ua nh
    have less' : depth P.a L (rank P.I (lo f)) < depth P.a L (rank P.I (lo p)) := by
      rwa [lf,hD,ri]
    obtain ⟨m,mk,me⟩ := (take_meets _ _ _ _).mp (earlier_match kw ke fm less')
    exact ⟨f,(take_meets _ _ _ _).mpr ⟨m,IU823FO.trans mk kj,me⟩⟩
  · have eh : lo p = h := N.ext (IU4103.unique P.index (sameI ▸ ip) ha)
    have eqQ : q = cp h b := (IU4101DenseMixed.pair_split q).symm.trans (by rw [same.symm,eh,sameB])
    exact ⟨p,eqQ ▸ pq⟩

theorem shape_orders {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {w : N M} (shape : ClosedShape P L W w) : Ordered P L W (sorted P L w) := by
  intro j jw
  let old := take (sorted P L w) j
  let p := lo (look (sorted P L w) j)
  let q := hi (look (sorted P L w) j)
  have pq : look (sorted P L w) j = cp p q := (IU4101DenseMixed.pair_split _).symm
  have whole : Meets w p q := (sorted_meets P L w p q).mp ⟨j,jw,pq⟩
  have same := shape.1.2.1 p q whole
  have live := shape.2.2 p q whole
  have asOld {a b : N M} (m : Meets old a b) : Meets w a b := by
    obtain ⟨i,h,e⟩ := (take_meets _ _ _ _).mp m
    exact (sorted_meets P L w a b).mp ⟨i,IU823FO.trans h jw,e⟩
  have sameOld : ∀ a b, Meets old a b → SameRank a b :=
    fun a b e => shape.1.2.1 a b (asOld e)
  refine ⟨early_closed trees shape (le_of_lt jw),sameOld,live,same,?_⟩
  by_cases already : Meets old p q
  · exact .inl already
  have newFrom : ¬ SourceUsed old p := by
    rintro ⟨b,ab⟩
    have e := (shape.1.1 _ _ _ _ (asOld ab) whole).mp rfl
    exact already (e ▸ ab)
  have newTo : ¬ TargetUsed old q := by
    rintro ⟨a,ab⟩
    have e := (shape.1.1 _ _ _ _ (asOld ab) whole).mpr rfl
    exact already (e ▸ ab)
  refine .inr ⟨newFrom,newTo,?_⟩
  by_cases fr : unaddressed P.a L (rank P.I (lo p))
  · exact .inl fr
  · obtain ⟨u,n,ua,nu⟩ := not_not.mp fr
    have ln := nu
    obtain ⟨f,uf,_⟩ := ln
    have lim := (IU4103.typed trees.ladders.1 uf).1.2
    let d : N M := ⟨n,(trees.spaced.omegaSlots u ua lim n).mp ⟨_,nu⟩⟩
    refine .inr ⟨u,d,ua,nu,?_⟩
    by_cases z : d = 0
    · exact .inl z
    · apply Or.inr
      obtain ⟨e,i,b,es,ei,ia,pp⟩ := exact_parent_exists trees ua d nu (hi q) z
      obtain ⟨h,hi',ha⟩ := index_at P ia
      have desc := physical_parent_is_ancestor trees ua es nu ei pp
      rw [←hi'] at ei desc pp
      obtain ⟨a,ab⟩ := shape.2.1 p q whole (rank P.I (lo p)) (active_mem live) live
        u ua e h b ha ei desc
      have la : lo a = h := (shape.1.2.1 a _ ab).trans (lo_cp _ _)
      have earlier : depth P.a L (rank P.I (lo a)) < depth P.a L (rank P.I (lo p)) := by
        rw [la,depth_read trees ua ei,depth_read trees ua (n:=d) nu,es]
        exact next _
      have oldA := earlier_match jw pq ab earlier
      have pa : Parent P.a L W P.I p a := (shape.1.2.2 _ _ _ _ whole ab).mpr (by
        unfold Parent
        rw [lo_cp,hi_cp,←same]
        exact pp)
      refine ⟨h,hi a,b,ha,?_ ,?_ ,pp⟩
      · simpa only [show cp h (hi a) = a from
          (congrArg (fun h => cp h (hi a)) la.symm).trans (IU4101DenseMixed.pair_split a)] using oldA
      · rwa [←la]

/-- The printed temporary completion for an arbitrary internally
finite ancestor-closed numerical matching, ignoring all edge and
payload data. A stable depth ordering is constructed from the real
address schedule, rather than assumed as a supplied witness. -/
theorem actual_temporary_completion {P : RawPlan M} {L W : M.obj}
    (trees : AddressTrees M.omega P.a L W) {w : N M} (shape : ClosedShape P L W w) :
    ∃ U, TreeAction M.omega P.a L W U ∧ Completes P.a P.I U w := by
  obtain ⟨U,g,done⟩ := temporary_completion_ordered trees (shape_orders trees shape)
  exact ⟨U,g,fun p q m => done p q ((sorted_meets P L w p q).mpr m)⟩

end IU4101TemporaryTreeCompletion
