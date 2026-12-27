import PairAppend16410

/-! Induction over the rows of a real PairedBudget. The induction
predicate uses one internal rational-cut graph as its parameter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
set_option maxRecDepth 16000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {U : GroupCode M}
variable {Q n l r p t e L R f g d h B F x y a b : M.obj}

theorem budget_step_pos {old cost after : M.obj}
    (step : BudgetStep M M.omega M.empty M.one old cost after) :
    ∃ q u : Radius M, cost = M.ordered q.num q.den ∧ after = M.ordered u.num u.den ∧
      ((old = M.ordered M.empty M.one ∧ q = u) ∨
       ∃ v : Radius M, old = M.ordered v.num v.den ∧ v.sum q u) := by
  obtain ⟨q,eq⟩ := positive_code_radius step.1
  obtain ⟨u,eu⟩ := positive_code_radius step.2.1
  rcases step.2.2 with ⟨zero,copy⟩|⟨a,b,c,i,j,k,ev,hq,hu,rad,add⟩
  · exact ⟨q,q,eq,copy.trans eq,.inl ⟨zero,rfl⟩⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (hq.symm.trans eq)
  obtain ⟨rfl,rfl⟩ := ordered_inj (hu.symm.trans eu)
  exact ⟨q,u,eq,eu,.inr ⟨actual_radius rad,ev,(add_iff (actual_radius rad) q u).mp add⟩⟩

theorem paired_induction (U : GroupCode M) (target : M.obj)
    (start : ∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M,
      PairedRow M M.omega M.empty L R f g d h B x y (M.ordered q.num q.den) → q.small target x y)
    (extend : ∀ x y a b, M.mem x U.carrier → M.mem y U.carrier →
      M.mem a U.carrier → M.mem b U.carrier → ∀ q u v : Radius M, q.sum u v →
      q.small target x y → PairedRow M M.omega M.empty L R f g d h B a b (M.ordered u.num u.den) →
      v.small target (U.prod x a) (U.prod y b))
    {bound : Radius M}
    (hit : PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L R f g d h B x y
      bound.num bound.den) :
    (x = U.id ∧ y = U.id) ∨ ∃ q : Radius M, q.le bound ∧ q.small target x y := by
  obtain ⟨_,n,l,r,cost,t,m,nw,lm,rm,em,lx,ry,rows,tape,last⟩ := hit
  have T := (tape_code_iff nw em tape.1).mp tape
  obtain ⟨p,P,px⟩ := (raw_word_value U nw lm).mp lx
  obtain ⟨q,S,qy⟩ := (raw_word_value U nw rm).mp ry
  by_cases nz : n = M.empty
  · subst n
    exact .inl ⟨(map_at P.map px).symm.trans P.start,(map_at S.map qy).symm.trans S.start⟩
  let Pair j := M.mem j (M.succ n) → ∀ a b c, M.atPair p j a → M.atPair q j b →
    M.atPair t j c → RawAccumulatedCut M target M.empty M.one M.omega j a b c
  let env := push (M.succ n) (push p (push q (push t (push target (push M.empty (push M.one (M.env M.omega)))))))
  have all : ∀ j, M.mem j M.omega → Pair j := by
    refine M.induct env (fun z => M.mem (z 0) (z 1) → ∀ a b c, M.atPair (z 2) (z 0) a →
      M.atPair (z 3) (z 0) b → M.atPair (z 4) (z 0) c →
      RawAccumulatedCut M (z 5) (z 6) (z 7) (z 8) (z 0) a b c)
      ((D.atom M 0 1).imp (D.every (D.every (D.every
        ((D.atPair M 5 3 2).imp ((D.atPair M 6 3 1).imp ((D.atPair M 7 3 0).imp
          (dRawAccumulatedCut M 8 9 10 11 3 2 1 0)))))))) ?_ ?_
    · change Pair M.empty
      intro _ a b c pa qb tc
      exact .inl ⟨rfl,((map_at P.map pa).symm.trans P.start).trans
        (S.start.symm.trans (map_at S.map qb)),(map_at T.graph tc).symm.trans T.initial⟩
    intro i _ ih
    change Pair i at ih
    change Pair (M.succ i)
    intro hj a b c pa qb tc
    have hi := insertion_predecessor_row nw hj
    have it : M.mem i (M.succ n) := (M.mem_succ _ _).mpr (.inl hi)
    have old := ih it _ _ _ (P.map.2 _ it).2 (S.map.2 _ it).2 (T.graph.2 _ it).2
    obtain ⟨u,v,eu,ev,s⟩ := budget_step_pos (T.next _ hi)
    have row := rows _ _ _ _ hi (lm.2 _ hi).2 (rm.2 _ hi).2 (em.2 _ hi).2
    rw [eu] at row
    have al := (lm.2 _ hi).1
    have br := (rm.2 _ hi).1
    rw [← map_at P.map pa,← map_at S.map qb,← map_at T.graph tc,P.step _ hi,S.step _ hi]
    refine .inr ⟨M.succ_ne i,_,_,ev,radius_valid v,(cut_test_iff v _ _ _).mpr ?_⟩
    rcases s with ⟨zero,rfl⟩|⟨w,ew,sum⟩
    · have iz : i = M.empty := by
        rcases old with ⟨iz,_⟩|⟨_,_,_,eq,hr,_⟩
        · exact iz
        · exact (hr.2.2.1 (ordered_inj (eq.symm.trans zero)).1).elim
      rw [show M.app p i = U.id from iz.symm ▸ P.start,
        show M.app q i = U.id from iz.symm ▸ S.start]
      have left : U.prod U.id (M.app l i) = M.app l i := (U.unit_law _ al).1
      have right : U.prod U.id (M.app r i) = M.app r i := (U.unit_law _ br).1
      rw [left,right]
      exact start _ _ al br _ row
    · have cut : w.small target (M.app p i) (M.app q i) := by
        rcases old with ⟨_,_,zero⟩|⟨_,_,_,eq,_,k⟩
        · exact (w.numPos (ordered_inj (ew.symm.trans zero)).1).elim
        · obtain ⟨rfl,rfl⟩ := ordered_inj (eq.symm.trans ew)
          exact (cut_test_iff w _ _ _).mp k
      exact extend _ _ _ _ (P.map.2 _ it).1 (S.map.2 _ it).1 al br _ _ _ sum cut row
  have nt : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  obtain ⟨u,eu,le⟩ := positive_terminal_radius nz T last
  have endCut := all n nw nt x y _ px qy (T.graph.2 _ nt).2
  obtain ⟨_,_,_,code,_,cut⟩ := endCut.resolve_left (fun a => nz a.1)
  obtain ⟨rfl,rfl⟩ := ordered_inj (code.symm.trans eu)
  exact .inr ⟨u,le,(cut_test_iff u _ _ _).mp cut⟩

end IU16410.DouchaMixed
