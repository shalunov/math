import IU4102RestrictedKind
import IU4102JointDoubleGap

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101MarkerSpine
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerOwnership IU4101ParentWordLift
open IU4101NumericBorel IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101TwoSortStage IU4101LimitActualPath Classical
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j w p q : M.obj} {m n l r u z a b y y' : N M}

theorem marker_observation (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (eq : symbolAt s.P s.B s.C s.E d z a = markAt s.P s.B s.C s.E d u z y) :
    let f := aliasFor s.P s.B s.C s.E d u z a
    tag f = S 1 ∧ ∀ x, rho s.P s.B s.C s.E d (plane s.P s.T z) u z f x =
      (if x = symbolAt s.P s.B s.C s.E d u y then 1 else 0) := by
  let f := aliasFor s.P s.B s.C s.E d u z a
  have same : IU4101SuccessorAlphabet.letter s.P s.B s.C s.E d u z f =
      markAt s.P s.B s.C s.E d u z y := (atom_read s au az pr d 0 a).1.symm.trans eq
  have nz₀ : lo f ≠ 0 := by
    intro e
    rw [dummy_letter az e] at same
    exact marker_not_single au az (.inl pr) _ _ same.symm
  have nz₁ : lo f ≠ 1 := by
    intro e
    rw [actual_letter az e] at same
    exact marker_not_single au az (.inl pr) _ _ same.symm
  rw [marker_letter nz₀ nz₁,marked_eq s au az (.inl pr)] at same
  change tag f = S 1 ∧ ∀ x, rho _ _ _ _ _ _ _ _ f x = _
  simp only [tag,rho,ite_eq_right nz₀,ite_eq_right nz₁,same]
  exact ⟨trivial,fun _ => trivial⟩

theorem marker_agreement (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z))
    (ea : symbolAt s.P s.B s.C s.E d z a = markAt s.P s.B s.C s.E d u z y)
    (eb : symbolAt s.P s.B s.C s.E t z b = markAt s.P s.B s.C s.E t u z y')
    (mem : M.mem (symbolAt s.P s.B s.C s.E d u y) H) :
    LetterMatch s H d t u z a b ↔
      symbolAt s.P s.B s.C s.E d u y = symbolAt s.P s.B s.C s.E t u y' := by
  obtain ⟨ha,da⟩ := marker_observation s au az pr ea
  obtain ⟨hb,db⟩ := marker_observation s au az pr eb
  constructor
  · intro ok
    have e := ok.2 _ mem
    rw [da,db,ite_eq_left rfl] at e
    exact Classical.byContradiction fun no => nz (e.trans (ite_eq_right no))
  intro same
  exact ⟨ha.trans hb.symm,fun x _ => by rw [da,db,same]⟩

def ParentVisible (s : Setting M) (H d w k : M.obj) :=
  ∀ a, M.mem (liftAt s.P s.B s.C s.E d (rankIndex s.P w) (rankIndex s.P k) a) H

theorem visible_shared (e : Earlier s h d t k) (wk : M.mem w k) :
    ParentVisible s (shared (bookOf s h) d t k) d w k := by
  intro a
  have wa := s.trees.height.1 k e.here w wk
  have old : M.mem (symbolAt s.P s.B s.C s.E d (rankIndex s.P w) a)
      (alphabet (bookOf s h) t w) := by
    rw [← e.below w wk]
    exact (alphabet_members _ _ _ _ _ _ _).mpr ⟨a,rfl⟩
  obtain ⟨b,eq⟩ := (alphabet_members _ _ _ _ _ _ _).mp old
  have le : IU4102.le (rank s.P.I (rankIndex s.P w)) (rank s.P.I (rankIndex s.P k)) := by
    rw [(rank_index_actual wa).1,(rank_index_actual e.here).1]; exact .inl wk
  have move := (cross_lift s.trees.height (rank_index_actual wa).2
    (rank_index_actual e.here).2 le).mpr eq
  exact (shared_iff _ _ _ _ _).mpr ⟨(alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩,
    (alphabet_members _ _ _ _ _ _ _).mpr ⟨liftName s.P _ _ b,move⟩⟩

theorem parent_words (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (wk : M.mem w k) (vis : ParentVisible s H d w k)
    (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
    (q : PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v) :
    WordMatch s H d t (rankIndex s.P k) (rankIndex s.P i)
      (liftedParent s.P (full s d i m)) (liftedParent s.P (full s t i n)) ↔
    Cross s.P s.B s.C s.E d t (rRank (full s d i m))
      (liftedParent s.P (full s d i m)) (liftedParent s.P (full s t i n)) := by
  have ka := s.trees.height.1 i ia _ (IU4103.succMem pr)
  have wa := s.trees.height.1 k ka _ wk
  have uw : active s.P (rankIndex s.P w) := (rank_index_actual wa).2
  have uk : active s.P (rankIndex s.P k) := (rank_index_actual ka).2
  have ui : active s.P (rankIndex s.P i) := (rank_index_actual ia).2
  have low : IU4102.le (rank s.P.I (rankIndex s.P w)) (rank s.P.I (rankIndex s.P k)) := by
    rw [(rank_index_actual wa).1,(rank_index_actual ka).1]; exact .inl wk
  have adj : IU4102.succ (rank s.P.I (rankIndex s.P k)) (rank s.P.I (rankIndex s.P i)) := by
    rw [(rank_index_actual ka).1,(rank_index_actual ia).1]; exact pr
  obtain ⟨_,_,_,_,cw⟩ := depth_of_parent s p
  obtain ⟨z,su⟩ := tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ cw)
  have letter {d : M.obj} {m r : N M}
      (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
      {b : N M} (lt : b < lo (liftedParent s.P (full s d i m))) :
      symbolAt s.P s.B s.C s.E d (rankIndex s.P i) (look (liftedParent s.P (full s d i m)) b) =
        markAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
          (liftName s.P (rankIndex s.P w) (rankIndex s.P k) (look (parentWord (full s d i m)) b)) := by
    rw [liftedParent,lo_tab] at lt
    have pe : parentRank (full s d i m) = rankIndex s.P w := by
      simp only [parentRank,packet_parent s d p,parentFrom,lo_cp,hi_cp]
      exact (full_ranks s wa su d r).2
    rw [lifted_parent_read s.P _ lt,pe,(full_ranks s ia pr d m).2]
    exact lift_successor s.trees.height uw uk ui low adj _
  rw [(full_ranks s ia pr d m).2]
  refine and_congr_right fun len => forall_congr' fun b => imp_congr_right fun lt => ?_
  have ea := letter (d:=d) p lt
  have eb := letter (d:=t) q (b:=b) (len ▸ lt)
  rw [ea,eb,marked_eq s uk ui (.inl adj)]
  exact marker_agreement s uk ui adj ea eb (vis _)

theorem parent_agreement (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (wk : M.mem w k) (vis : ParentVisible s H d w k)
    (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
    (q : PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v) :
    (parentLabel (full s d i m) = parentLabel (full s t i n) ∧
      WordMatch s H d t (rankIndex s.P k) (rankIndex s.P i)
        (liftedParent s.P (full s d i m)) (liftedParent s.P (full s t i n))) ↔
    SameView (bookOf s h) d t w r l :=
  (and_congr Iff.rfl (parent_words s ia pr wk vis p q)).trans
    (parent_readout s h ia pr (s.trees.parentType p).1 p q)

theorem shared_parent_agreement (e : Earlier s h d t k) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (p : PhysicalParent M.omega s.P.a s.L s.W i m.v w r.v)
    (q : PhysicalParent M.omega s.P.a s.L s.W i n.v w l.v) :
    (parentLabel (full s d i m) = parentLabel (full s t i n) ∧
      WordMatch s (shared (bookOf s h) d t k) d t (rankIndex s.P k) (rankIndex s.P i)
        (liftedParent s.P (full s d i m)) (liftedParent s.P (full s t i n))) ↔
    SameView (bookOf s h) d t w r l := by
  have wk := s.trees.gap s.P.H s.zero s.allocation pr ia p
  exact parent_agreement s h ia pr wk (visible_shared s h e wk) p q

#print axioms marker_agreement
#print axioms parent_agreement
#print axioms shared_parent_agreement
end IU4102PreparedSplit
