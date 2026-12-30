import RelayLocalCopyBranchNative
import RelayBranchCopyWFNative
import RelayAttemptIterabilityNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

private def CopyReadAt (M : ZFCModel.{0}) (P C J k i c X l : M.obj) :=
  ∀ j b f x y z, M.mem k l → M.atPair P l j → M.atPair C l b →
    StageArrow M J i j f → M.mem x X → M.atPair f x y → M.atPair b y z → M.atPair c x z

/-- Propagate adjacent squares through the original cocycle for every
internal pair of indices, including indices outside the standard cut. -/
theorem actual_copy_all_squares {L O J F P C V Q : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (pm : M.Map P M.omega M.omega)
    (legal : ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l))
    (cm : M.Map C M.omega V)
    (ce : ∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k))
    (sq : CopiedPathSquares M L J P C) :
    ∀ k l, M.mem l M.omega → M.mem k l → ∀ f x y,
      M.atPair J (M.ordered (M.app P k) (M.app P l)) f → M.atPair f x y →
      M.mem x (M.app L (M.app P k)) → M.mem y (M.app L (M.app P l)) →
      M.app (M.app C k) x = M.app (M.app C l) y := by
  intro k l lw kl
  have kw := M.omega_ord.1 _ lw _ kl
  have iw := (pm.2 _ kw).1
  have all : ∀ n, M.mem n M.omega →
      CopyReadAt M P C J k (M.app P k) (M.app C k) (M.app L (M.app P k)) n := by
    refine M.induct (push P (push C (push J (push k (push (M.app P k)
      (push (M.app C k) (M.env (M.app L (M.app P k)))))))))
      (fun q => CopyReadAt M (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 0))
      (by unfold CopyReadAt StageArrow; sets16410) ?_ ?_
    · exact fun _ _ _ _ _ _ h => (M.laws.empty_spec _ h).elim
    · intro n nw ih
      change CopyReadAt M P C J k (M.app P k) (M.app C k) (M.app L (M.app P k)) n at ih
      change CopyReadAt M P C J k (M.app P k) (M.app C k) (M.app L (M.app P k)) (M.succ n)
      intro j b f x y z kn nj nb ff xx xy yz
      rw [← map_at pm nj] at ff
      rw [← map_at cm nb] at yz
      have sw := M.laws.infinity.1.2 _ nw
      have old := (pm.2 _ nw).1
      have new := (pm.2 _ sw).1
      have fe := orig.admissible _ _ _ iw new (.inr (legal _ _ sw kn)) ff
      have az := map_at (ce _ sw).1 yz
      rw [← map_at fe.1 xy] at az
      rcases (M.mem_succ _ _).mp kn with lt|rfl
      · have st := legal _ _ nw lt
        have step := legal _ _ sw (at_top _ _)
        obtain ⟨a,aa⟩ := orig.arrow _ _ iw old (.inr st)
        obtain ⟨g,gg⟩ := orig.arrow _ _ old new (.inr step)
        have ax := (orig.admissible _ _ _ iw old (.inr st) aa).1.2 _ xx
        rw [orig.cocycle _ _ _ _ _ _ iw old new (.inr st) (.inr step) aa gg ff _ xx,
          sq _ nw _ _ gg ax.1] at az
        exact az ▸ ih _ _ _ _ _ _ lt (pm.2 _ nw).2 (cm.2 _ nw).2 aa xx ax.2
          ((ce _ nw).1.2 _ ax.1).2
      · rw [sq _ nw _ _ ff xx] at az
        exact az ▸ ((ce _ nw).1.2 _ xx).2
  intro f x y ff xy xx yy
  exact map_at (ce _ kw).1 (all _ lw _ _ _ _ _ _ kl (pm.2 _ lw).2 (cm.2 _ lw).2
    ⟨_,rfl,ff⟩ xx xy ((ce _ lw).1.2 _ yy).2)

/-- Both native receivers use precisely this reindexing and the same
internal graph of elementary maps. -/
theorem actual_branch_copy_from_path {L O J F P C V Q U : M.obj}
    (orig : OriginalTreeDiagram M L O J F) (lm : M.Map L M.omega U)
    (pm : M.Map P M.omega M.omega)
    (legal : ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l))
    (cm : M.Map C M.omega V)
    (ce : ∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k))
    (sq : CopiedPathSquares M L J P C) :
    ∃ L' J', M.Map L' M.omega U ∧
      (∀ i, M.mem i M.omega → M.app L' i = M.app L (M.app P i)) ∧
      ActualElementaryDiagram M L' J' ∧ ActualBranchCopy M L' J' Q V C ∧
      ActualMembershipBranchCopy M L' J' Q V C := by
  have atom k (kw : M.mem k M.omega) :
      AttemptAtomic M (M.app C k) (M.app L (M.app P k)) Q := by
    have el := ce _ kw
    refine ⟨LevyGraph.of_map el.1,?_⟩
    intro x y a b xa yb
    have xx := (pair_domain el.1 xa).1
    have yy := (pair_domain el.1 yb).1
    rw [← map_at el.1 xa,← map_at el.1 yb]
    exact ⟨⟨congrArg _,el.2.1 _ _ xx yy⟩,(el.mem_iff xx yy).symm⟩
  obtain ⟨L',J',lm',read,d,copy⟩ := actual_attempt_branch_rebase orig lm pm legal cm atom
    (actual_copy_all_squares orig pm legal cm ce sq)
  refine ⟨L',J',lm',read,d,⟨cm,?_,copy.commute⟩,copy⟩
  intro i iw
  rw [read _ iw]
  exact ce _ iw

/-- All witnesses use the same original model. The branch-copy receiver
and the finite-attempt receiver share P, C, V and the original root π. -/
def SharedCopiedBranch (M : ZFCModel.{0}) (L O J E π Q U : M.obj) :=
  ∃ P C V L' J' R μ S,
    CopiedAttemptWitness M L O E J π Q R μ P C V S ∧ M.app C M.empty = π ∧
    (∀ k, M.mem k M.omega → StageLE M k (M.app P k)) ∧
    M.Map L' M.omega U ∧ (∀ i, M.mem i M.omega → M.app L' i = M.app L (M.app P i)) ∧
    ActualElementaryDiagram M L' J' ∧ ActualBranchCopy M L' J' Q V C ∧
    ActualMembershipBranchCopy M L' J' Q V C ∧
    (∀ X, M.mem X R ↔ ActualAttemptNode M M.omega M.empty O E J π Q X) ∧
    (∀ X Y, M.atPair μ X Y ↔ M.mem X R ∧ M.mem Y R ∧ ActualAttemptExtends M X Y) ∧
    ¬ ∃ θ r, M.Ordinal θ ∧ M.Map r R θ ∧
        ∀ x y, M.mem x R → M.mem y R → M.atPair μ x y → M.mem (M.app r x) (M.app r y)

theorem actual_shared_copied_branch_from_path {L O J E F π Q A U P C V : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (edom : ∀ i e, M.atPair E i e → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (pm : M.Map P M.omega M.omega) (base : M.app P M.empty = M.empty)
    (legal : ∀ k l, M.mem l M.omega → M.mem k l → M.atPair O (M.app P k) (M.app P l))
    (cm : M.Map C M.omega V)
    (ce : ∀ k, M.mem k M.omega → Elementary M (M.app L (M.app P k)) Q (M.app C k))
    (c0 : M.app C M.empty = π) (sq : CopiedPathSquares M L J P C) :
    SharedCopiedBranch M L O J E π Q U := by
  obtain ⟨L',J',lm',read,d,copy,mem⟩ := actual_branch_copy_from_path orig lm pm legal cm ce sq
  have enums i e k x (ie : M.atPair E i e) (kx : M.atPair e k x) : M.mem x A := by
    have iw := edom _ _ ie
    obtain ⟨a,ia,am⟩ := em _ iw
    obtain rfl := ef _ _ _ ie ia
    exact bd _ iw _ (pair_domain am kx).2
  obtain ⟨R,μ,r,m⟩ := complete_actual_attempt_tree (O := O) (J := J) (π := π) (Q := Q) enums
  have rootRead x (xx : M.mem x (M.app L M.empty)) :
      M.atPair π x (M.app (M.app C M.empty) x) := by
    rw [c0]
    exact (root.1.2 _ xx).2
  obtain ⟨S,sm,branch⟩ := actual_canonical_attempt_branch orig r m em ef bd pm base legal cm ce rootRead sq
  have cof := strictly_growing_internal_path_cofinal pm base
    (fun _ kw => forward _ _ (legal _ _ (M.laws.infinity.1.2 _ kw) (at_top _ _)))
  refine ⟨P,C,V,L',J',R,μ,S,⟨pm,base,legal,cm,ce,rootRead,sq,sm,branch,fun _ h => (r _).mp h,
    fun _ _ xx yy => ⟨fun h => ((m _ _).mp h).2.2,fun h => (m _ _).mpr ⟨xx,yy,h⟩⟩⟩,
    c0,cof,lm',read,d,copy,mem,r,m,?_⟩
  rintro ⟨θ,t,_,tm,desc⟩
  obtain ⟨Z,zm,zr⟩ := actual_path_roster sm tm
  apply model_no_membership_descent zm
  intro k kw
  have sw := M.laws.infinity.1.2 _ kw
  rw [zr _ kw,zr _ sw]
  exact desc _ _ (sm.2 _ sw).1 (sm.2 _ kw).1 (branch _ kw)

theorem actual_shared_copied_branch_from_lifts {L O J E F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ e, M.atPair E i e ∧ M.Map e M.omega (M.app L i))
    (ef : ∀ i e e', M.atPair E i e → M.atPair E i e' → e = e')
    (edom : ∀ i e, M.atPair E i e → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (lift : LocalCopyLifts M L O J π Q) :
    SharedCopiedBranch M L O J E π Q U := by
  obtain ⟨P,C,V,pm,base,legal,cm,ce,c0,sq⟩ :=
    actual_elementary_copy_path_from_lifts orig lm bd trans root lift
  exact actual_shared_copied_branch_from_path orig forward lm em ef edom bd root
    pm base legal cm ce c0 sq

end IU13B2.Dyadic.InternalTree.Loom
