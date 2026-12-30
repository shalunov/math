import RelayCopyStockNative
import RelayAmbientRankBoundNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

/-- A ranking concerns individual elementary charts and original arrows.
There is no branch, roster or attempt sequence in this test. -/
def CopyPositionRank (M : ZFCModel.{0}) (L O J π Q : M.obj) :=
  ∃ D θ r,
    (∀ t, M.mem t D ↔ ∃ i c, t = M.ordered i c ∧ CopyPosition M L O J π Q i c) ∧
    M.Ordinal θ ∧ M.Map r D θ ∧
    ∀ t u, M.mem t D → M.mem u D → CopyMove M O J t u →
      M.mem (M.app r u) (M.app r t)

theorem actual_copy_stock_excludes_position_rank {L O J F π Q W : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (root : Elementary M (M.app L M.empty) Q π)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (live : CopyStock M L O J π Q W) :
    ¬ CopyPositionRank M L O J π Q := by
  rintro ⟨D,θ,r,dd,_,rm,drop⟩
  obtain ⟨B,bb⟩ := M.cut θ (push r (M.env W))
    (fun s => ∃ t, M.mem t (s 2) ∧ M.atPair (s 1) t (s 0)) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x θ ∧ ∃ t, M.mem t W ∧ M.atPair r t x at bb
  have hit t (td : M.mem t D) (tw : M.mem t W) : M.mem (M.app r t) B :=
    (bb _).mpr ⟨(rm.2 _ td).1,t,tw,(rm.2 _ td).2⟩
  have z := hit _ ((dd _).mpr ⟨_,_,rfl,actual_copy_start orig root⟩) live.1
  obtain ⟨x,xb,minimal⟩ := M.laws.foundation B (nonempty_set z)
  obtain ⟨_,t,tw,tx⟩ := (bb _).mp xb
  have td := (pair_domain rm tx).1
  obtain ⟨i,c,rfl,p⟩ := (dd _).mp td
  obtain ⟨j,b,f,jb,jw,ij,ff,el,sq⟩ := live.2 _ _ tw p
  have ud := (dd (M.ordered j b)).mpr ⟨j,b,rfl,actual_copy_next orig trans p jw ij ff el sq⟩
  apply minimal _ _ (hit _ ud jb)
  rw [← map_at rm tx]
  refine drop _ _ td ud ⟨i,c,j,b,f,rfl,rfl,ij,ff,?_⟩
  intro a y z az ay
  have aa := (pair_domain p.2.2.1.1 az).1
  have fe := orig.admissible _ _ _ p.1 jw (.inr ij) ff
  rw [← map_at fe.1 ay,← map_at p.2.2.1.1 az,← sq _ aa]
  exact (el.1.2 _ (fe.1.2 _ aa).1).2

/-- An unrankable move relation already suffices, even when it has dead
ends. The sequence obtained by rank failure need not start at zero.
Root compatibility lets us prepend the prescribed first chart. -/
theorem actual_copy_stock_from_no_position_rank {L O J F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (lm : M.Map L M.omega U) (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (bad : ¬ CopyPositionRank M L O J π Q) :
    ∃ W, CopyStock M L O J π Q W := by
  obtain ⟨D,V,dd,_⟩ := actual_elementary_copy_positions (π := π) (Q := Q) orig lm bd
  obtain ⟨μ,r⟩ := M.relate D D (push O (M.env J))
    (fun s => CopyMove M (s 2) (s 3) (s 1) (s 0)) (by unfold CopyMove StageArrow; sets16410)
  change M.Rel D D μ (fun u t => CopyMove M O J t u) at r
  have run : ∃ S, M.Map S M.omega D ∧
      ∀ n, M.mem n M.omega → M.atPair μ (M.app S (M.succ n)) (M.app S n) := by
    by_contra no
    obtain ⟨θ,f,o,fm,drop⟩ := ranked_attempt_tree no
    exact bad ⟨D,θ,f,dd,o,fm,fun _ _ td ud mv =>
      drop _ _ ud td ((r.2 _ _ ud td).mpr mv)⟩
  obtain ⟨S,sm,step⟩ := run
  obtain ⟨W,ww⟩ := M.cut D (push (M.ordered M.empty π) (M.env S))
    (fun s => s 0 = s 1 ∨ ∃ k, M.atPair (s 2) k (s 0)) (by sets16410)
  change ∀ t, M.mem t W ↔ M.mem t D ∧
    (t = M.ordered M.empty π ∨ ∃ k, M.atPair S k t) at ww
  have next n (nw : M.mem n M.omega) :
      ∃ i c j b f, M.app S n = M.ordered i c ∧ M.atPair W j b ∧
        CopyPosition M L O J π Q i c ∧ CopyPosition M L O J π Q j b ∧
        M.atPair O i j ∧ StageArrow M J i j f ∧
        ∀ x, M.mem x (M.app L i) → M.app b (M.app f x) = M.app c x := by
    have sn := sm.2 _ nw
    have ss := sm.2 _ (M.laws.infinity.1.2 _ nw)
    obtain ⟨i,c,j,b,f,eq,eq',ij,ff,move⟩ := (r.2 _ _ ss.1 sn.1).mp (step _ nw)
    obtain ⟨a,d,ad,p⟩ := (dd _).mp sn.1
    obtain ⟨ea,ed⟩ := ordered_inj (M := M) (eq.symm.trans ad)
    subst a d
    obtain ⟨a,d,ad,p'⟩ := (dd _).mp ss.1
    obtain ⟨ea',ed'⟩ := ordered_inj (M := M) (eq'.symm.trans ad)
    subst a d
    have wb := (ww _).mpr ⟨ss.1,.inr ⟨_,ss.2⟩⟩
    rw [eq'] at wb
    refine ⟨i,c,j,b,f,eq,wb,p,p',ij,ff,?_⟩
    intro x xx
    have fe := orig.admissible _ _ _ p.1 p'.1 (.inr ij) ff
    exact map_at p'.2.2.1.1 (move _ _ _ (p.2.2.1.1.2 _ xx).2 (fe.1.2 _ xx).2)
  refine ⟨W,(ww _).mpr ⟨(dd _).mpr ⟨_,_,rfl,actual_copy_start orig root⟩,.inl rfl⟩,?_⟩
  intro i c ic _
  rcases ((ww _).mp ic).2 with z|⟨k,kc⟩
  · obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
    obtain ⟨a,d,j,b,f,_,jb,p,p',ij,_,_⟩ := next _ M.laws.infinity.1.1
    have zj : M.atPair O M.empty j :=
      p.2.1.elim (fun e => e.symm ▸ ij) (fun za => trans _ _ _ za ij)
    obtain ⟨g,gg⟩ := orig.arrow _ _ M.laws.infinity.1.1 p'.1 (.inr zj)
    exact ⟨j,b,g,jb,p'.1,zj,gg,p'.2.2.1,fun _ xx => (map_at root.1 (p'.2.2.2 _ _ gg xx)).symm⟩
  · obtain ⟨a,d,j,b,f,eq,jb,_,p',ij,ff,sq⟩ := next _ (pair_domain sm kc).1
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((map_at sm kc).symm.trans eq)
    exact ⟨_,_,_,jb,p'.1,ij,ff,p'.2.2.1,sq⟩

theorem actual_same_model_copied_branch_iff_unranked {L O E J F π Q A U : M.obj}
    (orig : OriginalTreeDiagram M L O J F)
    (forward : ∀ i j, M.atPair O i j → M.mem i j)
    (trans : ∀ i j k, M.atPair O i j → M.atPair O j k → M.atPair O i k)
    (lm : M.Map L M.omega U)
    (em : ∀ i, M.mem i M.omega → ∃ q, M.atPair E i q ∧ M.Map q M.omega (M.app L i))
    (ef : ∀ i a b, M.atPair E i a → M.atPair E i b → a = b)
    (edom : ∀ i a, M.atPair E i a → M.mem i M.omega)
    (bd : ∀ i, M.mem i M.omega → M.sub (M.app L i) A)
    (root : Elementary M (M.app L M.empty) Q π) :
    SameModelCopiedBranch M L O J E π Q U ↔ ¬ CopyPositionRank M L O J π Q := by
  rw [actual_same_model_copied_branch_iff_stock orig forward trans lm em ef edom bd root]
  exact ⟨fun ⟨_,live⟩ => actual_copy_stock_excludes_position_rank orig root trans live,
    actual_copy_stock_from_no_position_rank orig lm bd root trans⟩

end IU13B2.Dyadic.InternalTree.Loom
