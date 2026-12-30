import SharpActualEMOffTail
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A v W Q C E S a d y : V.obj}

/-- Each nonempty literal mask has just one leading tag. The other
tags 1, 3 and 6 are the corresponding right edges. -/
private theorem guardHeadUnique {m : V.obj} {p q : Nat} (hm : V.mem m (sharpLiteralMasks V))
    (hp : p ≠ 1 ∧ p ≠ 3 ∧ p ≠ 6) (hq : q ≠ 1 ∧ q ≠ 3 ∧ q ≠ 6)
    (pm : V.mem (sharpTag V p) m) (qm : V.mem (sharpTag V q) m) : p = q := by
  have inj {u v : Nat} (e : sharpTag V u = sharpTag V v) : u = v :=
    Classical.byContradiction fun ne => emCompiler_sharp_distinct_tags V ne e
  have pair {u v : Nat} (right : v = u ∨ v = 1 ∨ v = 3 ∨ v = 6)
      (pp : V.mem (sharpTag V p) (V.pair (sharpTag V u) (sharpTag V v)))
      (qp : V.mem (sharpTag V q) (V.pair (sharpTag V u) (sharpTag V v))) : p = q := by
    have ep := ((V.laws.pair_spec _ _ _).mp pp).imp inj inj
    have eq := ((V.laws.pair_spec _ _ _).mp qp).imp inj inj
    omega
  unfold sharpLiteralMasks at hm
  obtain ⟨X,hX,mx⟩ := (V.laws.union_spec _ _).mp hm
  obtain ⟨Y,hY,xy⟩ := (V.laws.union_spec _ _).mp hX
  rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp xy with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
      · exact (V.laws.empty_spec _ pm).elim
      · exact pair (.inr (.inl rfl)) pm qm
    · rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
      · exact pair (.inr (.inr (.inl rfl))) pm qm
      · exact pair (u := 4) (.inl rfl) pm qm
  · have e := ((V.laws.pair_spec _ _ _).mp xy).elim id id
    subst X
    rcases (V.laws.pair_spec _ _ _).mp mx with rfl|rfl
    · exact pair (.inr (.inr (.inr rfl))) pm qm
    · exact pair (u := 7) (.inl rfl) pm qm

/-- A failed implication has a true antecedent on the pushed assignment.
For a fresh unmarked trial the mark and equality guards are impossible,
and each membership guard identifies a set containing the trial. -/
theorem sharp_actual_em_fresh_guard (G : SharpEMDecoder V)
    (g : sharpEMCutFrame V A v W Q C E S) (gm : V.Map a V.omega W)
    (dc : V.mem d G.C) (bad : sharpEMLeastFailure V W Q S d a y)
    (fresh : ∀ h, V.mem h V.omega → V.app a h ≠ y) (ym : ¬ V.mem y A)
    (l r : V.obj) (lc : V.mem l G.C) (rc : V.mem r G.C)
    (dl : V.atPair G.Fl d l) (dr : V.atPair G.Fr d r) :
    ¬ V.atPair G.Mk l V.empty ∧
    (∀ k, V.mem k V.omega → V.atPair G.EL l V.empty → ¬ V.atPair G.ER l (V.succ k)) ∧
    ∀ k, V.mem k V.omega → V.atPair G.ML l V.empty → V.atPair G.MR l (V.succ k) →
      V.mem y (V.app a k) := by
  obtain ⟨b,bm,pb⟩ := sharp_assignment_push_exists bad.1 gm
  obtain ⟨_,_,_,_,_,read⟩ := sharp_actual_em_slice_reader G g.2
  have truth : V.atPair S l b := by
    apply Classical.byContradiction
    intro no
    exact bad.2.1 ⟨b,bm,pb,(read.step _ _ dc bm).mpr
      (.inr (.inl ⟨l,r,lc,rc,dl,dr,fun yes => (no yes).elim⟩))⟩
  obtain ⟨_,codes,el,er,ml,mr,mk,fl,_,bd⟩ := G.literal
  obtain ⟨e,w,h,_,_,hw,rfl,_,grammar⟩ := (codes _).mp lc
  obtain ⟨m,hm,slot⟩ := grammar.2 _ hw
  let c := V.ordered (V.ordered e w) h
  have edge {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) : sharpTagAt V e (sharpTag V n) h u :=
    (emCompiler_sharp_literal_root_read V e w h _ u).mp
      ((rel.2 _ _ lc (emCompiler_sharp_rel_bound_cross rel ru).2).mp ru)
  have tag {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) : V.mem (sharpTag V n) m :=
    (slot _ (emCompiler_sharp_tag_natural V n)).mp ⟨u,edge rel ru⟩
  have child {R u : V.obj} {n : Nat}
      (rel : V.Rel G.C G.C R (sharpChildRead V (sharpTag V n)))
      (uc : V.mem u G.C) (ru : V.atPair R c u) : V.mem (sharpTag V n) m := by
    obtain ⟨v,_,rd⟩ := (emCompiler_sharp_literal_child_read V e w h _ u).mp
      ((rel.2 _ _ lc uc).mp ru)
    exact (slot _ (emCompiler_sharp_tag_natural V n)).mp ⟨v,rd⟩
  have one {R u v : V.obj} {n : Nat}
      (rel : V.Rel G.C V.omega R (sharpRootRead V (sharpTag V n)))
      (ru : V.atPair R c u) (rv : V.atPair R c v) : u = v :=
    grammar.1 _ _ _ _ (emCompiler_sharp_tag_natural V n) (edge rel ru) (edge rel rv)
  have head {u : V.obj} (bu : V.atPair b V.empty u) : y = u :=
    (map_at bm pb.1).symm.trans (map_at bm bu)
  have prev {k z : V.obj} (kw : V.mem k V.omega) (bz : V.atPair b (V.succ k) z) :
      V.app a k = z := (map_at bm (pb.2 _ _ _ kw rfl (gm.2 _ kw).2)).symm.trans (map_at bm bz)
  have only {t : Nat} (ht : t ≠ 1 ∧ t ≠ 3 ∧ t ≠ 6) (tm : V.mem (sharpTag V t) m) :
      (V.atPair G.Mk c V.empty → t = 4) ∧ (V.atPair G.EL c V.empty → t = 0) ∧
      (V.atPair G.ML c V.empty → t = 2) :=
    ⟨fun lk => guardHeadUnique hm ht (by decide) tm (tag mk lk),
      fun le => guardHeadUnique hm ht (by decide) tm (tag el le),
      fun lm => guardHeadUnique hm ht (by decide) tm (tag ml lm)⟩
  rcases (read.step _ _ lc bm).mp truth with atom|⟨p,_,pc,_,lp,_,_⟩|⟨⟨p,pc,lp⟩,_⟩
  · rcases atom with ⟨u,z,t,lu,lz,ut,zt⟩|⟨u,z,t,s,lu,lz,ut,zs,ts⟩|⟨u,t,lu,ut,ta⟩
    · obtain ⟨mark,_,mem⟩ := only (by decide) (tag el lu)
      refine ⟨fun lk => (by decide : 0 ≠ 4) (mark lk),?_,
        fun _ _ lm _ => ((by decide : 0 ≠ 2) (mem lm)).elim⟩
      intro k kw le re
      rw [one el lu le] at ut
      rw [one er lz re] at zt
      exact fresh k kw ((prev kw zt).trans (head ut).symm)
    · obtain ⟨mark,eq,_⟩ := only (by decide) (tag ml lu)
      refine ⟨fun lk => (by decide : 2 ≠ 4) (mark lk),
        fun _ _ le _ => (by decide : 2 ≠ 0) (eq le),?_⟩
      intro k kw lm rm
      rw [one ml lu lm] at ut
      rw [one mr lz rm] at zs
      rw [head ut,prev kw zs]
      exact ts
    · obtain ⟨_,eq,mem⟩ := only (by decide) (tag mk lu)
      refine ⟨?_,fun _ _ le _ => (by decide : 4 ≠ 0) (eq le),
        fun _ _ lm _ => ((by decide : 4 ≠ 2) (mem lm)).elim⟩
      intro lk
      rw [one mk lu lk] at ut
      exact ym ((head ut).symm ▸ ta)
  · obtain ⟨mark,eq,mem⟩ := only (by decide) (child fl pc lp)
    exact ⟨fun lk => (by decide : 5 ≠ 4) (mark lk),
      fun _ _ le _ => (by decide : 5 ≠ 0) (eq le),
      fun _ _ lm _ => ((by decide : 5 ≠ 2) (mem lm)).elim⟩
  · obtain ⟨mark,eq,mem⟩ := only (by decide) (child bd pc lp)
    exact ⟨fun lk => (by decide : 7 ≠ 4) (mark lk),
      fun _ _ le _ => (by decide : 7 ≠ 0) (eq le),
      fun _ _ lm _ => ((by decide : 7 ≠ 2) (mem lm)).elim⟩

end IU13B2.Dyadic.InternalTree.Loom
