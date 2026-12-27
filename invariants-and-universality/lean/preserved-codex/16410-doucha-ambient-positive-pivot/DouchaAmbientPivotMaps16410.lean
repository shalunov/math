import DouchaPositivePivotBudget16410
import DouchaPrefixGaugeMaps16410

/-! Actual internally coded readback/patch maps. The prefix correction
has the ordered form new-prefix times inverse old-prefix. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 56000000
set_option maxRecDepth 18000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem model_cursor_patch {n A C m w back cursor : M.obj}
    (W : M.Map w n C) (R : M.Map back m C)
    (P : M.Map cursor (M.succ n) (M.succ m))
    (hit : ∀ k, M.mem k n → M.mem k A → M.mem (M.app cursor k) m) :
    ∃ v, M.Map v n C ∧
      (∀ k, M.mem k n → M.mem k A → M.app v k = M.app back (M.app cursor k)) ∧
      ∀ k, M.mem k n → ¬M.mem k A → M.app v k = M.app w k := by
  classical
  let env := push A (push cursor (push back (M.env w)))
  obtain ⟨v,H⟩ := M.relate n C env (fun e =>
    (M.mem (e 0) (e 2) ∧ ∃ j, M.atPair (e 3) (e 0) j ∧ M.atPair (e 4) j (e 1)) ∨
      (¬M.mem (e 0) (e 2) ∧ M.atPair (e 5) (e 0) (e 1))) (by sets16410)
  change M.Rel n C v (fun k y =>
    (M.mem k A ∧ ∃ j, M.atPair cursor k j ∧ M.atPair back j y) ∨
      (¬M.mem k A ∧ M.atPair w k y)) at H
  obtain ⟨V,hv⟩ := H.map (fun k kn => by
    by_cases hk : M.mem k A
    · have rt := R.2 _ (hit k kn hk)
      refine ⟨_,rt.1,.inl ⟨hk,_,(P.2 _ ((M.mem_succ _ _).mpr (.inl kn))).2,rt.2⟩,?_⟩
      rintro z _ (⟨_,j,p,q⟩|⟨no,_⟩)
      · exact ((congrArg (M.app back) (map_at P p)).trans (map_at R q)).symm
      · exact (no hk).elim
    · exact ⟨_,(W.2 _ kn).1,.inr ⟨hk,(W.2 _ kn).2⟩,
        fun _ _ z => z.elim (fun bad => (hk bad.1).elim) (fun read => (map_at W read.2).symm)⟩)
  refine ⟨v,V,?_,?_⟩
  · intro k kn hk
    rcases hv k kn with ⟨_,j,p,q⟩|⟨no,_⟩
    · exact ((congrArg (M.app back) (map_at P p)).trans (map_at R q)).symm
    · exact (no hk).elim
  · exact fun k kn no => (hv k kn).elim (fun bad => (no bad.1).elim)
      (fun read => (map_at W read.2).symm)

theorem residue_successor_clean {U : GroupCode M}
    {B n q N space parent depth paths lo hi val t k : M.obj}
    (hn : M.mem n M.omega)
    (T : InternalEvalTreeCode M U B n q N space parent depth paths lo hi val)
    (kn : M.mem k n) (r : NodeResidue M N depth paths lo hi t k) :
    CleanEvalCut M N depth paths lo hi t (M.succ k) := by
  intro c cN hc bad
  have cw := (eval_interval_ordinals hn T cN).2
  have ks : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
  have kHi := M.omega_ord.2.1 _ cw _ bad.2 _ ks
  have nlo : ¬M.mem k (M.app lo c) := by
    rcases (M.mem_succ _ _).mp bad.1 with e|e
    · exact cut_not_reverse (M.omega_ord.1 _ hn _ kn) e
    · exact fun h => not_self M _ (e ▸ h)
  exact r.2 c cN hc.1 ⟨kHi,nlo⟩

/-- One fixed constant and the real finite selected-prefix pullback.
No commutative simplification of the correction is used. -/
theorem model_prefix_correction {U : GroupCode M}
    {n m cursor old new q anchor : M.obj}
    (C : M.Map cursor (M.succ n) (M.succ m))
    (B : M.Map old (M.succ m) U.carrier) (D : M.Map new (M.succ m) U.carrier)
    (Q : M.Map q (M.succ n) U.carrier) (aU : M.mem anchor U.carrier) :
    ∃ g q', M.Map g (M.succ n) U.carrier ∧ M.Map q' (M.succ n) U.carrier ∧
      (∀ k, M.mem k (M.succ n) → M.app g k =
        U.prod (U.prod anchor (M.app new (M.app cursor k)))
          (U.inverse (U.prod anchor (M.app old (M.app cursor k))))) ∧
      (∀ k, M.mem k (M.succ n) → M.app q' k = U.prod (M.app g k) (M.app q k)) := by
  obtain ⟨a,A,ar⟩ := model_constant_word (n:=M.succ n) aU
  obtain ⟨b,bM,br⟩ := select_roster_word C B (fun k h => ⟨(C.2 k h).1,(B.2 _ (C.2 k h).1).1⟩)
  obtain ⟨d,dM,dr⟩ := select_roster_word C D (fun k h => ⟨(C.2 k h).1,(D.2 _ (C.2 k h).1).1⟩)
  obtain ⟨s,S,sr⟩ := model_word_multiply U A bM
  obtain ⟨t,T,tr⟩ := model_word_multiply U A dM
  obtain ⟨i,I,ir⟩ := model_word_inverse U S
  obtain ⟨g,G,gr⟩ := model_word_multiply U T I
  obtain ⟨q',Q',qr⟩ := model_word_multiply U G Q
  exact ⟨g,q',G,Q',fun k h => by rw [gr _ h,tr _ h,ir _ h,sr _ h,ar _ h,dr _ h,br _ h],qr⟩

end IU16410.DouchaMixed
