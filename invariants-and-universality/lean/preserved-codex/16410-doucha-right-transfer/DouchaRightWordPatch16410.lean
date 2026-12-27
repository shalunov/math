import DouchaBalancedTree16410
import DouchaPairedBudget16410

/-! An actual adjacent right transfer: internal graph updates, and all
scan cuts except its boundary are literally preserved. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private theorem replace_row {n A w t x : M.obj} (W : M.Map w n A) (xA : M.mem x A) :
    ∃ w', M.Map w' n A ∧
      (∀ i, M.mem i n → i = t → M.app w' i = x) ∧
      ∀ i, M.mem i n → i ≠ t → M.app w' i = M.app w i := by
  classical
  obtain ⟨w',R⟩ := M.relate n A (push t (push x (M.env w)))
    (fun e => (e 0 = e 2 ∧ e 1 = e 3) ∨ (e 0 ≠ e 2 ∧ M.atPair (e 4) (e 0) (e 1))) (by sets16410)
  change M.Rel n A w' (fun i v => (i = t ∧ v = x) ∨ (i ≠ t ∧ M.atPair w i v)) at R
  obtain ⟨F,read⟩ := R.map (fun i hi => by
    by_cases eq : i = t
    · exact ⟨x,xA,.inl ⟨eq,rfl⟩,fun y _ q =>
        q.elim And.right (fun bad => (bad.1 eq).elim)⟩
    · exact ⟨M.app w i,(W.2 _ hi).1,.inr ⟨eq,(W.2 _ hi).2⟩,fun y _ q =>
        q.elim (fun bad => (eq bad.1).elim) (fun hit => (map_at W hit.2).symm)⟩)
  exact ⟨w',F,fun i hi eq => (read i hi).elim And.right (fun bad => (bad.1 eq).elim),
    fun i hi neq => (read i hi).elim (fun bad => (neq bad.1).elim) (fun hit => (map_at W hit.2).symm)⟩

theorem right_transfer_cancel (U : GroupCode M) {a x y : M.obj}
    (aU : M.mem a U.carrier) (xU : M.mem x U.carrier) (yU : M.mem y U.carrier) :
    U.prod (U.prod x (U.inverse a)) (U.prod a y) = U.prod x y := by
  have ai := inverse_mem U aU
  calc
    _ = U.prod x (U.prod (U.inverse a) (U.prod a y)) := U.assoc _ _ _ xU ai (product_mem U aU yU)
    _ = U.prod x (U.prod (U.prod (U.inverse a) a) y) :=
      congrArg (U.prod x) (U.assoc _ _ _ ai aU yU).symm
    _ = U.prod x (U.prod U.id y) := congrArg (fun z => U.prod x (U.prod z y)) (U.inv_law _ aU).1
    _ = U.prod x y := congrArg (U.prod x) (U.unit_law _ yU).1

/-- The selected cut is `succ i`, an actual word row. The only altered
scan state is the one between the two patched rows, not the final cut. -/
structure RightWordPatch (M : ZFCModel.{0}) (U : GroupCode M)
    (n i a w scan w' scan' : M.obj) : Prop where
  word : M.Map w' n U.carrier
  newScan : WordScan U w' n scan'
  rowHere : M.app w' i = U.prod (M.app w i) (U.inverse a)
  rowAfter : M.app w' (M.succ i) = U.prod a (M.app w (M.succ i))
  rest : ∀ k, M.mem k n → k ≠ i → k ≠ M.succ i → M.app w' k = M.app w k
  cutHere : M.app scan' (M.succ i) = U.prod (M.app scan (M.succ i)) (U.inverse a)
  otherCut : ∀ k, M.mem k (M.succ n) → k ≠ M.succ i → M.app scan' k = M.app scan k
  final : M.app scan' n = M.app scan n

theorem right_word_patch (U : GroupCode M) {n i a w p : M.obj}
    (hn : M.mem n M.omega) (jN : M.mem (M.succ i) n) (aU : M.mem a U.carrier)
    (W : M.Map w n U.carrier) (P : WordScan U w n p) :
    ∃ w' p', RightWordPatch M U n i a w p w' p' := by
  classical
  let j := M.succ i
  have ij : M.mem i j := (M.mem_succ _ _).mpr (.inr rfl)
  have iN := M.omega_ord.2.1 _ hn _ jN _ ij
  have iω := M.omega_ord.1 _ hn _ iN
  have ne : i ≠ j := fun eq => not_self M _ (eq ▸ ij)
  have nz : M.empty ≠ j := (M.succ_ne i).symm
  have jTop := (M.mem_succ _ _).mpr (.inl jN)
  have nTop : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
  have ai := inverse_mem U aU
  obtain ⟨w1,W1,row1,rest1⟩ := replace_row (t:=i) W (product_mem U (W.2 _ iN).1 ai)
  obtain ⟨w',F,row2,rest2⟩ := replace_row (t:=j) W1 (product_mem U aU (W.2 _ jN).1)
  have atI := (rest2 i iN ne).trans (row1 i iN rfl)
  have atJ := row2 j jN rfl
  have other (k) (kn : M.mem k n) (kI : k ≠ i) (kJ : k ≠ j) :=
    (rest2 k kn kJ).trans (rest1 k kn kI)
  obtain ⟨p',Q,qHere,qElse⟩ := replace_row (t:=j) P.map (product_mem U (P.map.2 _ jTop).1 ai)
  have atCut := qHere j jTop rfl
  have S : WordScan U w' n p' := by
    refine ⟨Q,(qElse _ (collapse_zero_bound hn) nz).trans P.start,?_⟩
    intro k kn
    have kp : M.mem k (M.succ n) := (M.mem_succ _ _).mpr (.inl kn)
    have skp := budget_succ_in_prefix hn kn
    by_cases eq : k = i
    · subst k
      change M.app p' j = _
      rw [atCut,qElse i kp ne,atI,P.step i iN]
      exact U.assoc _ _ _ (P.map.2 _ kp).1 (W.2 _ iN).1 ai
    · by_cases ej : k = j
      · subst k
        have jdiff : M.succ j ≠ j := fun e =>
          not_self M _ (e ▸ (M.mem_succ j j).mpr (.inr rfl))
        rw [qElse _ skp jdiff,atCut,atJ,P.step j jN]
        exact (right_transfer_cancel U aU (P.map.2 _ kp).1 (W.2 _ jN).1).symm
      · have sd : M.succ k ≠ j := fun e => eq (succ_inj M (M.omega_ord.1 _ hn _ kn) iω e)
        rw [qElse _ skp sd,qElse _ kp ej,other _ kn eq ej]
        exact P.step k kn
  exact ⟨w',p',F,S,atI,atJ,other,atCut,qElse,qElse n nTop (fun e => not_self M _ (e.symm ▸ jN))⟩

end IU16410.DouchaMixed

