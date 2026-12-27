import DouchaCyclicPivotCut16410

/-! The actual same-factor word after one pivot. The left word and its
scan are unchanged. The new selected right scan is obtained by one
literal group translation of all old cuts after the pivot. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 17000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

theorem actual_pivot_word {A m l i v : M.obj}
    (L : M.Map l m A) (vA : M.mem v A) :
    ∃ w, M.Map w m A ∧
      (∀ j, M.mem j m → j = i → M.app w j = v) ∧
      ∀ j, M.mem j m → j ≠ i → M.app w j = M.app l j := by
  classical
  let env := push i (push v (M.env l))
  obtain ⟨w,W⟩ := M.relate m A env
    (fun e => (e 0 = e 2 ∧ e 1 = e 3) ∨ (e 0 ≠ e 2 ∧ M.atPair (e 4) (e 0) (e 1))) (by sets16410)
  change M.Rel m A w (fun j x => (j = i ∧ x = v) ∨ (j ≠ i ∧ M.atPair l j x)) at W
  obtain ⟨Map,H⟩ := W.map (fun j jm => by
    by_cases eq : j = i
    · exact ⟨v,vA,.inl ⟨eq,rfl⟩,fun _ _ p => p.elim And.right (fun bad => (bad.1 eq).elim)⟩
    · exact ⟨_,(L.2 _ jm).1,.inr ⟨eq,(L.2 _ jm).2⟩,fun _ _ p =>
        p.elim (fun bad => (eq bad.1).elim) (fun r => (map_at L r.2).symm)⟩)
  exact ⟨w,Map,fun j jm eq => (H j jm).elim And.right (fun bad => (bad.1 eq).elim),
    fun j jm no => (H j jm).elim (fun bad => (no bad.1).elim) (fun h => (map_at L h.2).symm)⟩

def RawPivotTranslate (M : ZFCModel.{0}) (mul p i a k y : M.obj) : Prop :=
    (M.mem i k ∧ ∃ x, M.atPair p k x ∧ MulValues M mul a x y) ∨
      (¬M.mem i k ∧ M.atPair p k y)

theorem dRawPivotTranslate (M : ZFCModel.{0}) (mul p i a k y : Nat) :
    M.D (fun e => RawPivotTranslate M (e mul) (e p) (e i) (e a) (e k) (e y)) := by
  unfold RawPivotTranslate
  exact ((D.atom M i k).both (D.some
      ((D.atPair M (p+1) (k+1) 0).both (dMulValues M (mul+1) (a+1) 0 (y+1))))).either
    ((D.atom M i k).neg.both (D.atPair M p k y))

theorem translate_scan_map {F : GroupCode M} {m p i a : M.obj}
    (P : M.Map p (M.succ m) F.carrier) (aF : M.mem a F.carrier) :
    ∃ p', M.Map p' (M.succ m) F.carrier ∧
      (∀ k, M.mem k (M.succ m) → M.mem i k → M.app p' k = F.prod a (M.app p k)) ∧
      ∀ k, M.mem k (M.succ m) → ¬M.mem i k → M.app p' k = M.app p k := by
  classical
  let env := push F.mul (push p (push i (M.env a)))
  obtain ⟨p',R⟩ := M.relate (M.succ m) F.carrier env
    (fun e => RawPivotTranslate M (e 2) (e 3) (e 4) (e 5) (e 0) (e 1))
    (dRawPivotTranslate M 5 6 7 8 0 1)
  change M.Rel (M.succ m) F.carrier p' (RawPivotTranslate M F.mul p i a) at R
  obtain ⟨Q,H⟩ := R.map (fun k kt => by
    have Pk := P.2 _ kt
    by_cases ik : M.mem i k
    · refine ⟨_,product_mem F aF Pk.1,.inl ⟨ik,_,Pk.2,(mul_values_iff F aF Pk.1).mpr rfl⟩,?_⟩
      intro y _ hy
      rcases hy with ⟨_,x,rx,pr⟩|⟨bad,_⟩
      · rw [← map_at P rx] at pr
        exact ((mul_values_iff F aF Pk.1).mp pr).symm
      · exact (bad ik).elim
    · exact ⟨_,Pk.1,.inr ⟨ik,Pk.2⟩,fun _ _ hy =>
        hy.elim (fun bad => (ik bad.1).elim) (fun h => (map_at P h.2).symm)⟩)
  refine ⟨p',Q,?_,?_⟩
  · intro k kt ik
    rcases H k kt with ⟨_,x,rx,pr⟩|⟨bad,_⟩
    · rw [← map_at P rx] at pr
      exact ((mul_values_iff F aF (P.2 _ kt).1).mp pr).symm
    · exact (bad ik).elim
  · exact fun k kt ni => (H k kt).elim (fun bad => (ni bad.1).elim) (fun h => (map_at P h.2).symm)

structure SelectedPivotReplacement (M : ZFCModel.{0}) (F : GroupCode M)
    (m l' p i pivot new newScan : M.obj) : Prop where
  word : M.Map new m F.carrier
  scan : WordScan F new m newScan
  here : M.app new i = pivot
  other : ∀ j, M.mem j m → j ≠ i → M.app new j = M.app l' j
  prefixRead : ∀ j, M.mem j (M.succ m) → ¬M.mem i j → M.app newScan j = M.app p j
  unit : M.app newScan m = F.id

theorem selected_pivot_replacement {F : GroupCode M}
    {d m l' p totals i k off cut subscan pivot : M.obj}
    (hm : M.mem m M.omega) (im : M.mem i m)
    (L : M.Map l' m F.carrier) (P : WordScan F l' m p)
    (B : SingleFactorPivotBound M F d m l' p totals i k off cut subscan pivot) :
    ∃ new scan, SelectedPivotReplacement M F m l' p i pivot new scan := by
  classical
  obtain ⟨w,W,pivotRead,other⟩ := actual_pivot_word (i:=i) L B.pivotMem
  have it := (M.mem_succ _ _).mpr (.inl im)
  have jt := budget_succ_in_prefix hm im
  have mt : M.mem m (M.succ m) := (M.mem_succ _ _).mpr (.inr rfl)
  let a := F.prod (M.app p i) pivot
  have aF : M.mem a F.carrier := product_mem F (P.map.2 _ it).1 B.pivotMem
  let b := M.app p (M.succ i)
  have bF : M.mem b F.carrier := (P.map.2 _ jt).1
  let g := F.prod a (F.inverse b)
  have gF := product_mem F aF (inverse_mem F bF)
  have translate (z : M.obj) (zF : M.mem z F.carrier) :
      F.prod g (F.prod b z) = F.prod a z :=
    right_transfer_cancel F bF aF zF
  have atPivot : F.prod g b = a := by
    exact (congrArg (F.prod g) (F.unit_law _ bF).2.symm).trans
      ((translate F.id F.unit_mem).trans (F.unit_law _ aF).2)
  obtain ⟨q,Q,after,before⟩ := translate_scan_map (i:=i) P.map gF
  have actual : WordScan F w m q := by
    refine ⟨Q,(before _ (collapse_zero_bound hm) (M.laws.empty_spec _)).trans P.start,?_⟩
    intro j jm
    have j0 := (M.mem_succ _ _).mpr (.inl jm)
    have j1 := budget_succ_in_prefix hm jm
    have jw := M.omega_ord.1 _ hm _ jm
    have iw := M.omega_ord.1 _ hm _ im
    rcases M.omega_ord.2.2 _ _ jw iw with eq|early|late
    · subst j
      rw [after _ j1 ((M.mem_succ _ _).mpr (.inr rfl)),before _ j0 (not_self M _),
        pivotRead _ jm rfl]
      exact atPivot
    · have jneq : j ≠ i := fun e => not_self M _ (e ▸ early)
      have jbefore := cut_not_reverse iw early
      have sbefore : ¬M.mem i (M.succ j) :=
        fun h => ((M.mem_succ _ _).mp h).elim jbefore (fun e => jneq e.symm)
      rw [before _ j1 sbefore,before _ j0 jbefore,other _ jm jneq]
      exact P.step _ jm
    · have jneq : j ≠ i := fun e => not_self M _ (e ▸ late)
      have next : M.mem i (M.succ j) := (M.mem_succ _ _).mpr (.inl late)
      rw [after _ j1 next,after _ j0 late,other _ jm jneq,P.step _ jm]
      exact (F.assoc _ _ _ gF (P.map.2 _ j0).1 (L.2 _ jm).1).symm
  refine ⟨w,q,W,actual,pivotRead _ im rfl,other,before,?_⟩
  have tailF := (B.suffixScan.map.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).1
  exact (after _ mt im).trans ((congrArg (F.prod g) B.afterEquals.symm).trans
    ((translate _ tailF).trans B.pivotNeutral))

end IU16410.DouchaMixed
