import IU611Reflection

/-! Separation and Replacement, first expressed in the outer model
with the definable class as the domain of each quantifier. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u}
variable [z : ZF M] {a b c d e f g i j x y t : M.obj}
variable {E : Context M α} {p q v w h k s : M.obj}

variable {r : Nat → M.obj}

theorem finiteParameters (hi : M.Ordinal i) (hr : ∀ k, Inner M a (r k)) (n : Nat) :
    ∃ j t, M.sub i j ∧ Level M a j t ∧ ∀ k, k < n → M.mem (r k) t := by
  induction n with
  | zero =>
    obtain ⟨_,ht⟩ := levelExists a hi
    exact ⟨_,_,subRefl _,ht,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨j,t,sub,ht,h⟩ := ih
    obtain ⟨l,v,hv,p⟩ := hr n
    rcases compareSub ht.1 hv.1 with e|e
    · refine ⟨_,_,subsetTrans sub e,hv,fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
      · exact ht.mono hv e _ (h _ lt)
      exact p
    refine ⟨_,_,sub,ht,fun k hk => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
    · exact h _ lt
    exact hv.mono ht e _ p

theorem comprehension (φ : Formula) (hr : ∀ k, Inner M a (r k))
    (sub : ∀ x, M.mem x b → Inner M a x)
    (desc : ∀ x, Inner M a x → (M.mem x b ↔ InL M a φ (push x r))) :
    Inner M a b := by
  obtain ⟨i,u,hu,bu⟩ := boundSet sub
  obtain ⟨j,v,ij,hv,p⟩ := finiteParameters hu.1 hr (width φ + 1)
  obtain ⟨δ,t,jδ,cl⟩ := closedExists a hv.1 φ
  have vt := hv.mono cl.1 (cl.1.1.1 _ jδ)
  have bt := subsetTrans bu (subsetTrans (hu.mono hv ij) vt)
  let s := fun k => if k < width φ + 1 then r k else r 0
  have hs (k) : M.mem (s k) t := by
    unfold s
    split
    · exact vt _ (p _ (by assumption))
    exact vt _ (p 0 (by omega))
  have d : Defined M t b := by
    apply definedBy φ hs
    intro x
    refine ⟨fun h => ⟨bt x h,?_⟩,?_⟩
    · have k := (desc x ⟨_,_,cl.1,bt x h⟩).mp h
      apply (cl.reflect (r:=push x s) (by rintro (_|i);exact bt _ h;exact hs i)).mp
      refine (finiteSupport (M:=M) (A:=Inner M a) (s:=push x r) (t:=push x s) φ ?_).mp k
      rintro (_|i) hi
      · rfl
      exact (ite_eq_left (show i < width φ + 1 by omega)).symm
    rintro ⟨hx,h⟩
    apply (desc x ⟨_,_,cl.1,hx⟩).mpr
    refine (finiteSupport (M:=M) (A:=Inner M a) (s:=push x r) (t:=push x s) φ ?_).mpr ?_
    · rintro (_|i) hi
      · rfl
      exact (ite_eq_left (show i < width φ + 1 by omega)).symm
    exact (cl.reflect (r:=push x s) (by rintro (_|i);exact hx;exact hs i)).mpr h
  obtain ⟨_,hw⟩ := levelExists a (succOrdinal cl.1.1)
  exact ⟨_,_,hw,(hw.mem _).mpr (.inr ⟨δ,_,succMem.mpr (.inr rfl),cl.1,d⟩)⟩

omit z in
theorem renH {A : M.obj → Prop} {s t : Nat → M.obj} {r : Nat → Nat} (p : Formula)
    (h : ∀ i, t (r i) = s i) : Holds M A t (F.ren r p) ↔ Holds M A s p := by
  induction p generalizing s t r with
  | eq i j => simp [F.ren,Holds,h]
  | mem i j => simp [F.ren,Holds,h]
  | bot => rfl
  | imp p q ih jh => exact imp_congr (ih h) (jh h)
  | all p ih =>
    apply forall_congr'
    intro x
    refine imp_congr Iff.rfl (ih ?_)
    rintro (_|i)
    · rfl
    exact h i

theorem separateL (ha : M.isTrans a) (hb : Inner M a b) (φ : Formula)
    (hr : ∀ k, Inner M a (r k)) :
    ∃ w, Inner M a w ∧ ∀ x, M.mem x w ↔ M.mem x b ∧ InL M a φ (push x r) := by
  have dp : D (Context.base M) (fun x => InL M a φ (push x r)) := by
    apply D.eval (s:=fun x => push x r) (Context.constant _ a)
    rintro (_|i)
    · exact root
    exact Context.constant _ _
  obtain ⟨w,hw⟩ := separate b dp
  refine ⟨w,?_,hw⟩
  let f : Nat → Nat := fun | 0 => 0 | i+1 => i+2
  apply comprehension (r:=push b r) (F.conj (.mem 0 1) (F.ren f φ)) ?_
    (fun _ hx => hb.down ha ((hw _).mp hx).1)
  · intro x _
    rw [hw,InL,InL,conjH]
    refine and_congr Iff.rfl (renH φ ?_).symm
    rintro (_|i) <;> rfl
  rintro (_|i)
  · exact hb
  exact hr i

theorem replaceL (ha : M.isTrans a) (hb : Inner M a b) (φ : Formula)
    (hr : ∀ k, Inner M a (r k))
    (h : ∀ x, M.mem x b → ∃ y, (Inner M a y ∧ InL M a φ (push y (push x r))) ∧
      ∀ v, Inner M a v ∧ InL M a φ (push v (push x r)) → v = y) :
    ∃ w, Inner M a w ∧ ∀ y, M.mem y w ↔
      ∃ x, M.mem x b ∧ Inner M a y ∧ InL M a φ (push y (push x r)) := by
  let R := fun x y => Inner M a y ∧ InL M a φ (push y (push x r))
  have d : D (Context.base M).plus (fun t => R t.1 t.2) := by
    apply D.and (D.inner (Context.constant _ a) here)
    apply D.eval (E:=(Context.base M).plus) (s:=fun x => push x.2 (push x.1 r)) (Context.constant _ a)
    rintro (_|_|i)
    · exact here
    · exact there root
    exact Context.constant _ _
  obtain ⟨w,hw⟩ := replace b (R:=R) d h
  refine ⟨w,?_,hw⟩
  have sub (x) (hx : M.mem x w) : Inner M a x := by
    obtain ⟨_,_,k,_⟩ := (hw _).mp hx
    exact k
  let f : Nat → Nat := fun | 0 => 1 | 1 => 0 | i+2 => i+3
  apply comprehension (r:=push b r) (F.ex (F.conj (.mem 0 2) (F.ren f φ))) ?_ sub
  · intro y hy
    rw [hw,InL,exH]
    apply exists_congr
    intro x
    rw [conjH]
    have hh := renH (M:=M) (A:=Inner M a) (t:=push x (push y (push b r)))
      (s:=push y (push x r)) (r:=f) φ (by rintro (_|_|i) <;> rfl)
    rw [hh]
    exact ⟨fun k => ⟨hb.down ha k.1,k.1,k.2.2⟩,fun k => ⟨k.2.1,hy,k.2.2⟩⟩
  rintro (_|i)
  · exact hb
  exact hr i

end IU611.L
