import IU611Collection

/-! Finite-parameter collection for the quantifiers of a fixed formula. -/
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

def Probe (M : Sets.{u}) [ZF M] (a : M.obj) (φ : Formula) (b v : M.obj) :
    Nat → (Nat → M.obj) → Prop
  | 0, s => (∃ y, Inner M a y ∧ ¬ InL M a φ (push y s)) →
      ∃ y, M.mem y v ∧ ¬ InL M a φ (push y s)
  | n+1, s => ∀ x, M.mem x b → Probe M a φ b v n (push x s)

theorem D.probe {a b v : α → M.obj} {s : α → Nat → M.obj} (ha : E.V a)
    (hb : E.V b) (hv : E.V v) (hs : ∀ i, E.V (fun x => s x i)) (φ : Formula) (n : Nat) :
    D E (fun x => Probe M (a x) φ (b x) (v x) n (s x)) := by
  have more (i) : E.plus.V (fun x => push x.2 (s x.1) i) := by
    cases i with
    | zero => exact here
    | succ i => exact there (hs i)
  induction n generalizing α with
  | zero =>
    simp only [Probe]
    have d := (D.eval (s:=fun x => push x.2 (s x.1)) (there ha) more φ).not
    apply D.imp
    · apply D.ex; exact (D.inner (there ha) here).and d
    apply D.ex; exact (D.mem here (there hv)).and d
  | succ n ih =>
    simp only [Probe]
    apply D.all
    apply D.imp (D.mem here (there hb))
    apply ih (s:=fun x => push x.2 (s x.1)) (there ha) (there hb) (there hv) more
    rintro (_|i)
    · exact here
    exact there (more i)

variable {φ ψ : Formula} {n : Nat} {r : Nat → M.obj}

omit z in
theorem probeMonoAux {A : M.obj → Prop} (sub : M.sub v w)
    (h : ∃ y, M.mem y v ∧ A y) : ∃ y, M.mem y w ∧ A y :=
  h.elim fun _ k => ⟨_,sub _ k.1,k.2⟩

theorem probeMono (sub : M.sub v w) (h : Probe M a φ b v n r) : Probe M a φ b w n r := by
  induction n generalizing r with
  | zero => exact fun k => probeMonoAux sub (h k)
  | succ n ih => exact fun x hx => ih (h x hx)

theorem probeExists (a b : M.obj) (φ : Formula) (r : Nat → M.obj) (n : Nat) :
    ∃ i v, Level M a i v ∧ Probe M a φ b v n r := by
  induction n generalizing r with
  | zero =>
    by_cases e : ∃ y, Inner M a y ∧ ¬ InL M a φ (push y r)
    · obtain ⟨y,⟨i,v,hv,hy⟩,k⟩ := e
      exact ⟨_,_,hv,fun _ => ⟨_,hy,k⟩⟩
    exact ⟨_,_,levelZero a,fun k => (e k).elim⟩
  | succ n ih =>
    let R := fun x i => ∃ v, Level M a i v ∧ Probe M a φ b v n (push x r)
    have d : DefRel M R := by
      apply D.binary
      unfold R
      apply D.ex
      apply D.and (D.level (Context.constant _ a) (there here) here)
      apply D.probe (E:=(Context.base M).plus.plus) (s:=fun x => push x.1.1 r) (Context.constant _ a) (Context.constant _ b) here
      rintro (_|i)
      · exact there (there root)
      exact Context.constant _ _
    have h (x) (_ : M.mem x b) : ∃ i, M.Ordinal i ∧ R x i := by
      obtain ⟨_,_,hi,k⟩ := ih (push x r)
      exact ⟨_,hi.1,_,hi,k⟩
    obtain ⟨j,hj,m⟩ := collect b d h
    obtain ⟨v,hv⟩ := levelExists a hj
    refine ⟨_,_,hv,fun x hx => ?_⟩
    obtain ⟨_,sub,_,_,hu,k⟩ := m x hx
    exact probeMono (hu.mono hv sub) k

theorem probeApply {s : Nat → M.obj} (h : Probe M a φ b v n r)
    (hn : width (.all φ) ≤ n) (hs : ∀ i, i < n → M.mem (s i) b)
    (k : ¬ InL M a (.all φ) s) : ∃ y, M.mem y v ∧ ¬ InL M a φ (push y s) := by
  have aux (n : Nat) (s r : Nat → M.obj) (h : Probe M a φ b v n r)
      (hs : ∀ i, i < n → M.mem (s i) b) :
      ∃ t, Probe M a φ b v 0 t ∧ (∀ i, i < n → s i = t i) ∧ ∀ i, t (n+i) = r i := by
    induction n generalizing r with
    | zero => exact ⟨_,h,fun _ h => (Nat.not_lt_zero _ h).elim,fun i => by rw [Nat.zero_add]⟩
    | succ n ih =>
      obtain ⟨t,ht,eq,tail⟩ := ih (push (s n) r) (h _ (hs n (by omega))) (fun i hi => hs i (by omega))
      refine ⟨t,ht,fun i hi => ?_,fun i => ?_⟩
      by_cases e : i < n
      · exact eq i e
      have e' : i = n := by omega
      subst i
      exact (tail 0).symm
      rw [show n+1+i = n+(i+1) by omega,tail]
      rfl
  obtain ⟨t,ht,eq,_⟩ := aux n s r h hs
  have same (x) : InL M a φ (push x s) ↔ InL M a φ (push x t) := by
    apply finiteSupport
    rintro (_|i) hi
    · rfl
    simp only [width] at hn
    exact eq i (by omega)
  have witness : ∃ y, Inner M a y ∧ ¬ InL M a φ (push y t) :=
    Classical.byContradiction fun bad => k fun y hy =>
      (same y).mpr (Classical.byContradiction fun e => bad ⟨y,hy,e⟩)
  obtain ⟨y,hy,e⟩ := ht witness
  exact ⟨_,hy,fun q => e ((same y).mp q)⟩

end IU611.L
