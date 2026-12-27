import IU611RelationParameter

/-! Finite-rank bounds for witnesses over the entire universe. Adapted from the internal hierarchy witness construction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

omit z in
theorem fullHolds {ρ : Nat → M.obj} (φ : Formula) :
    Holds M (fun _ => True) ρ φ ↔ φ.holds M.mem ρ := by
  induction φ generalizing ρ with
  | bot | eq | mem => rfl
  | imp φ ψ ih jh => exact imp_congr ih jh
  | all φ ih => exact forall_congr' fun x => true_imp_iff.trans ih

def VProbe (M : Sets.{u}) [ZF M] (φ : Formula) (b v : M.obj) :
    Nat → (Nat → M.obj) → Prop
  | 0, s => (∃ y, ¬ Formula.holds M.mem (push y s) φ) →
      ∃ y, M.mem y v ∧ ¬ Formula.holds M.mem (push y s) φ
  | n+1, s => ∀ x, M.mem x b → VProbe M φ b v n (push x s)

theorem D.vProbe {b v : α → M.obj} {s : α → Nat → M.obj} (hb : E.V b) (hv : E.V v) (hs : ∀ i, E.V (fun x => s x i)) (φ : Formula) (n : Nat) :
    D E (fun x => VProbe M φ (b x) (v x) n (s x)) := by
  have more (i) : E.plus.V (fun x => push x.2 (s x.1) i) := by
    cases i with
    | zero => exact here
    | succ i => exact there (hs i)
  induction n generalizing α with
  | zero =>
    simp only [VProbe]
    have d := D.not (E:=E.plus) (P:=fun x => φ.holds M.mem (push x.2 (s x.1)))
      ⟨φ,fun x => push x.2 (s x.1),more,fun _ => Iff.rfl⟩
    apply D.imp
    · apply D.ex; exact d
    apply D.ex; exact (D.mem here (there hv)).and d
  | succ n ih =>
    simp only [VProbe]
    apply D.all
    apply D.imp (D.mem here (there hb))
    apply ih (s:=fun x => push x.2 (s x.1)) (there hb) (there hv) more
    rintro (_|i)
    · exact here
    exact there (more i)

variable {φ ψ : Formula} {n : Nat} {r : Nat → M.obj}

omit z in
theorem vProbeMonoAux {A : M.obj → Prop} (sub : M.sub v w)
    (h : ∃ y, M.mem y v ∧ A y) : ∃ y, M.mem y w ∧ A y :=
  h.elim fun _ k => ⟨_,sub _ k.1,k.2⟩

theorem vProbeMono (sub : M.sub v w) (h : VProbe M φ b v n r) : VProbe M φ b w n r := by
  induction n generalizing r with
  | zero => exact fun k => vProbeMonoAux sub (h k)
  | succ n ih => exact fun x hx => ih (h x hx)

theorem vProbeExists (b : M.obj) (φ : Formula) (r : Nat → M.obj) (n : Nat) :
    ∃ i v, VStage M i v ∧ VProbe M φ b v n r := by
  induction n generalizing r with
  | zero =>
    by_cases e : ∃ y, ¬ Formula.holds M.mem (push y r) φ
    · obtain ⟨y,k⟩ := e
      obtain ⟨i,v,hv,hy⟩ := vCovers y
      exact ⟨_,_,hv,fun _ => ⟨_,hy,k⟩⟩
    obtain ⟨_,g⟩ := vExists (emptyOrdinal M)
    exact ⟨_,_,g,fun k => (e k).elim⟩
  | succ n ih =>
    let R := fun x i => ∃ v, VStage M i v ∧ VProbe M φ b v n (push x r)
    have d : DefRel M R := by
      apply D.binary
      unfold R
      apply D.ex
      apply D.and (D.vStage (there here) here)
      apply D.vProbe (E:=(Context.base M).plus.plus) (s:=fun x => push x.1.1 r) (Context.constant _ b) here
      rintro (_|i)
      · exact there (there root)
      exact Context.constant _ _
    have h (x) (_ : M.mem x b) : ∃ i, M.Ordinal i ∧ R x i := by
      obtain ⟨_,_,hi,k⟩ := ih (push x r)
      exact ⟨_,hi.1,_,hi,k⟩
    obtain ⟨j,hj,m⟩ := collect b d h
    obtain ⟨v,hv⟩ := vExists hj
    refine ⟨_,_,hv,fun x hx => ?_⟩
    obtain ⟨_,sub,_,_,hu,k⟩ := m x hx
    exact vProbeMono (hu.mono hv sub) k

theorem vProbeApply {s : Nat → M.obj} (h : VProbe M φ b v n r)
    (hn : width (.all φ) ≤ n) (hs : ∀ i, i < n → M.mem (s i) b)
    (k : ¬ Formula.holds M.mem s (.all φ)) : ∃ y, M.mem y v ∧ ¬ Formula.holds M.mem (push y s) φ := by
  have aux (n : Nat) (s r : Nat → M.obj) (h : VProbe M φ b v n r)
      (hs : ∀ i, i < n → M.mem (s i) b) :
      ∃ t, VProbe M φ b v 0 t ∧ (∀ i, i < n → s i = t i) ∧ ∀ i, t (n+i) = r i := by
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
  have same (x) : Formula.holds M.mem (push x s) φ ↔ Formula.holds M.mem (push x t) φ := by
    rw [←fullHolds,←fullHolds]
    apply finiteSupport
    rintro (_|i) hi
    · rfl
    simp only [width] at hn
    exact eq i (by omega)
  have witness : ∃ y, ¬ Formula.holds M.mem (push y t) φ :=
    Classical.byContradiction fun bad => k fun y =>
      (same y).mpr (Classical.byContradiction fun e => bad ⟨y,e⟩)
  obtain ⟨y,hy,e⟩ := ht witness
  exact ⟨_,hy,fun q => e ((same y).mp q)⟩

end IU611.L
