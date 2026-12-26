import SkolemSyntax16410

/-! Countable elementary hulls for the exact Skolem signature.
We close under counterexamples to universal formulas of finite support. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.Hull

variable (M : Sets.{0})

private noncomputable def counter (p : Test) (s : Asn M) : M.obj := by
  classical
  exact if h : ∃ x, ¬p.eval M (push x s) then Classical.choose h else M.empty

private def args (A : Set M.obj) (t : Σ n, Fin n → A) : Asn M :=
  fun i => if h : i < t.1 then (t.2 ⟨i,h⟩).val else M.empty

private def expand (A : Set M.obj) : Set M.obj :=
  A ∪ Set.range (fun u : Term × (Σ n, Fin n → A) => u.1.val M (args M A u.2)) ∪
    Set.range (fun u : Test × (Σ n, Fin n → A) => counter M u.1 (args M A u.2))

private def stage : Nat → Set M.obj
  | 0 => {M.empty}
  | n+1 => expand M (stage n)

def carrier := ⋃ n, stage M n

theorem countable : (carrier M).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih =>
    have : Countable (stage M n) := ih.to_subtype
    exact (ih.union (Set.countable_range _)).union (Set.countable_range _)

private theorem finite_args (s : Asn M) (h : ∀ i, s i ∈ carrier M) (k : Nat) :
    ∃ n, ∃ t : Σ l, Fin l → stage M n, ∀ i, i < k → s i = args M (stage M n) t i := by
  have mono : Monotone (stage M) := by
    intro a b e
    induction e with
    | refl => exact fun _ h => h
    | step _ ih => exact fun _ p => Or.inl (Or.inl (ih p))
  have bound : ∃ n, ∀ i, i < k → s i ∈ stage M n := by
    induction k with
    | zero => exact ⟨0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (h k)
      refine ⟨max n m,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|rfl
      · exact mono (Nat.le_max_left _ _) (hn _ e)
      · exact mono (Nat.le_max_right _ _) hm
  obtain ⟨n,hn⟩ := bound
  refine ⟨n,⟨k,fun i => ⟨s i.val,hn _ i.isLt⟩⟩,?_⟩
  intro i hi
  simp [args,hi]

theorem closed (s : Asn M) (h : ∀ i, s i ∈ carrier M) (a : Term) :
    a.val M s ∈ carrier M := by
  obtain ⟨n,t,e⟩ := finite_args M s h a.bound
  refine Set.mem_iUnion.mpr ⟨n+1,Or.inl (Or.inr ⟨⟨a,t⟩,?_⟩)⟩
  exact (a.agree e).symm

theorem test (s : Asn M) (h : ∀ i, s i ∈ carrier M) (p : Test)
    (a : ∀ x, x ∈ carrier M → p.eval M (push x s)) : ∀ x, p.eval M (push x s) := by
  obtain ⟨n,t,e⟩ := finite_args M s h p.bound
  let s' := args M (stage M n) t
  have eq (x) : p.eval M (push x s) ↔ p.eval M (push x s') := by
    apply p.agree
    rintro (_|i) hi
    · rfl
    · exact e _ (Nat.lt_trans (Nat.lt_succ_self _) hi)
  have mem : counter M p s' ∈ carrier M :=
    Set.mem_iUnion.mpr ⟨n+1,Or.inr ⟨⟨p,t⟩,rfl⟩⟩
  have v := (eq _).mp (a _ mem)
  intro x
  apply (eq x).mpr
  apply Classical.byContradiction
  intro no
  have u : ∃ y, ¬p.eval M (push y s') := ⟨x,no⟩
  rw [counter,dite_eq_left u] at v
  exact (Classical.choose_spec u) v

theorem empty : M.empty ∈ carrier M := Set.mem_iUnion.mpr ⟨0,rfl⟩

private theorem cst (a : Term) : a.val M (fun _ => M.empty) ∈ carrier M :=
  closed M _ (fun _ => empty M) _

private theorem two (x y : carrier M) (a : Term) :
    a.val M (push x.val (fun _ => y.val)) ∈ carrier M :=
  closed M _ (fun | 0 => x.property | _+1 => y.property) _

def inner : Sets.{0} where
  obj := carrier M
  mem := fun x y => M.mem x.val y.val
  empty := ⟨_,empty M⟩
  pair := fun x y => ⟨_,two M x y (.pair (.var 0) (.var 1))⟩
  sUnion := fun x => ⟨_,two M x x (.union (.var 0))⟩
  power := fun x => ⟨_,two M x x (.power (.var 0))⟩
  app := fun x y => ⟨_,two M x y (.app (.var 0) (.var 1))⟩
  omega := ⟨_,cst M .omega⟩
  omegaOne := ⟨_,cst M .omegaOne⟩
  omegaTwo := ⟨_,cst M .omegaTwo⟩
  K := ⟨_,cst M .K⟩

def lift (s : Asn (inner M)) : Asn M := fun i => (s i : carrier M).val

theorem term_val (s : Asn (inner M)) (a : Term) :
    (a.val (inner M) s : carrier M).val = a.val M (lift M s) := by
  induction a with
  | var | empty | omega | omegaOne | omegaTwo | K => rfl
  | pair a b h g => exact congrArg₂ M.pair h g
  | app a b h g => exact congrArg₂ M.app h g
  | union a h => exact congrArg M.sUnion h
  | power a h => exact congrArg M.power h

theorem elementary (s : Asn (inner M)) (p : Test) :
    p.eval (inner M) s ↔ p.eval M (lift M s) := by
  induction p generalizing s with
  | bot => exact Iff.rfl
  | eq a b =>
    rw [Test.eval,Test.eval,←term_val,←term_val]
    exact Subtype.ext_iff
  | mem a b =>
    rw [Test.eval,Test.eval,←term_val,←term_val]
    exact Iff.rfl
  | imp a b h g => exact imp_congr (h s) (g s)
  | all p ih =>
    have e (x : carrier M) :
        lift M (push x s) = push x.val (lift M s) := by
      funext i
      cases i <;> rfl
    rw [Test.eval,Test.eval]
    constructor
    · intro h
      apply test M _ (fun i => (s i : carrier M).property)
      intro x hx
      exact Eq.mp (congrArg (fun t => p.eval M t) (e ⟨x,hx⟩)) ((ih _).mp (h ⟨x,hx⟩))
    · intro h x
      apply (ih _).mpr
      exact Eq.mpr (congrArg (fun t => p.eval M t) (e x)) (h _)

theorem transfer {P : Pred} (h : U P) (s : Asn (inner M)) :
    P (inner M) s ↔ P M (lift M s) := by
  obtain ⟨p,hp⟩ := h
  exact (hp _ _).symm.trans ((elementary _ _ p).trans (hp _ _))

end IU16410.Hull
