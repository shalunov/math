import IU1077Representatives
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded
noncomputable section
open Presentation Function Set Subgroup

/-- Klyachko, Olshanskii and Osin, §4, with all positive ranks enabled.
The parameter h of the paper is gaps + 1. -/
structure Parameters where
  p : Nat.Primes
  d : ℕ
  n : ℕ
  gaps : ℕ

abbrev Key := Word × Option (Fin 2 × Word)

def repeatWord (A : Word) : ℕ → Word
  | 0 => []
  | k+1 => repeatWord A k ++ A

def blocks (A T : Word) (l : ℕ) : ℕ → Word
  | 0 => repeatWord A l
  | k+1 => blocks A T l k ++ T ++ repeatWord A (l + 2*(k+1))

theorem spell_append (u v : Word) : spell (u++v) = spell u * spell v :=
  FreeGroup.mul_mk.symm

theorem spell_repeat (A : Word) (m : ℕ) : spell (repeatWord A m) = spell A ^ m := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [repeatWord,spell_append,ih,pow_succ]

theorem blocks_mem {Q : Type} [Group Q] (f : F₂ →* Q) (H : Subgroup Q)
    {A T : Word} (ha : value f A ∈ H) (ht : value f T ∈ H) (l k : ℕ) :
    value f (blocks A T l k) ∈ H := by
  induction k with
  | zero =>
    rw [blocks,value,spell_repeat,map_pow]
    exact H.pow_mem ha _
  | succ k ih =>
    rw [blocks,value,spell_append,spell_append,spell_repeat,map_mul,map_mul,map_pow]
    exact H.mul_mem (H.mul_mem ih ht) (H.pow_mem ha _)

namespace Parameters
variable (P : Parameters)
def text (k : Key) : Word :=
  match k.2 with
  | none => repeatWord k.1 P.p.val
  | some (j,T) => [(j,true)] ++ blocks k.1 T (P.n+j.val) P.gaps
def relation (k : Key) : F₂ := spell (P.text k)

theorem first_word (A : Word) : P.relation (A,none) = spell A ^ P.p.val :=
  spell_repeat _ _
theorem second_word (A T : Word) (i : Fin 2) :
    P.relation (A,some (i,T)) =
      FreeGroup.of i * spell (blocks A T (P.n+i.val) P.gaps) :=
  spell_append _ _

def kernel (S : Set Key) : Subgroup F₂ := normalClosure (P.relation '' S)
instance normal (S : Set Key) : (P.kernel S).Normal := normalClosure_normal
abbrev stage (S : Set Key) := F₂ ⧸ P.kernel S
abbrev mapAt (S : Set Key) : F₂ →* P.stage S := QuotientGroup.mk' _

/-- The extra exclusion on the second letter is made independently
of the exclusion on the double coset of T. -/
def allowed (S : Set Key) (A : Word) (i : Fin 2) (T : Word) : Prop :=
  let f := P.mapAt S
  let a := value f A
  let g := f (FreeGroup.of i)
  T ∈ transversal f a (P.d * A.length) ∧
    g ∉ zpowers a ∧ (i = 0 ∨ ¬ DC a (f x) g) ∧ ¬ DC a g (value f T)

def newAt (S : Set Key) (k : ℕ) : Set Key :=
  {e | e.1 ∈ periods (P.mapAt S) k ∧
    match e.2 with
    | none => True
    | some (i,T) => P.allowed S e.1 i T}

def catalog : ℕ → Set Key
  | 0 => ∅
  | k+1 => catalog k ∪ P.newAt (catalog k) (k+1)

abbrev G (k : ℕ) := P.stage (P.catalog k)
abbrev q (k : ℕ) := P.mapAt (P.catalog k)

theorem addition_finite (S : Set Key) (k : ℕ) : (P.newAt S k).Finite := by
  let fields : Set (Option (Fin 2 × Word)) :=
    insert none (some '' (univ ×ˢ {w | w.length ≤ P.d*k}))
  have fin : fields.Finite :=
    (((finite_univ (α := Fin 2)).prod (finite_bound _)).image _).insert _
  apply ((finite_size k).prod fin).subset
  rintro ⟨A,_|⟨i,T⟩⟩ ⟨ha,ht⟩
  · exact ⟨ha.1.1,Or.inl rfl⟩
  have hl : A.length = k := ha.1.1
  change P.allowed S A i T at ht
  have hle := ht.1.1.2.1
  rw [hl] at hle
  exact ⟨hl,Or.inr ⟨(i,T),⟨trivial,hle⟩,rfl⟩⟩

theorem prefix_finite (k : ℕ) : (P.catalog k).Finite := by
  induction k with
  | zero => exact finite_empty
  | succ k ih =>
    rw [catalog]
    exact ih.union (P.addition_finite _ _)

theorem ascending : Monotone P.catalog := by
  apply monotone_nat_of_le_succ
  intro k
  rw [catalog]
  exact subset_union_left

theorem prefix_bound {e : Key} {k : ℕ} (h : e ∈ P.catalog k) : e.1.length ≤ k := by
  induction k with
  | zero => exact (notMem_empty e h).elim
  | succ k ih =>
    rw [catalog] at h
    rcases h with h|h
    · exact Nat.le_succ_of_le (ih h)
    exact le_of_eq h.1.1.1

theorem first_rank {e : Key} {k : ℕ} (h : e ∈ P.catalog k) :
    ∃ j, e.1.length = j+1 ∧ e ∈ P.newAt (P.catalog j) (j+1) := by
  induction k with
  | zero => exact (notMem_empty e h).elim
  | succ k ih =>
    rw [catalog] at h
    exact h.elim ih (fun a => ⟨k,a.1.1.1,a⟩)

end Parameters
end
end IU1077.Graded
