import IU156Conjugation
import Mathlib.Data.Nat.Pairing
import Mathlib.Basic.Countable.Defs

/-! §16.3.9. Real codes for group identities and finite tests for satisfaction. -/
set_option autoImplicit false
set_option warningAsError true

open IU.Root.Ch17.JointGroups.Boundary
universe u v
namespace IU1639

/-- Prefix each constructor by a different tag. -/
def wordCode : GroupWord → ℕ
  | .one => Nat.pair 0 0
  | .var i => Nat.pair 1 i
  | .inv p => Nat.pair 2 (wordCode p)
  | .mul p q => Nat.pair 3 (Nat.pair (wordCode p) (wordCode q))

theorem wordCode_injective : Function.Injective wordCode := by
  intro p q
  induction p generalizing q with
  | one => cases q <;> simp [wordCode]
  | var i => cases q <;> simp [wordCode]
  | inv p ih =>
    cases q <;> simp [wordCode]
    exact fun h => ih h
  | mul a b ihp ihq =>
    cases q <;> simp [wordCode]
    exact fun hp hq => ⟨ihp hp, ihq hq⟩

theorem word_countable : Countable GroupWord := wordCode_injective.countable

def equationCode : (GroupWord × GroupWord) ↪ ℕ where
  toFun e := Nat.pair (wordCode e.1) (wordCode e.2)
  inj' := by
    intro a b h
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext (wordCode_injective h₁) (wordCode_injective h₂)

/-- Each literal identity set, before closure under consequence, has a real code. -/
def encode : Set (GroupWord × GroupWord) ↪ Set ℕ :=
  ⟨Set.image equationCode, equationCode.injective.image_injective⟩

theorem equationCode_mem (E : Set (GroupWord × GroupWord)) (e : GroupWord × GroupWord) :
    equationCode e ∈ encode E ↔ e ∈ E :=
  ⟨fun ⟨_, ha, he⟩ => equationCode.injective he ▸ ha, fun h => ⟨e, h, rfl⟩⟩

def arity : GroupWord → ℕ
  | .one => 0
  | .var i => i + 1
  | .inv p => arity p
  | .mul p q => max (arity p) (arity q)

def equationArity (e : GroupWord × GroupWord) : ℕ := max (arity e.1) (arity e.2)

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- Evaluation only uses the specified initial segment. The two groups may
belong to different universes. -/
theorem eval_finite (f : G →* H) (x : ℕ → G) (y : ℕ → H) (p : GroupWord)
    (h : ∀ i < arity p, f (x i) = y i) : f (p.eval x) = p.eval y := by
  induction p with
  | one => exact map_one f
  | var i => exact h i (Nat.lt_succ_self i)
  | inv p ih => exact (map_inv f _).trans (congrArg Inv.inv (ih h))
  | mul p q ihp ihq =>
    have hp := ihp (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)))
    have hq := ihq (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))
    rw [GroupWord.eval, GroupWord.eval, map_mul, hp, hq]

/-- Every injective multiplication-preserving map both preserves and reflects
individual equations on the transported finite assignments. -/
theorem equation_iff (f : G ↪ H) (hf : ∀ x y, f (x * y) = f x * f y)
    (x : ℕ → G) (y : ℕ → H) (e : GroupWord × GroupWord)
    (h : ∀ i < equationArity e, f (x i) = y i) :
    e.1.eval x = e.2.eval x ↔ e.1.eval y = e.2.eval y := by
  let m : G →* H := MonoidHom.mk' f hf
  have hm : Function.Injective m := f.injective
  rw [← hm.eq_iff,
    eval_finite m x y e.1 (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
    eval_finite m x y e.2 (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]

def extendTuple {n : ℕ} (x : Fin n → G) (i : ℕ) : G :=
  if hi : i < n then x ⟨i, hi⟩ else 1

/-- Testing a group against the real code requires only finite tuples of
carrier elements, including the empty tuple for constant equations. -/
theorem models_iff_finite (E : Set (GroupWord × GroupWord)) (G : Type u) [Group G] :
    GroupModels E G ↔ ∀ e, equationCode e ∈ encode E →
      ∀ x : Fin (equationArity e) → G, e.1.eval (extendTuple x) = e.2.eval (extendTuple x) := by
  constructor
  · exact fun h e he x => h e ((equationCode_mem E e).mp he) (extendTuple x)
  · intro h e he y
    let x : Fin (equationArity e) → G := fun i => y i.val
    have ht (i : ℕ) (hi : i < equationArity e) : extendTuple x i = y i :=
      dite_eq_left hi
    exact (equation_iff (Function.Embedding.refl G) (fun _ _ => rfl)
      (extendTuple x) y e ht).mp (h e ((equationCode_mem E e).mpr he) x)

end IU1639
#print axioms IU1639.wordCode_injective
#print axioms IU1639.word_countable
#print axioms IU1639.equationCode_mem
#print axioms IU1639.eval_finite
#print axioms IU1639.equation_iff
#print axioms IU1639.models_iff_finite
