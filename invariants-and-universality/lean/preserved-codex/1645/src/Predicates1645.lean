import BooleanChoice1645
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Finite diagrams in a countable language. The parameter sets may
vary. We use semantic predicates so projection is ordinary existential
quantification, including in the zero-parameter case. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.History
open Set Cardinal
universe u
variable {R I X S T : Type u} (a : R → (I → X) → Prop)
open scoped Classical

abbrev Pr (S X : Type u) := (S → X) → Prop

def more (x : S → X) (y : X) : Option S → X := fun i => i.elim y x

def project (f : Pr (Option S) X) : Pr S X := fun x => ∃ y, f (more x y)

def pull (k : S → T) (f : Pr S X) : Pr T X := fun x => f (x ∘ k)

def stage : ℕ → (S : Type u) → Set (Pr S X)
  | 0, S => insert (fun _ => True)
    (range (fun p : R × (I → S) => fun x : S → X => a p.1 (x ∘ p.2)))
  | n+1, S => stage n S ∪
    range (fun r : (stage n S) × (stage n S) =>
      fun x => r.1.val x ∧ r.2.val x) ∪
    range (fun r : stage n S => fun x => ¬r.val x) ∪
    range (fun r : stage n (Option S) => project r.val)

theorem stage_count [Countable R] [Finite I] (n : ℕ) (S : Type u) [Countable S] :
    (stage a n S).Countable := by
  induction n generalizing S with
  | zero => exact (countable_range _).insert _
  | succ n ih =>
    have := (ih S).to_subtype
    have := (ih (Option S)).to_subtype
    exact (((ih S).union (countable_range _)).union (countable_range _)).union (countable_range _)

theorem stage_pull {n : ℕ} (k : S → T) {f : Pr S X} (h : f ∈ stage a n S) :
    pull k f ∈ stage a n T := by
  induction n generalizing S T with
  | zero =>
    rw [stage] at *
    rcases h with rfl | ⟨p,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨(p.1,k ∘ p.2),rfl⟩
  | succ n ih =>
    rw [stage] at *
    rcases h with ((h|⟨⟨f,g⟩,rfl⟩)|⟨f,rfl⟩)|⟨f,rfl⟩
    · exact .inl (.inl (.inl (ih k h)))
    · exact .inl (.inl (.inr ⟨(⟨_,ih k f.property⟩,⟨_,ih k g.property⟩),rfl⟩))
    · exact .inl (.inr ⟨⟨_,ih k f.property⟩,rfl⟩)
    · refine .inr ⟨⟨_,ih (Option.map k) f.property⟩,?_⟩
      change project (pull (Option.map k) f.val) = pull k (project f.val)
      funext x
      unfold pull project
      apply congrArg Exists
      funext y
      exact congrArg f.val (funext fun i => by cases i <;> rfl)

def Language (S : Type u) : Set (Pr S X) := ⋃ n, stage a n S

theorem language_count [Countable R] [Finite I] (S : Type u) [Countable S] :
    Countable (Language a S) := (countable_iUnion (fun n => stage_count a n S)).to_subtype

variable {a} {f g : Pr S X}

theorem raiseStage {n m : ℕ} (h : f ∈ stage a n S) (e : n ≤ m) : f ∈ stage a m S := by
  induction e with
  | refl => exact h
  | step _ ih => rw [stage]; exact .inl (.inl (.inl ih))

theorem Language.truth : (fun _ => True) ∈ Language a S :=
  mem_iUnion.mpr ⟨0,by rw [stage]; exact .inl rfl⟩

theorem Language.atom (r : R) (k : I → S) : (fun x => a r (x ∘ k)) ∈ Language a S :=
  mem_iUnion.mpr ⟨0,by rw [stage]; exact .inr ⟨(r,k),rfl⟩⟩

theorem Language.and (hf : f ∈ Language a S) (hg : g ∈ Language a S) :
    (fun x => f x ∧ g x) ∈ Language a S := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hf
  obtain ⟨m,hm⟩ := mem_iUnion.mp hg
  refine mem_iUnion.mpr ⟨max n m + 1,?_⟩
  rw [stage]
  exact .inl (.inl (.inr ⟨(⟨_,raiseStage hn (le_max_left _ _)⟩,
    ⟨_,raiseStage hm (le_max_right _ _)⟩),rfl⟩))

theorem Language.neg (hf : f ∈ Language a S) : (fun x => ¬f x) ∈ Language a S := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hf
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  rw [stage]
  exact .inl (.inr ⟨⟨_,hn⟩,rfl⟩)

theorem Language.subst (hf : f ∈ Language a S) (k : S → T) : pull k f ∈ Language a T := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hf
  exact mem_iUnion.mpr ⟨n,stage_pull a k hn⟩

theorem Language.proj {f : Pr (Option S) X} (hf : f ∈ Language a (Option S)) :
    project f ∈ Language a S := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hf
  refine mem_iUnion.mpr ⟨n+1,?_⟩
  rw [stage]
  exact .inr ⟨⟨_,hn⟩,rfl⟩

theorem Language.fin {J : Type u} (s : Finset J) (p : J → Pr S X)
    (hp : ∀ j ∈ s, p j ∈ Language a S) : (fun x => ∀ j ∈ s, p j x) ∈ Language a S := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true] using
      (Language.truth (S := S) (a := a))
  | @insert j s _ ih =>
    simp only [Finset.forall_mem_insert] at *
    exact Language.and hp.1 (ih hp.2)

end IU1645.History
end
#print axioms IU1645.History.language_count
#print axioms IU1645.History.Language.proj
