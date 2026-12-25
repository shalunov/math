import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Pairing

open Set Function
open scoped Classical

universe u v

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin

/-- A rule becomes active when all of its finitely many named premises
are present. Its alternatives may be countably infinite, or empty for a
primitive clash. The same row type is used throughout the construction. -/
structure FrontierRule (A : Type u) where
  premises : Finset A
  alternatives : Set A

namespace FrontierRule

variable {A : Type u} {J : Type v} [DecidableEq A]

/-- `closes` is meant to be *certified* refutation, not semantic
unsatisfiability. The only rule-specific step below needs to combine
actual witnesses for all immediate alternatives into one refutation. -/
def RespectsClosure (q : FrontierRule A) (closes : Finset A → Prop) : Prop :=
  ∀ s, q.premises ⊆ s → (∀ a ∈ q.alternatives, closes (insert a s)) → closes s

private theorem step_exists (q : FrontierRule A) {closes : Finset A → Prop}
    (hq : q.RespectsClosure closes) (s : Finset A) (hs : ¬ closes s) :
    ∃ t : Finset A,s ⊆ t ∧ ¬ closes t ∧
      (q.premises ⊆ s → ∃ a ∈ q.alternatives,a ∈ t) := by
  by_cases hp : q.premises ⊆ s
  · have hn : ¬ ∀ a ∈ q.alternatives,closes (insert a s) := fun h=>hs (hq s hp h)
    have ex : ∃ a ∈ q.alternatives,¬ closes (insert a s) := by
      by_contra h
      apply hn
      intro a ha
      by_contra hn'
      exact h ⟨a,ha,hn'⟩
    obtain ⟨a,ha,hopen⟩ := ex
    exact ⟨insert a s,fun b hb=>Finset.mem_insert_of_mem hb,hopen,
      fun _=>⟨a,ha,Finset.mem_insert_self a s⟩⟩
  · exact ⟨s,fun _ h=>h,hs,fun h=>False.elim (hp h)⟩

/-- One fair construction, starting from the prescribed finite sequent.
Every finite subset of the final branch fits in one open frontier. This
is stronger than only ruling out an individual fast clash at each step. -/
theorem exists_closed_branch_from_open_frontier {closes : Finset A → Prop}
    (mono : Monotone closes) [Countable J] [Nonempty J]
    (rule : J → FrontierRule A) (hRule : ∀ j,(rule j).RespectsClosure closes)
    (seed : Finset A) (hSeed : ¬ closes seed) :
    ∃ S : Set A,
      (↑seed : Set A) ⊆ S ∧
      (∀ s : Finset A,(↑s : Set A) ⊆ S → ¬ closes s) ∧
      ∀ j : J,(↑(rule j).premises : Set A) ⊆ S →
        ∃ a ∈ (rule j).alternatives,a ∈ S := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let agenda : ℕ → J := fun i=>e (Nat.unpair i).1
  let OpenFrontier := {s : Finset A // ¬ closes s}
  let advance (i : ℕ) (s : OpenFrontier) : OpenFrontier :=
    let h := step_exists (rule (agenda i)) (hRule (agenda i)) s.val s.property
    ⟨h.choose,h.choose_spec.2.1⟩
  have adv (i : ℕ) (s : OpenFrontier) :
      s.val ⊆ (advance i s).val ∧
        ((rule (agenda i)).premises ⊆ s.val →
          ∃ a ∈ (rule (agenda i)).alternatives,a ∈ (advance i s).val) := by
    let h := step_exists (rule (agenda i)) (hRule (agenda i)) s.val s.property
    exact ⟨h.choose_spec.1,h.choose_spec.2.2⟩
  let path : ℕ → OpenFrontier := Nat.rec ⟨seed,hSeed⟩ advance
  have next (i : ℕ) : path (i+1)=advance i (path i) := rfl
  have grows (i : ℕ) : (path i).val ⊆ (path (i+1)).val := by
    rw [next]
    exact (adv i (path i)).1
  have grow : Monotone (fun i=>(path i).val) :=
    monotone_nat_of_le_succ grows
  let S : Set A := ⋃ i : ℕ, (↑(path i).val : Set A)
  have whole (s : Finset A) (hs : (↑s : Set A) ⊆ S) : ∃ i,s ⊆ (path i).val := by
    have find (a : s) : ∃ i,a.val ∈ (path i).val := by
      exact mem_iUnion.mp (hs a.property)
    choose rank hr using find
    let level := Finset.univ.sup rank
    refine ⟨level,fun a ha=>?_⟩
    let b : s := ⟨a,ha⟩
    have le : rank b ≤ level := Finset.le_sup (f:=rank) (Finset.mem_univ b)
    exact grow le (hr b)
  refine ⟨S,fun a ha=>mem_iUnion.mpr ⟨0,ha⟩,?_,?_⟩
  · intro s hs hclosed
    obtain ⟨i,hi⟩ := whole s hs
    exact (path i).property (mono hi hclosed)
  · intro j hj
    obtain ⟨i,hi⟩ := whole _ hj
    obtain ⟨n,hn⟩ := he j
    let k := Nat.pair n i
    have hk : i ≤ k := Nat.right_le_pair n i
    have job : agenda k=j := by
      change e (Nat.unpair (Nat.pair n i)).1=j
      rw [Nat.unpair_pair]
      exact hn
    have hAt : (rule (agenda k)).premises ⊆ (path k).val := by
      rw [job]
      exact fun a ha=>grow hk (hi ha)
    obtain ⟨a,ha,has⟩ := (adv k (path k)).2 hAt
    refine ⟨a,job ▸ ha,mem_iUnion.mpr ⟨k+1,?_⟩⟩
    rw [next]
    exact has

end FrontierRule
end InvariantsUniversality.GregoryFragment.AdmissibleHenkin

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.FrontierRule.exists_closed_branch_from_open_frontier
