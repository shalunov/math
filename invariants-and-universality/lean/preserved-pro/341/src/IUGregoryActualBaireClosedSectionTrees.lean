import IUGregoryActualGuardedRootedTreesAndBranches
import Mathlib.Topology.MetricSpace.PiNat
import Lean.Elab.Tactic.Omega

namespace InvariantsUniversality.OpenJoining1042.ClosedTrees
open Set Function TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard

theorem prefix_equiv (p z : Baire) (n : ℕ) :
    finitePrefix z n = finitePrefix p n ↔ z ∈ PiNat.cylinder p n := by
  constructor
  · intro h i hi
    have h₁ : i < (finitePrefix z n).length := by simpa only [finitePrefix,List.length_ofFn] using hi
    have h₂ : i < (finitePrefix p n).length := by simpa only [finitePrefix,List.length_ofFn] using hi
    have hh := congrArg (fun l : Address => l[i]?) h
    rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.some.injEq] at hh
    simpa only [finitePrefix,List.getElem_ofFn] using hh
  · intro h
    apply List.ext_getElem
    · simp [finitePrefix]
    · intro i hi _
      have hn : i < n := by simpa only [finitePrefix,List.length_ofFn] using hi
      simpa only [finitePrefix,List.getElem_ofFn] using h i hn

def sectionCarrier (H : Set (Baire × Baire)) (p : Baire) (w : Address) : Prop :=
  w = [] ∨ ∃ q z : Baire, (q,z) ∈ H ∧
    finitePrefix q w.length = finitePrefix p w.length ∧ finitePrefix z w.length = w

theorem prefix_take (z : Baire) (n m : ℕ) (hm : m ≤ n) :
    (finitePrefix z n).take m = finitePrefix z m := by
  apply List.ext_getElem
  · simp [finitePrefix,hm]
  · intro i h₁ _
    simp only [List.getElem_take,finitePrefix,List.getElem_ofFn]

def sectionTree (H : Set (Baire × Baire)) (p : Baire) : RootedTree where
  carrier := {w | sectionCarrier H p w}
  root := Or.inl rfl
  parent w i hw := by
    rcases hw with h | ⟨q,z,hH,hq,hz⟩
    · simp at h
    · right
      refine ⟨q,z,hH,?_,?_⟩
      · have hl : w.length ≤ (w ++ [i]).length := by simp
        have hh := congrArg (List.take w.length) hq
        rw [prefix_take q _ _ hl,prefix_take p _ _ hl] at hh
        exact hh
      · have hl : w.length ≤ (w ++ [i]).length := by simp
        have hh := congrArg (List.take w.length) hz
        rw [prefix_take z _ _ hl] at hh
        simpa using hh


theorem gregory_prefix_fiber_clopen (n : ℕ) (w : Address) :
    IsClopen {z : Baire | finitePrefix z n=w} := by
  by_cases hit : ∃ p : Baire,finitePrefix p n=w
  · obtain ⟨p,hp⟩ := hit
    have eq : {z : Baire | finitePrefix z n=w}=PiNat.cylinder p n := by
      ext z
      exact hp ▸ prefix_equiv p z n
    rw [eq]
    refine ⟨?_,PiNat.isOpen_cylinder (fun _=>ℕ) p n⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi fun _ _=>isClosed_singleton
  · have eq : {z : Baire | finitePrefix z n=w}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hit ⟨a,ha⟩
    rw [eq]
    exact isClopen_empty

private theorem gregory_constant_clopen {X : Type*} [TopologicalSpace X] (P : Prop) :
    IsClopen {_x : X | P} := by
  by_cases h : P
  · simpa only [h,Set.ofPred_true] using (isClopen_univ : IsClopen (univ : Set X))
  · simpa only [h,Set.ofPred_false] using (isClopen_empty : IsClopen (∅ : Set X))

theorem section_clopen (H : Set (Baire × Baire)) (w : Address) :
    IsClopen {p : Baire | w ∈ (sectionTree H p).carrier} := by
  by_cases hw : w = []
  · simp only [hw,sectionTree,mem_ofPred_eq,sectionCarrier,true_or]
    exact isClopen_univ
  · let G : Set Address := {r | ∃ q z : Baire, (q,z) ∈ H ∧
        finitePrefix q w.length = r ∧ finitePrefix z w.length = w}
    have he : {p : Baire | w ∈ (sectionTree H p).carrier} =
        {p : Baire | p ∈ (fun r : Address => {p : Baire | r ∈ G}) (finitePrefix p w.length)} := by
      ext p
      simp [sectionTree,sectionCarrier,G,hw]
    rw [he]
    exact select_clopen (fun p => finitePrefix p w.length) (gregory_prefix_fiber_clopen _) _
      (fun r => gregory_constant_clopen (r ∈ G))

theorem section_branch_iff {H : Set (Baire × Baire)} (hH : IsClosed H) (p z : Baire) :
    Branch (sectionTree H p) z ↔ (p,z) ∈ H := by
  constructor
  · intro h
    by_contra hz
    let D : Set (Set Baire) := {s | ∃ (x : Baire) (n : ℕ), s = PiNat.cylinder x n}
    have hb : IsTopologicalBasis D := PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)
    have hz' : (p,z) ∈ Hᶜ := hz
    obtain ⟨_, ⟨U,hU,V,hV,rfl⟩, ⟨hp,hz⟩, hsub⟩ :=
      (hb.prod hb).exists_subset_of_mem_open hz' hH.isOpen_compl
    obtain ⟨q,n,rfl⟩ := hU
    obtain ⟨w,m,rfl⟩ := hV
    let k := max n m + 1
    have hk : 0 < k := Nat.zero_lt_succ _
    have hcard : (finitePrefix z k).length = k := List.length_ofFn
    rcases h k with h0 | ⟨q',z',hh,hq',hz'⟩
    · have hz := congrArg List.length h0
      simp only [hcard,List.length_nil] at hz
      omega
    · rw [hcard] at hq' hz'
      have hp' := (prefix_equiv p q' k).mp hq'
      have hzz := (prefix_equiv z z' k).mp hz'
      have nk : n ≤ k := (le_max_left n m).trans (Nat.le_succ _)
      have mk : m ≤ k := (le_max_right n m).trans (Nat.le_succ _)
      have hzProduct : (q',z') ∈ PiNat.cylinder q n ×ˢ PiNat.cylinder w m :=
        ⟨fun i hi => (hp' i (lt_of_lt_of_le hi nk)).trans (hp i hi),
          fun i hi => (hzz i (lt_of_lt_of_le hi mk)).trans (hz i hi)⟩
      exact (hsub hzProduct) hh
  · intro h n
    right
    exact ⟨p,z,h,rfl,by simp [finitePrefix]⟩

end InvariantsUniversality.OpenJoining1042.ClosedTrees
