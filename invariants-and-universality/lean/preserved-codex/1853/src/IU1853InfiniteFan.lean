import IU1853BinaryTypes

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

theorem stem_succ (x : BaireCode) (n : ℕ) :
    stem x (n+1) = stem x n ++ [x n] :=
  List.ofFn_succ_last (f := fun j : Fin (n+1) => x j.val)

/-- On a well-founded tree, every infinite set of nodes meets infinitely
many distinct child cones above some stem. Pick a point in each of the
chosen cones in increasing order of the child labels. -/
theorem infinite_fan_of_wellFounded {T : Set (List ℕ)} (ht : NatTree T)
    (hw : WellFoundedTree T) {A : Set (List ℕ)} (hAT : A ⊆ T) (hA : A.Infinite) :
    ∃ (s : List ℕ) (k : ℕ → ℕ) (a : ℕ → List ℕ), StrictMono k ∧
      (∀ n, a n ∈ A) ∧ ∀ n, s ++ [k n] <+: a n := by
  classical
  let cone (s : List ℕ) := {a ∈ A | s <+: a}
  by_contra hno
  have descend (s : List ℕ) (hs : (cone s).Infinite) :
      ∃ j : ℕ, (cone (s ++ [j])).Infinite := by
    by_contra hn
    have hfin (j : ℕ) : (cone (s ++ [j])).Finite := by
      by_contra h
      exact hn ⟨j,h⟩
    have unbounded (B : ℕ) : ∃ j > B, (cone (s ++ [j])).Nonempty := by
      by_contra hbound
      apply hs
      have hU : (⋃ j ∈ {i : ℕ | i ≤ B}, cone (s ++ [j])).Finite :=
        (finite_le_nat B).biUnion (fun j _ => hfin j)
      apply (hU.insert s).subset
      rintro a ⟨ha,tail,eq⟩
      cases tail with
      | nil => exact Or.inl (eq.symm.trans (List.append_nil s))
      | cons j t =>
        have ha' : a ∈ cone (s ++ [j]) :=
          ⟨ha,t,by rw [List.append_assoc]; exact eq⟩
        have hj : j ≤ B := le_of_not_gt (fun h => hbound ⟨j,h,a,ha'⟩)
        exact Or.inr (mem_iUnion.2 ⟨j,mem_iUnion.2 ⟨hj,ha'⟩⟩)
    obtain ⟨k,hk,hm⟩ := Nat.exists_strictMono_subsequence unbounded
    choose a ha using hm
    exact hno ⟨s,k,a,hk,fun n => (ha n).1,fun n => (ha n).2⟩
  let L := {s : List ℕ // (cone s).Infinite}
  have hroot : (cone []).Infinite := hA.mono (fun _ ha => ⟨ha,List.nil_prefix⟩)
  choose digit hd using (fun s : L => descend s.val s.property)
  let path : ℕ → L := Nat.rec (motive := fun _ => L) ⟨[],hroot⟩
    (fun _ s => ⟨s.val ++ [digit s],hd s⟩)
  let x : BaireCode := fun n => digit (path n)
  have hpath (n : ℕ) : stem x n = (path n).val := by
    induction n with
    | zero => change stem x 0 = []; simp only [stem,List.ofFn_zero]
    | succ n ih =>
      rw [stem_succ,ih]
  apply hw
  refine ⟨x,fun n => ?_⟩
  rw [hpath]
  obtain ⟨a,ha,hpref⟩ := (path n).property.nonempty
  exact ht hpref (hAT ha)

#print axioms stem_succ
#print axioms infinite_fan_of_wellFounded

end InvariantsUniversality.Return.CountableSeparation
