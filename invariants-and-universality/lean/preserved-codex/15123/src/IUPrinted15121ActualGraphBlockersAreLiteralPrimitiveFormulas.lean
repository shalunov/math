import IUPrinted15121ActualBurrisFiniteBlockerAxiomSchemeAndPrimitiveClosure

open Set FirstOrder

namespace InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.GraphBlocker

universe u v
noncomputable section

variable {σ : Signature.{v}} {n : ℕ}

/-- The graph blocker is itself a genuine primitive formula in the
same signature. Its finite marked variables are reindexed, never
replaced by a name for an assumed satisfiability property. -/
theorem exists_actual_primitive_formula (k : GraphBlocker.{u,v} σ n) :
    ∃ (m : ℕ) (φ : ActualPrimitiveMatrix σ n m),
      ∀ (H : Type u) [AlgebraOf σ H] (a : Fin n → H),
        φ.originalPrimitiveFormula.Realize a ↔ k.originalExistentialFormula.Realize a := by
  classical
  let _ : Fintype k.Vars := Fintype.ofFinite _
  let _ : Fintype k.Premises := Fintype.ofFinite _
  let m := Fintype.card k.Vars
  let e : k.Vars ≃ Fin m := Fintype.equivFin k.Vars
  let linkEq (i : Fin n) : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m) :=
    (.var (.inr (e (k.link i))),.var (.inl i))
  let atomEq (q : k.Premises) : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m) :=
    (.var (.inr (e (k.atom q).output)),
      .app (k.atom q).op (fun i => .var (.inr (e ((k.atom q).input i)))))
  let sepEq (p : k.Vars × k.Vars) : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m) :=
    (.var (.inr (e p.1)),.var (.inr (e p.2)))
  let pos : Finset (Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m)) :=
    Finset.univ.image linkEq ∪ Finset.univ.image atomEq
  let neg : Finset (Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m)) :=
    k.separates.elim ∅ (fun p => {sepEq p})
  let φ : ActualPrimitiveMatrix σ n m := ⟨pos,neg⟩
  refine ⟨m,φ,fun H _ a => ?_⟩
  have read (b : Fin m → H) : φ.realizesAt a b ↔ k.At a (b ∘ e) := by
    have hLink (i : Fin n) : linkEq i ∈ pos :=
      Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hAtom (q : k.Premises) : atomEq q ∈ pos :=
      Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
    constructor
    · rintro ⟨hp,hn⟩
      refine ⟨fun i => hp _ (hLink i),fun q => hp _ (hAtom q),?_⟩
      cases h : k.separates with
      | none => trivial
      | some p =>
        have hs : sepEq p ∈ neg := by simp [neg,h]
        exact hn _ hs
    · rintro ⟨hl,hg,hs⟩
      refine ⟨?_,?_⟩
      · intro q hq
        change q ∈ pos at hq
        rcases Finset.mem_union.1 hq with hq | hq
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hq
          exact hl i
        · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hq
          exact hg i
      · intro q hq
        change q ∈ neg at hq
        cases h : k.separates with
        | none =>
          have he : q ∈ (∅ : Finset _) := by simpa only [neg,h,Option.elim_none] using hq
          exact (Finset.notMem_empty _ he).elim
        | some p =>
          have he : q = sepEq p := by
            simpa only [neg,h,Option.elim_some,Finset.mem_singleton] using hq
          subst q
          rw [h] at hs
          exact hs
  rw [φ.originalPrimitiveFormula_realize_iff,k.originalExistentialFormula_realize_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b ∘ e,(read b).1 hb⟩
  · rintro ⟨b,hb⟩
    let t := b ∘ e.symm
    have hr : t ∘ e = b := funext (fun i => congrArg b (e.symm_apply_apply i))
    exact ⟨t,(read t).2 (hr.symm ▸ hb)⟩

end
end InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.GraphBlocker

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.GraphBlocker.exists_actual_primitive_formula
