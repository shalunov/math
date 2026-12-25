import IUPrinted15121ActualPrimitiveResidualExtensionWitnessRoster

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A G H : Type u}
  [AlgebraOf σ A] [AlgebraOf σ G] [AlgebraOf σ H]

namespace ActualPrimitiveMatrix

variable {n m : ℕ} (φ : ActualPrimitiveMatrix σ n m)

theorem actualTerm_read_along_hom (f : Hom σ G H)
    (t : Term σ (Fin n ⊕ Fin m)) (a : Fin n → G) (b : Fin m → G) :
    f.toFun (t.eval (Sum.elim a b)) =
      t.eval (Sum.elim (f.toFun ∘ a) (f.toFun ∘ b)) :=
  (Term.eval_hom f t (Sum.elim a b)).trans
    (congrArg (fun v : Fin n ⊕ Fin m → H => t.eval v)
      (funext (fun i => by cases i <;> rfl)))

/-- Both signs of the actual primitive matrix are reflected by one
injective algebra homomorphism on the original parameter and witness tuples. -/
theorem realizesAt_iff_of_injective_hom (f : Hom σ G H)
    (hf : Function.Injective f.toFun) (a : Fin n → G) (b : Fin m → G) :
    φ.realizesAt (f.toFun ∘ a) (f.toFun ∘ b) ↔ φ.realizesAt a b := by
  have heq (q : Term σ (Fin n ⊕ Fin m) × Term σ (Fin n ⊕ Fin m)) :
      q.1.eval (Sum.elim (f.toFun ∘ a) (f.toFun ∘ b)) =
        q.2.eval (Sum.elim (f.toFun ∘ a) (f.toFun ∘ b)) ↔
      q.1.eval (Sum.elim a b) = q.2.eval (Sum.elim a b) := by
    rw [← actualTerm_read_along_hom f q.1 a b, ← actualTerm_read_along_hom f q.2 a b]
    exact hf.eq_iff
  exact and_congr
    (forall_congr' fun q => forall_congr' fun _ => heq q)
    (forall_congr' fun q => forall_congr' fun _ => not_congr (heq q))

end ActualPrimitiveMatrix

/-- Two arbitrary actual residual algebras embed in one nonempty
power of the same A, on the product of their two actual index sets. -/
theorem actualResidual_jointly_embeds (hG : IsResidualOf σ A G)
    (hH : IsResidualOf σ A H) :
    ∃ (K : Type u) (aK : AlgebraOf σ K),
      let _ : AlgebraOf σ K := aK
      IsResidualOf σ A K ∧
        ∃ (f : Hom σ G K) (g : Hom σ H K),
          Function.Injective f.toFun ∧ Function.Injective g.toFun := by
  obtain ⟨I,⟨i⟩,e,he⟩ := hG
  obtain ⟨J,⟨j⟩,d,hd⟩ := hH
  let f : Hom σ G ((I × J) → A) :=
    ⟨fun x z => e.toFun x z.1,fun o a => funext (fun z => congrFun (e.preserves o a) z.1)⟩
  let g : Hom σ H ((I × J) → A) :=
    ⟨fun x z => d.toFun x z.2,fun o a => funext (fun z => congrFun (d.preserves o a) z.2)⟩
  let ident : Hom σ ((I × J) → A) ((I × J) → A) := ⟨id,fun _ _ => rfl⟩
  refine ⟨(I × J) → A,inferInstance,⟨I × J,⟨(i,j)⟩,ident,fun _ _ h => h⟩,f,g,?_,?_⟩
  · intro x y h
    exact he (funext (fun z => congrFun h (z,j)))
  · intro x y h
    exact hd (funext (fun z => congrFun h (i,z)))

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix.realizesAt_iff_of_injective_hom
#print axioms InvariantsUniversality.ResidualDetector.actualResidual_jointly_embeds
