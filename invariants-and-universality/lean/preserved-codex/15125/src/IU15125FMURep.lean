import IU15125FMFilter

namespace InvariantsUniversality.ResidualDetector.Whole

open Filter
universe u v
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

/-- On an ultrafilter, every function into a finite set is equal to
one constant almost everywhere. Hence only as many classes can remain
as there are values in the common finite target. -/
theorem ultra_reps {I D : Type u} [Finite D] (f : I → A → D) (U : Ultrafilter I)
    (γ : Congruence σ A) (h : ∀ x y, {i | f i x = f i y} ∈ U → γ.Rel x y) (hne : Nonempty A) :
    ∃ z : Fin (Nat.card D) → A, ∀ a, ∃ i, γ.Rel a (z i) := by
  classical
  have get (a : A) : ∃ d : D, ∀ᶠ i in U, f i a = d :=
    (U.eventually_exists_iff (P := fun d i => f i a = d)).mp
      (Eventually.of_forall (fun i => ⟨f i a,rfl⟩))
  choose c hc using get
  let _ := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card]
  let e := Fintype.equivFin D
  refine ⟨fun i => Function.invFun c (e.symm i),fun a => ⟨e (c a),?_⟩⟩
  simp only [e.symm_apply_apply]
  apply h
  have k := hc (Function.invFun c (c a))
  rw [show c (Function.invFun c (c a)) = c a from Function.invFun_eq ⟨a,rfl⟩] at k
  exact ((hc a).and k).mono (fun _ hij => hij.1.trans hij.2.symm)

end InvariantsUniversality.ResidualDetector.Whole
