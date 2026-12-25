import IUPrinted15121ActualMalcevTermCommutesWithAllOperations
import Mathlib.Algebra.BigOperators.Pi

open scoped BigOperators

namespace InvariantsUniversality.ResidualDetector.ActualDifferenceTerm

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

private theorem origin_add_assoc (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o x y z : A) :
    eval3 d (eval3 d x o y) o z = eval3 d x o (eval3 d y o z) := by
  simpa only [hd.left,hd.right] using (self_interchange hAb d hd x o y o o o o o z)

private theorem origin_add_comm (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o x y : A) : eval3 d x o y = eval3 d y o x := by
  simpa only [hd.left,hd.right] using (self_interchange hAb d hd o o x o o o y o o)

private theorem origin_right_inverse (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o x : A) : eval3 d x o (eval3 d o x o) = o := by
  simpa only [hd.left,hd.right] using (self_interchange hAb d hd x o o o o o o x o)

/-- Gumm's actual additive group from the ternary term at the chosen
origin. The group operations are not claimed parameter-free. -/
def actualOriginGroup (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o : A) : AddCommGroup A where
  zero := o
  add x y := eval3 d x o y
  neg x := eval3 d o x o
  sub x y := eval3 d x o (eval3 d o y o)
  add_assoc x y z := origin_add_assoc hAb d hd o x y z
  add_comm x y := origin_add_comm hAb d hd o x y
  zero_add x := hd.left o x
  add_zero x := hd.right x o
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel x :=
    (origin_add_comm hAb d hd o _ x).trans (origin_right_inverse hAb d hd o x)
  nsmul := @nsmulRec A ⟨o⟩ ⟨fun x y => eval3 d x o y⟩
  zsmul := @zsmulRec A ⟨o⟩ ⟨fun x y => eval3 d x o y⟩ ⟨fun x => eval3 d o x o⟩
    (@nsmulRec A ⟨o⟩ ⟨fun x y => eval3 d x o y⟩)

theorem actualOriginGroup_difference (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o x y z : A) :
    let _ : AddCommGroup A := actualOriginGroup hAb d hd o
    eval3 d x y z = x - y + z := by
  change eval3 d x y z = eval3 d (eval3 d x o (eval3 d o y o)) o z
  have h1 : eval3 d x o (eval3 d o y o) = eval3 d x y o := by
    simpa only [hd.left,hd.right] using (self_interchange hAb d hd x o o o o o o y o)
  have h2 : eval3 d (eval3 d x y o) o z = eval3 d x y z := by
    simpa only [hd.left,hd.right] using (self_interchange hAb d hd x y o o o o o o z)
  exact ((congrArg (fun a => eval3 d a o z) h1).trans h2).symm

/-- Actual constant and additive endomorphism for *each* named
primitive operation, including arity zero. -/
theorem actual_affine_operation_formula (hAb : TermAbelian σ A) (d : Term σ (Fin 3))
    (hd : Malcev d A) (o : A) :
    let _ : AddCommGroup A := actualOriginGroup hAb d hd o
    ∀ p : σ.Op, ∃ (c : A) (t : Fin (σ.arity p) → A →+ A),
      ∀ x : Fin (σ.arity p) → A, AlgebraOf.eval p x = c + ∑ i, t i (x i) := by
  intro grp p
  let G := Fin (σ.arity p) → A
  let f : G → A := AlgebraOf.eval p
  let c : A := f 0
  have hAdd (x y : G) : f (x + y) = f x - c + f y := by
    have h := commutes_with_actual_terms hAb d hd (.app p Term.var) x (0 : G) y
    change f (x + y) = eval3 d (f x) c (f y) at h
    exact h.trans (actualOriginGroup_difference hAb d hd o _ _ _)
  let linearPart : G →+ A :=
    { toFun := fun x => f x - c
      map_zero' := sub_self c
      map_add' := fun x y => by
        change f (x + y) - c = (f x - c) + (f y - c)
        rw [hAdd,add_sub_assoc] }
  let component (i : Fin (σ.arity p)) : A →+ G :=
    { toFun := fun a => Function.update (0 : G) i a
      map_zero' := by
        funext j
        by_cases h : j = i
        · subst j
          exact Function.update_self _ _ _
        · exact Function.update_of_ne h _ _
      map_add' := fun a b => by
        funext j
        dsimp only [G]
        by_cases h : j = i
        · subst j
          simp only [Pi.add_apply,Function.update_self]
        · simp only [Pi.add_apply,Function.update_of_ne h]
          exact (zero_add (0 : A)).symm }
  refine ⟨c,fun i => linearPart.comp (component i),fun x => ?_⟩
  have hCoord : (∑ i : Fin (σ.arity p), component i (x i)) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact Function.update_self _ _ _
    · intro i _ hi
      exact Function.update_of_ne (Ne.symm hi) _ _
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hSum : linearPart x = ∑ i : Fin (σ.arity p), linearPart (component i (x i)) :=
    (congrArg linearPart hCoord.symm).trans (map_sum linearPart _ _)
  change f x = c + ∑ i : Fin (σ.arity p), linearPart (component i (x i))
  rw [← hSum]
  change f x = c + (f x - c)
  exact (sub_add_cancel (f x) c).symm.trans (add_comm (f x - c) c)

/-- The exact affine coefficients needed by the printed host proof,
now from the genuinely modular variety hypothesis and δ=0 alone,
with an origin chosen in the same underlying A. -/
theorem actual_affine_coefficients_of_modular_zero_total_commutator {T : Set (Equation σ)}
    (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∀ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b → a = b) (o : A) :
    ∃ G : AddCommGroup A,
      let _ : AddCommGroup A := G
      ∀ p : σ.Op, ∃ (c : A) (t : Fin (σ.arity p) → A →+ A),
        ∀ x : Fin (σ.arity p) → A, AlgebraOf.eval p x = c + ∑ i, t i (x i) := by
  obtain ⟨d,hl,hr⟩ := exists_actual_malcev_term_of_modular_zero_total_commutator hA hT hδ
  let hAb : TermAbelian σ A := actual_term_abelian_of_zero_total_commutator hδ
  let hd : Malcev d A := ⟨hl,hr⟩
  exact ⟨actualOriginGroup hAb d hd o,actual_affine_operation_formula hAb d hd o⟩

end
end InvariantsUniversality.ResidualDetector.ActualDifferenceTerm

#print axioms InvariantsUniversality.ResidualDetector.ActualDifferenceTerm.actualOriginGroup_difference
#print axioms InvariantsUniversality.ResidualDetector.ActualDifferenceTerm.actual_affine_coefficients_of_modular_zero_total_commutator
