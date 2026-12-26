import IU15125FMQuot

/-! The diagonal congruence on the algebra of related pairs, in the
zero-centralization case of Freese–McKenzie, Theorem 4.9. -/

namespace InvariantsUniversality.ResidualDetector.Whole
universe u v
noncomputable section
open Relation
variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A]

theorem parallel_steps {ι : Type} [Fintype ι] {B : Type u} (r : B → B → Prop)
    (hr : ∀ b, r b b) (x y : ι → B) (h : ∀ i, ReflTransGen r (x i) (y i)) :
    ReflTransGen (fun (a b : ι → B) => ∀ i, r (a i) (b i)) x y := by
  classical
  let mix (s : Finset ι) (i : ι) := if i ∈ s then y i else x i
  have H (s : Finset ι) :
      ReflTransGen (fun (a b : ι → B) => ∀ i, r (a i) (b i)) x (mix s) := by
    induction s using Finset.induction_on with
    | empty => simp [mix]; exact .refl
    | insert i s hi ih =>
      have hstep {a b : B} (ha : ReflTransGen r a b) :
          ReflTransGen (fun (a b : ι → B) => ∀ i, r (a i) (b i))
            (Function.update (mix s) i a) (Function.update (mix s) i b) := by
        induction ha with
        | refl => exact .refl
        | tail _ hab h' =>
          refine h'.tail (fun j => ?_)
          by_cases e : j = i
          · subst j; simpa using hab
          · simp only [Function.update_of_ne e]; exact hr _
      have h1 : Function.update (mix s) i (x i) = mix s := by
        funext j
        by_cases e : j = i
        · subst j; simp [mix,hi]
        · exact Function.update_of_ne e _ _
      have h2 : Function.update (mix s) i (y i) = mix (insert i s) := by
        funext j
        by_cases e : j = i
        · subst j; simp [mix]
        · simp [mix,e]
      exact ih.trans (h1 ▸ h2 ▸ hstep (h i))
  simpa [mix] using H Finset.univ

def diagCon (β γ : Congruence σ A) : Congruence σ (Pair γ) where
  Rel := ReflTransGen (fun (x y : Pair γ) => Mat β γ x.val.1 x.val.2 y.val.1 y.val.2)
  refl _ := .refl
  symm := by
    intro x y h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      refine ih.head ?_
      have H {a b c d : A} (h : Mat β γ a b c d) : Mat β γ c d a b := by
        induction h with
        | row h => exact .row (β.symm h)
        | col h => exact .col h
        | app o a b c d _ k => exact .app o _ _ _ _ k
      exact H h
  trans := ReflTransGen.trans
  compatible o x y h := by
    have t := parallel_steps (fun (x y : Pair γ) => Mat β γ x.val.1 x.val.2 y.val.1 y.val.2)
      (fun x => Mat.col x.property) x y h
    clear h
    induction t with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (Mat.app o _ _ _ _ h)

theorem pair_models {E : Set (Equation σ)} (hA : ModelsEquations E A) (γ : Congruence σ A) :
    ModelsEquations E (Pair γ) := by
  let p : Hom σ (Pair γ) (A × A) := ⟨Subtype.val,fun _ _ => rfl⟩
  intro e he x
  apply Subtype.ext
  exact (Term.eval_hom p e.left x).trans
    ((modelsEquations_prod hA hA e he _).trans (Term.eval_hom p e.right x).symm)

theorem delta_exists {E : Set (Equation σ)} (hCM : EquationsCongruenceModular E A)
    (hA : ModelsEquations E A) (β γ : Congruence σ A) (hc : C β γ) :
    ∃ d : Congruence σ (Pair γ), (∀ a b, β.Rel a b →
      d.Rel ⟨(a,a),γ.refl a⟩ ⟨(b,b),γ.refl b⟩) ∧
      (∀ p q, d.Rel p q → p.val.2 = q.val.2 → p = q) := by
  let _ := hCM _ (pair_models hA γ)
  let d := diagCon β γ
  have diag {p q : Pair γ} (h : d.Rel p q) (hp : p.val.1 = p.val.2) : q.val.1 = q.val.2 := by
    change ReflTransGen _ p q at h
    induction h with
    | refl => exact hp
    | tail _ h ih => exact hc h ih
  refine ⟨d,fun a b h => ReflTransGen.single (.row h),?_⟩
  intro p q hpq h
  let k : Congruence σ (Pair γ) := (⟨fun x => x.val.1,fun _ _ => rfl⟩ : Hom σ (Pair γ) A).ker
  let l : Congruence σ (Pair γ) := (⟨fun x => x.val.2,fun _ _ => rfl⟩ : Hom σ (Pair γ) A).ker
  have H : k ⊓ l ≤ d ⊓ l := by
    intro x y hxy
    have he : x = y := Subtype.ext (Prod.ext hxy.1 hxy.2)
    rw [he]; exact (d ⊓ l).refl _
  have eq : ((d ⊓ l) ⊔ k) ⊓ l = d ⊓ l :=
    (sup_inf_assoc_of_le k (show d ⊓ l ≤ l from inf_le_right)).trans (sup_eq_left.mpr H)
  have hp : γ.Rel p.val.1 q.val.1 :=
    γ.trans p.property (by rw [h]; exact γ.symm q.property)
  let x : Pair γ := ⟨(p.val.1,q.val.1),hp⟩
  let y : Pair γ := ⟨(q.val.1,q.val.1),γ.refl _⟩
  have hxy : (((d ⊓ l) ⊔ k) ⊓ l).Rel x y := by
    have hk : k ≤ (d ⊓ l) ⊔ k := le_sup_right
    have hd : d ⊓ l ≤ (d ⊓ l) ⊔ k := le_sup_left
    exact ⟨((d ⊓ l) ⊔ k).trans (hk (show k.Rel x p from rfl))
      (((d ⊓ l) ⊔ k).trans (hd (show (d ⊓ l).Rel p q from ⟨hpq,h⟩)) (hk (show k.Rel q y from rfl))),rfl⟩
  rw [eq] at hxy
  exact Subtype.ext (Prod.ext (diag (d.symm hxy.1) rfl) h)

end
end InvariantsUniversality.ResidualDetector.Whole
