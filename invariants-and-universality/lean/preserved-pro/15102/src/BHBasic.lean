import BDefs
import BHPower
import WOneAlgebra

/-! Homomorphisms commute with all terms and left-normed products.
Identities pass to quotients and to algebras separated by evaluations. -/

namespace Blocks
universe u
variable {k A Q : Type u} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup Q] [Module k Q] {m : A →ₗ[k] A →ₗ[k] A} {q : Q →ₗ[k] Q →ₗ[k] Q}
    {lie : Bool} {T : Set (Term k × Term k)}

theorem map_word (f : A →ₗ[k] Q) (hf : ∀ x y, f (m x y) = q (f x) (f y))
    (n : ℕ) (v : Fin (n+1) → A) : f (word m n v) = word q n (f ∘ v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [word, word, hf, ih]
    rfl

theorem map_eval (f : A →ₗ[k] Q) (hf : ∀ x y, f (m x y) = q (f x) (f y))
    (v : ℕ → A) (t : Term k) : f (eval m v t) = eval q (f ∘ v) t := by
  induction t <;> simp_all only [eval, Function.comp_apply, map_add, map_zero, map_smul]

theorem models_of_separating {S : Type u} (hm : Models lie T m) (f : S → Q →ₗ[k] A)
    (hf : ∀ i x y, f i (q x y) = m (f i x) (f i y))
    (sep : ∀ x y, (∀ i, f i x = f i y) → x = y) : Models lie T q := by
  refine ⟨?_, ?_⟩
  · have law := hm.1
    unfold Width.Law at *
    split at law
    · next h =>
        rw [ite_eq_left h]
        exact ⟨fun x => sep _ _ fun i => by rw [hf,law.1,map_zero],
          fun x y z => sep _ _ fun i => by simp only [map_add, hf, law.2, map_zero]⟩
    · next h =>
        rw [ite_eq_right h]
        exact fun x y z => sep _ _ fun i => by simp only [hf, law]
  · intro e he v
    apply sep
    intro i
    rw [map_eval _ (hf i), map_eval (f i) (hf i) v e.2, hm.2 e he]

theorem models_of_surjective (hm : Models lie T m) (f : A →ₗ[k] Q)
    (hf : ∀ x y, f (m x y) = q (f x) (f y)) (onto : Function.Surjective f) :
    Models lie T q := by
  refine ⟨Width.quotient_law hm.1 f onto hf, ?_⟩
  intro e he v
  choose w hw using fun i => onto (v i)
  have eq : f ∘ w = v := funext hw
  rw [← eq, ← map_eval f hf, ← map_eval f hf, hm.2 e he]

theorem generates_image {J : Type u} {g : J → A} (gen : Width.AlgGenerates m g)
    (f : A →ₗ[k] Q) (hf : ∀ x y, f (m x y) = q (f x) (f y))
    (onto : Function.Surjective f) : Width.AlgGenerates q (f ∘ g) := by
  intro P zero seed sum smul prod z
  obtain ⟨z,rfl⟩ := onto z
  exact gen (fun x => P (f x)) (by rw [map_zero]; exact zero) seed
    (fun x y hx hy => by rw [map_add]; exact sum _ _ hx hy)
    (fun r x hx => by rw [map_smul]; exact smul _ _ hx)
    (fun x y hx hy => by rw [hf]; exact prod _ _ hx hy) z

end Blocks
