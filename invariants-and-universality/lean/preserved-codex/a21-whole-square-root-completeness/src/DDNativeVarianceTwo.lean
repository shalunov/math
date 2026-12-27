import DDNativeVariance

namespace ToralAbC.Nested.Descent.Shift.Paired.Native
open Function
theorem cylinder_variance_bound_two {X Y A : Type}
    [Fintype X] [Fintype Y] [Fintype A] [Nonempty X] [Nonempty Y] [Nonempty A]
    (pre post pre' post' : X → A)
    (hjoint : ∀ f g : A → ℝ, mean (fun x => f (pre x) * g (post x)) = mean f * mean g)
    (hjoint' : ∀ f g : A → ℝ, mean (fun x => f (pre' x) * g (post' x)) = mean f * mean g)
    {s : X → Y} (hs : Injective s) (hmass : Fintype.card Y ≤ 8*Fintype.card X)
    (F : A × A → ℝ) (hbinary : ∀ z, F z = 0 ∨ F z = 1)
    (g : Y × Y → ℝ) (hg : ∀ y, 0 ≤ g y)
    (hsheltered : ∀ x : X × X,
      (F (pre x.1,pre' x.2) - F (post x.1,post' x.2))^2 ≤ g (s x.1,s x.2)) :
    2 * mean F * (1 - mean F) ≤ 64 * mean g := by
  let z : X → A × A := fun x => (pre x, post x)
  let z' : X → A × A := fun x => (pre' x, post' x)
  let E := Equiv.prodProdProdComm A A A A
  let H : (A × A) × (A × A) → ℝ := fun x => (F x.1-F x.2)^2
  have hp (f : A × A → ℝ) : mean (fun x => f (z x)) = mean f :=
    mean_joint_push pre post hjoint f
  have hp' (f : A × A → ℝ) : mean (fun x => f (z' x)) = mean f :=
    mean_joint_push pre' post' hjoint' f
  have h1 := mean_two_draws z z' hp hp' (H ∘ E)
  have h2 := mean_equiv E H
  have h3 := mean_disagreement F hbinary
  have hlower := mean_double_minoration _ g hg hs hsheltered hmass
  change mean (fun x : X × X => H (E (z x.1,z' x.2))) ≤ _ at hlower
  exact (h3.symm.trans (h2.symm.trans h1.symm)).trans_le hlower

#print axioms cylinder_variance_bound_two
end ToralAbC.Nested.Descent.Shift.Paired.Native
