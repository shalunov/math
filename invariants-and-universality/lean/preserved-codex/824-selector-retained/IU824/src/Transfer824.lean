import RealTree824
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace Brief824
universe u v

/-- Scope of the verified support. The theorem is uniform in arbitrary
membership models, including nonstandard ones. It transfers projections
of the numbered graphs themselves. It does not assert that a counterexample
to the cone claim has already been compiled into such a projection. -/
theorem internal_transfer {N : Sets.{u}} {M : Sets.{v}} (j : Inner N M) :
    j.i N.omega = M.omega ∧
    (∀ x y, real N x → real N y → (tle M (j.i x) (j.i y) ↔ tle N x y)) ∧
    (∀ p, real N p →
      ((¬ ∃ x, Tree.projection M (j.i p) x) ↔ ¬ ∃ x, Tree.projection N p x) ∧
      ((¬ ∃ x, Tree.projection N p x) → ∃ E G, records N p E ∧ records M (j.i p) (j.i E) ∧
        Rank.ranking N N.omega E G ∧ Rank.ranking M M.omega (j.i E) (j.i G))) ∧
    (∀ p, code M (j.i p) ↔ code N p) ∧
    (∀ p, code N p →
      (∀ x r, real N x → real N r →
        (I M (j.i p) (j.i x) (j.i r) ↔ I N p x r)) ∧
      (∃ f, represented N p f ∧ ∀ g, represented N p g → g = f) ∧
      (∀ F, represented M (j.i p) F →
        ∃ f, represented N p f ∧ ∀ x, real N x →
          M.app F (j.i x) = j.i (N.app f x) ∧
          ∀ r, real N r → (tle M (j.i r) (M.app F (j.i x)) ↔ tle N r (N.app f x)))) := by
  refine ⟨j.omega,fun _ _ hx hy => j.tle_iff hx hy,
    fun _ hp => Tree.same_real j hp,j.code_iff,?_⟩
  intro p hp
  obtain ⟨g,eg⟩ := j.inside.read_function hp
  refine ⟨fun _ _ hx hr => j.membership_iff hp hx hr,⟨g,eg,fun _ e => j.inside.unique_read e eg⟩,?_⟩
  intro F rep
  obtain ⟨f,d,e⟩ := j.restrict_read rep
  refine ⟨f,d,fun x hx => ⟨e x hx,?_⟩⟩
  intro r hr
  rw [e x hx,j.tle_iff hr (ZF.real_image d hx)]
end Brief824
