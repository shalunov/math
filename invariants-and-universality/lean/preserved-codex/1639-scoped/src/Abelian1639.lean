module
public import IU156GroupHost

/-! The algebraic partition and the abelian row of §16.3.9.
The exponent is computed from the entire set of equations. In particular it
does not depend on a guest. The construction works at every infinite bound. -/

@[expose] public section
open scoped Cardinal commutatorElement
open IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
universe u
namespace IU1639

/-- Every group in the variety is abelian, with no size bound on tests. -/
def AbelianLaw (E : Set (GroupWord × GroupWord)) : Prop :=
  ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, ⁅x, y⁆ = 1

variable {E : Set (GroupWord × GroupWord)}

theorem abelian_law (ha : AbelianLaw.{u} E) : GroupLaw.{u} E := by
  intro G _ hG x y z
  rw [ha G hG x y, commutatorElement_one_left]

theorem law_trichotomy (E : Set (GroupWord × GroupWord)) :
    AbelianLaw.{u} E ∨ (GroupLaw.{u} E ∧ ¬ AbelianLaw.{u} E) ∨ ¬ GroupLaw.{u} E := by
  by_cases ha : AbelianLaw.{u} E
  · exact .inl ha
  by_cases hc : GroupLaw.{u} E
  · exact .inr (.inl ⟨hc, ha⟩)
  exact .inr (.inr hc)

/-- For abelian varieties only the power law remains. Zero encodes an
unrestricted exponent and exponent one includes the trivial variety. -/
theorem abelian_exponent_iff (ha : AbelianLaw.{u} E) (G : Type u) [Group G] :
    GroupModels E G ↔ (∀ x y : G, ⁅x, y⁆ = 1) ∧ ExponentDivides (GroupLaws.m E) G := by
  constructor
  · intro hg
    exact ⟨ha G hg, ((GroupLaws.variety_iff E (abelian_law ha)).mp hg).2.1⟩
  · rintro ⟨hc, hm⟩
    have h₂ : ClassTwo G := fun x y z =>
      commutatorElement_eq_one_iff_commute.mp (hc x ⁅y,z⁆)
    exact (GroupLaws.pair_iff E h₂).mpr ⟨hm, fun x y => by rw [hc x y, one_pow]⟩

/-- The public host construction uses the exponent of the entire derived
subgroup. Its bound is one exactly when all the commutators vanish. -/
theorem abelian_models_iff (ha : AbelianLaw.{u} E) (G : Type u) [Group G] :
    GroupModels E G ↔ GroupHost.Laws (GroupLaws.m E) 1 G := by
  rw [abelian_exponent_iff ha G]
  constructor
  · rintro ⟨hc, hm⟩
    have h₂ : ClassTwo G := fun x y z =>
      commutatorElement_eq_one_iff_commute.mp (hc x ⁅y,z⁆)
    exact ⟨h₂, hm, (GroupLaws.derived_iff h₂ 1).mpr (fun x y => by rw [pow_one, hc x y])⟩
  · rintro ⟨h₂, hm, hd⟩
    exact ⟨fun x y => (pow_one _).symm.trans ((GroupLaws.derived_iff h₂ 1).mp hd x y), hm⟩

/-- The m-torsion subgroup of the small divisible host works in both
exponent cases. Transport the original equations in both directions. -/
theorem abelian_host {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (ha : AbelianLaw.{u} E) :
    ∃ (H : Type u) (_ : Group H), Cardinal.mk H ≤ κ ∧ GroupModels E H ∧
      ∀ (G : Type u) [Group G], Cardinal.mk G ≤ κ → GroupModels E G →
        ∃ e : G →* H, Function.Injective e := by
  obtain ⟨H, inst, hH, hm, hcov⟩ := GroupHost.abelian hk (GroupLaws.m E)
  exact ⟨H, inst, hH, (abelian_models_iff ha H).mpr hm,
    fun G _ hG hE => hcov G hG ((abelian_models_iff ha G).mp hE)⟩

end IU1639
