import IU1077Dipoles
set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Presentation
noncomputable section
open Function Set Subgroup

variable {I : Type} (r : I → F₂)

def descend : N r →* Relations r :=
  ((q (π r)).domRestrict (N r)).codRestrict (R (π r)) fun z =>
    MonoidHom.mem_ker.mpr (show π r z.val = 1 from
      (QuotientGroup.eq_one_iff _).mpr z.property)

theorem descend_onto : Surjective (descend r) := by
  rintro ⟨w,hw⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (C (π r)) w
  exact ⟨⟨g,(QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp hw)⟩,rfl⟩

theorem descend_ker :
    (descend r).ker = (⁅(⊤ : Subgroup F₂),N r⁆).subgroupOf (N r) := by
  rw [descend,MonoidHom.ker_codRestrict,MonoidHom.ker_domRestrict,q,
    QuotientGroup.ker_mk',C,kernel]

/-- Actual subgroup quotient N/[F,N] on the original normal closure. -/
def quotient_N :
    (N r ⧸ (⁅(⊤ : Subgroup F₂),N r⁆).subgroupOf (N r)) ≃* Relations r :=
  (QuotientGroup.quotientMulEquivOfEq (descend_ker r).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (descend_onto r))

theorem column (i : I) :
    restricted (π r) (read r (Multiplicative.ofAdd (Finsupp.single i 1))) = weight (r i) := by
  rw [read_single,zpow_one]
  rfl

variable (grade : I → ℕ)
def through (n : ℕ) : Subgroup F₂ :=
  normalClosure (r '' {i | grade i ≤ n})

theorem bounded_relators [Finite I] : ∃ n, through r grade n = N r := by
  obtain ⟨n,hn⟩ := (finite_range grade).exists_le
  have e : {i | grade i ≤ n} = univ := eq_univ_of_forall fun i => hn _ (mem_range_self i)
  exact ⟨n,by rw [through,e,image_univ]; rfl⟩

/-- No assumption of an infinite relator family. It suffices that at
every finite rank some p-th power survives, but all vanish in the union. -/
theorem unbounded_relators {p : ℕ} (hexp : ∀ x : J r, x^p = 1)
    (hs : ∀ n, ∃ g : F₂, g^p ∉ through r grade n) : Infinite I := by
  constructor
  intro hf
  obtain ⟨n,hn⟩ := bounded_relators r grade
  obtain ⟨g,hg⟩ := hs n
  apply hg
  rw [hn]
  apply (QuotientGroup.eq_one_iff _).mp
  change π r (g^p) = 1
  rw [map_pow,hexp]

theorem countable_indices (h : ∀ n, {i | grade i ≤ n}.Countable) : Countable I := by
  have he : (⋃ n, {i | grade i ≤ n}) = univ :=
    eq_univ_of_forall fun i => mem_iUnion.mpr ⟨grade i,show grade i ≤ grade i from le_rfl⟩
  exact countable_univ_iff.mp (he ▸ countable_iUnion h)

/-- A failure of the integral rank computation in a perfect countably
infinite relator presentation forces a specific irreducible sphere. -/
theorem rank_obstruction [Infinite I] [Countable I] [Group.IsPerfect (J r)]
    (h : ¬ Nonempty (Cover.Multiplier (J r) ≃* FreeCentre)) :
    ∃ u : Disk I, u ≠ [] ∧ boundary r u = 1 ∧ counts u ≠ 0 ∧ ¬ Dipole r grade u := by
  apply minimal_sphere
  intro hi
  obtain ⟨d⟩ := nonempty_denumerable I
  let e : Relations r ≃* FreeCentre :=
    (MulEquiv.ofBijective (read r) ⟨hi,read_onto r⟩).symm.trans
      (AddEquiv.toMultiplicative (Finsupp.domCongr (Denumerable.eqv I)))
  exact h (relation_to_multiplier (π r) (QuotientGroup.mk'_surjective _) e)

end
end IU1077.Presentation
