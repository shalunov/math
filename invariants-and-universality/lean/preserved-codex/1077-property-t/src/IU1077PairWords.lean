import IU1077GradedPaths
import IU1077Monster
set_option autoImplicit false
open scoped Classical
namespace IU1077.Presentation
noncomputable section
open Function Set Subgroup

abbrev Spelling := List (Fin 2 × Bool)
def substitute (u v : F₂) : F₂ →* F₂ :=
  FreeGroup.lift (fun i => if i = 0 then u else v)

variable {I : Type} (r : I → F₂)

/-- Equality in the quotient is witnessed by a finite disk in the same
normal closure. -/
theorem equal_disk (g h : F₂) :
    π r g = π r h ↔ ∃ d : Disk I, boundary r d = g*h⁻¹ := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,kernel,← fill_eq]
  rfl

theorem exponent_disks (p : ℕ) :
    (∀ g : J r, g^p = 1) ↔
      ∀ w : Spelling, ∃ d, boundary r d = (FreeGroup.mk w)^p := by
  have he (g : F₂) : π r g ^ p = 1 ↔ ∃ d, boundary r d = g^p := by
    rw [← map_pow,← MonoidHom.mem_ker,kernel,← fill_eq]
    rfl
  constructor
  · exact fun h w => (he _).mp (h _)
  intro h g
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (N r) g
  apply (he a).mpr
  simpa only [FreeGroup.mk_toWord] using h a.toWord

theorem letter_range (u v : F₂) :
    ((π r).comp (substitute u v)).range = closure {π r u,π r v} := by
  let f := (π r).comp (substitute u v)
  have h : f.range = closure (f '' range FreeGroup.of) := by
    rw [← MonoidHom.map_closure,FreeGroup.closure_range_of,Subgroup.map_top]
  have e : f '' range FreeGroup.of = {π r u,π r v} := by
    ext a
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      fin_cases i <;> simp [f,substitute]
    rintro (ha|ha)
    · exact ⟨_,mem_range_self (0 : Fin 2),by simp [f,substitute,show a = π r u from ha]⟩
    exact ⟨_,mem_range_self (1 : Fin 2),by simp [f,substitute,show a = π r v from ha]⟩
  rw [e] at h
  exact h

theorem generate_iff (u v : F₂) :
    closure {π r u,π r v} = ⊤ ↔ ∀ i : Fin 2, ∃ (w : Spelling) (d : Disk I),
      boundary r d = substitute u v (FreeGroup.mk w) * (FreeGroup.of i)⁻¹ := by
  rw [← letter_range]
  let f := (π r).comp (substitute u v)
  constructor
  · intro h i
    obtain ⟨g,hg⟩ := MonoidHom.range_eq_top.mp h (π r (FreeGroup.of i))
    exact ⟨g.toWord,(equal_disk r _ _).mp (by rw [FreeGroup.mk_toWord]; exact hg)⟩
  intro h
  have he : range FreeGroup.of ⊆ (f.range.comap (π r) : Set F₂) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨w,d,hd⟩ := h i
    exact ⟨FreeGroup.mk w,(equal_disk r _ _).mpr ⟨d,hd⟩⟩
  have hle := (closure_le _).mpr he
  rw [FreeGroup.closure_range_of] at hle
  apply (Subgroup.eq_top_iff' _).mpr
  intro g
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (N r) g
  exact hle (mem_top a)

/-- Pair-by-pair finite certificates. The three branches are a trivial
first word, membership of the second in its cyclic group, or expressions
for both original letters using the pair. -/
def PairDisks (u v : F₂) : Prop :=
  (∃ d, boundary r d = u) ∨
  (∃ (k : ℤ) (d : Disk I), boundary r d = u^k * v⁻¹) ∨
  ∀ i : Fin 2, ∃ (w : Spelling) (d : Disk I),
    boundary r d = substitute u v (FreeGroup.mk w) * (FreeGroup.of i)⁻¹

theorem pair_iff (u v : F₂) :
    PairDisks r u v ↔ π r u = 1 ∨ π r v ∈ zpowers (π r u) ∨ closure {π r u,π r v} = ⊤ := by
  have e (k : ℤ) : (π r u)^k = π r v ↔ ∃ d : Disk I, boundary r d = u^k * v⁻¹ := by
    rw [← map_zpow,equal_disk]
  have h : π r u = 1 ↔ ∃ d, boundary r d = u := by
    rw [← MonoidHom.mem_ker,kernel,← fill_eq]
    rfl
  rw [PairDisks,generate_iff,h]
  exact or_congr Iff.rfl (or_congr (exists_congr (fun k => (e k).symm)) Iff.rfl)

theorem proper_iff (p : Nat.Primes) (he : ∀ g : J r, g ^ p.val = 1) :
    (∀ H : Subgroup (J r), H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p.val) ↔
    ∀ u v : F₂, PairDisks r u v := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hc (g : J r) (hg : g ≠ 1) : Nat.card (zpowers g) = p.val :=
    (Nat.card_zpowers g).trans (orderOf_eq_prime (he g) hg)
  constructor
  · intro h u v
    rw [pair_iff]
    by_cases hu : π r u = 1
    · exact Or.inl hu
    let H := closure {π r u,π r v}
    have hx : π r u ∈ H := subset_closure (Or.inl rfl)
    have hy : π r v ∈ H := subset_closure (Or.inr rfl)
    by_cases ht : H = ⊤
    · exact Or.inr (Or.inr ht)
    have hb : H ≠ ⊥ := fun hh => hu (mem_bot.mp (hh ▸ hx))
    have hh := h H hb ht
    have : Finite H := Nat.finite_of_card_ne_zero (hh.trans_ne p.property.ne_zero)
    have eq := Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr hx) (hh.trans (hc _ hu).symm).le
    exact Or.inr (Or.inl (eq.symm ▸ hy))
  intro h H hb ht
  obtain ⟨⟨g,hg⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (N r) g
  have hu : π r u ≠ 1 := fun hh => hne (Subtype.ext hh)
  change π r u ∈ H at hg
  have eq : H = zpowers (π r u) := by
    apply le_antisymm _ (zpowers_le.mpr hg)
    intro x hx
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (N r) x
    rcases (pair_iff r u v).mp (h u v) with hh|hh|hh
    · exact (hu hh).elim
    · exact hh
    have hs : closure {π r u,π r v} ≤ H := by
      apply (closure_le _).mpr
      exact insert_subset hg (singleton_subset_iff.mpr hx)
    exact (ht (top_unique (hh.ge.trans hs))).elim
  rw [eq,hc _ hu]

end
end IU1077.Presentation
