module
public import IUG2Necessity
public import IUGroupIndex
public import IUGroupExponent
public import IUGroupSize
public import IUG2Finite
public import IUG2Compact

/-!
# Structural inputs for §15.12.6

* `uniform_finite_SI_bound` gives a single natural bound for every SI
  model of any set of identities whose models are all residually finite.
* `allRF_identities_iff` characterizes the finite groups generating such
  varieties. No nontriviality hypothesis on the finite group is needed.
-/

@[expose] public section

namespace IU.Root.Ch17.JointGroups.Boundary

open scoped Cardinal
universe u v

/-- A finite quotient detecting an SI witness has trivial kernel. -/
theorem GroupSI.finite_of_RF {G : Type u} [Group G] [Group.ResiduallyFinite G]
    (hs : GroupSI G) : Finite G := by
  obtain ⟨x, hx, hmem⟩ := hs
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x hx
  have he : N.toSubgroup = ⊥ := by
    by_contra hn
    exact hN (hmem _ inferInstance hn)
  apply Finite.of_injective (QuotientGroup.mk' N.toSubgroup)
  rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', he]

/-- G1. The exponent and the centralizer index are obtained from the
hypothesis alone. No finite generator is supplied. -/
theorem uniform_finite_SI_bound {E : Set (GroupWord × GroupWord)} (h : AllRF.{u} E) :
    ∃ N : ℕ, ∀ (G : Type u) [Group G], GroupModels E G → GroupSI G → #G ≤ N := by
  obtain ⟨e, he, hexp⟩ := common_exponent h
  obtain ⟨n, hn⟩ := allRF_index_bound h
  refine ⟨n * e ^ n, ?_⟩
  intro G _ hm hs
  have := h G hm
  have := hs.finite_of_RF
  have hb := card_le_of_index hs (allRF_sylow h G hm) he (hexp G hm) (hn G hm hs)
  let := Fintype.ofFinite G
  rw [Cardinal.mk_fintype, ← Nat.card_eq_fintype_card]
  exact Nat.cast_le.mpr hb

private def powerWord : ℕ → GroupWord
  | 0 => .one
  | n+1 => .mul (powerWord n) (.var 0)

private theorem eval_powerWord {G : Type u} [Group G] (v : ℕ → G) (n : ℕ) :
    (powerWord n).eval v = v 0 ^ n := by
  induction n with
  | zero => simp [powerWord, GroupWord.eval]
  | succ n ih => simp [powerWord, GroupWord.eval, ih, pow_succ]

theorem pow_card_generator {F G : Type u} [Group F] [Finite F] [Group G]
    (h : GroupModels (Identities F) G) (x : G) : x ^ Nat.card F = 1 := by
  have he : (powerWord (Nat.card F), GroupWord.one) ∈ Identities F := by
    intro v
    exact (eval_powerWord v _).trans pow_card_eq_one'
  exact (eval_powerWord (fun _ => x) _).symm.trans (h _ he (fun _ => x))

/-- Explicit bound for the finite SI quotients used in the local argument. -/
theorem finite_generator_SI_bound {F G : Type u} [Group F] [Finite F] [Group G] [Finite G]
    (ha : SylowAbelian F) (h : GroupModels (Identities F) G) (hs : GroupSI G) :
    Nat.card G ≤ Nat.card F * Nat.card F ^ Nat.card F := by
  obtain ⟨hsyl, hi⟩ := finiteSI_data ha h hs
  exact card_le_of_index hs hsyl Nat.card_pos (pow_card_generator h) hi

/-- Bounded local separation passes to arbitrary models. -/
theorem allRF_of_sylow {F : Type u} [Group F] [Finite F] (ha : SylowAbelian F) :
    AllRF.{u} (Identities F) := by
  intro G _ h
  apply RF_of_local_bound (n := Nat.card F * Nat.card F ^ Nat.card F)
  intro H hfg x hx
  have := (Group.fg_iff_subgroup_fg H).mpr hfg
  have hH := h.of_injective H.subtype H.subtype_injective
  have := finite_of_fg hH
  obtain ⟨N, hn, hxN, hs⟩ := exists_SI_quotient x hx
  have hQ := hH.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  refine ⟨N, hn, hxN, ?_, inferInstance⟩
  rw [Subgroup.index_eq_card]
  exact finite_generator_SI_bound ha hQ hs

/-- G2. The Sylow criterion for a finite generator, including the trivial group. -/
theorem allRF_identities_iff (F : Type u) [Group F] [Finite F] :
    AllRF.{u} (Identities F) ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p F) (x y : P), x * y = y * x :=
  ⟨fun h => allRF_sylow h F (fun _ he => he), allRF_of_sylow⟩

/-- The universe of the models can also be chosen independently of that of
the finite generator, by transporting the generator along an isomorphism. -/
theorem allRF_identities_iff_univ (F : Type v) [Group F] [Finite F] :
    AllRF.{u} (Identities F) ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p F) (x y : P), x * y = y * x := by
  let e : Shrink.{u} F ≃* F := Shrink.mulEquiv
  have hF : GroupModels (Identities F) F := fun _ he => he
  have hS : GroupModels (Identities (Shrink.{u} F)) (Shrink.{u} F) := fun _ he => he
  have h₁ := hF.of_injective e.toMonoidHom e.injective
  have h₂ := hS.of_injective e.symm.toMonoidHom e.symm.injective
  have he : Identities F = Identities (Shrink.{u} F) :=
    Set.Subset.antisymm (fun {_} h => h₁ _ h) (fun {_} h => h₂ _ h)
  have := Finite.of_injective e e.injective
  rw [he, allRF_identities_iff]
  exact ⟨fun h => SylowAbelian.of_injective h e.symm.toMonoidHom e.symm.injective,
    fun h => SylowAbelian.of_injective h e.toMonoidHom e.injective⟩

end IU.Root.Ch17.JointGroups.Boundary
