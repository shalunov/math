import NativeCohen

/-!
§16.4.10. Cardinal and cofinality bounds on the Boolean-valued graphs
of the original Cohen forcing. A nonzero truth value Γ may restrict the
context in which a graph is a function.
-/

set_option autoImplicit false
set_option warningAsError true

universe u
namespace InvariantsUniversality.OmittedGroup
open Cardinal Order IU1637Cohen EastonGround Set

variable {I J : Type u} {Γ : PosetRO FixedAdd.{u}} {f : I → J → PosetRO FixedAdd.{u}}

/-- The totality and single-valuedness tests on the Boolean entries of
a graph with fixed domain I and codomain J. -/
structure FixedAddMap (Γ : PosetRO FixedAdd.{u}) (f : I → J → PosetRO FixedAdd.{u}) : Prop where
  total : ∀ i, Γ ≤ ⨆ x, f i x
  unique : ∀ i x y, x ≠ y → Disjoint (Γ ⊓ f i x) (Γ ⊓ f i y)

private theorem support_countable (hf : FixedAddMap Γ f) (i : I) :
    #{x : J | Γ ⊓ f i x ≠ ⊥} ≤ ℵ₀ := by
  let D := {x : J | Γ ⊓ f i x ≠ ⊥}
  let value (x : D) := Γ ⊓ f i x.val
  have h₀ : ⊥ ∉ range value := fun ⟨x, hx⟩ => x.property hx
  have hinj : Function.Injective value := by
    intro x y he
    by_contra hn
    have hd := hf.unique i x.val y.val (fun eq => hn (Subtype.ext eq))
    change Disjoint (value x) (value y) at hd
    rw [he] at hd
    exact y.property (disjoint_self.mp hd)
  have hd : ∀ a ∈ range value, ∀ b ∈ range value, a ≠ b → Disjoint a b := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
    exact hf.unique i x.val y.val (fun eq => ne (congrArg value (Subtype.ext eq)))
  have hsize := (mk_range_eq value hinj).symm.trans_lt (ro_cc fixedAdd_ccc _ h₀ hd)
  rw [← succ_aleph0] at hsize
  exact lt_succ_iff.mp hsize

/-- A nonzero refinement traps all values in a ground set with size at most
the original domain. For infinite I, one may keep Γ itself. For finite I,
use the published deciding lemma to decide all arguments at once. -/
theorem fixedAdd_small_image (hne : Γ ≠ ⊥) (hf : FixedAddMap Γ f) :
    ∃ S : Set J, #S ≤ #I ∧ ∃ Δ : PosetRO FixedAdd.{u}, Δ ≠ ⊥ ∧ Δ ≤ Γ ∧
      ∀ i x, x ∉ S → Δ ⊓ f i x = ⊥ := by
  rcases lt_or_ge #I ℵ₀ with hfin | hinf
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ roSet Γ := by
      by_contra! h
      exact hne (bot_unique (fun p hp => (h p hp).elim))
    have hpΓ := (condition_le_iff _ _).mpr hp
    obtain ⟨q, hq, a, ha⟩ := ro_decide_short ℵ₀ (closedBelow isRegular_aleph0)
      hfin f p (fun i => hpΓ.trans (hf.total i))
    have hqΓ := (condition_mono hq).trans hpΓ
    refine ⟨range a, mk_range_le, condition q, positive q, hqΓ, ?_⟩
    intro i x hx
    have ne : a i ≠ x := fun e => hx ⟨i, e⟩
    exact bot_unique ((le_inf (inf_le_left.trans (le_inf hqΓ (ha i))) (inf_le_inf hqΓ le_rfl)).trans
      (disjoint_iff.mp (hf.unique i _ _ ne)).le)
  · let S (i : I) := {x : J | Γ ⊓ f i x ≠ ⊥}
    have hS : #(⋃ i, S i) ≤ #I := by
      refine mk_iUnion_le_sum_mk.trans ((sum_le_mk_mul_iSup (fun i => #(S i))).trans ?_)
      exact (mul_le_mul' le_rfl (ciSup_le' (fun i => (support_countable hf i).trans hinf))).trans_eq
        (Cardinal.mul_eq_self hinf)
    exact ⟨_, hS, Γ, hne, le_rfl, fun i x hx => Classical.byContradiction
      (fun he => hx (mem_iUnion.mpr ⟨i, he⟩))⟩

/-- No collapse of any ground cardinal, including singular targets. -/
theorem fixedAdd_preserves_cardinality (hne : Γ ≠ ⊥) (hf : FixedAddMap Γ f)
    (onto : ∀ x, Γ ≤ ⨆ i, f i x) : #J ≤ #I := by
  obtain ⟨S, hS, Δ, hΔ, le, supp⟩ := fixedAdd_small_image hne hf
  have all : S = Set.univ := by
    apply eq_univ_of_forall
    intro x
    by_contra hx
    apply hΔ
    apply bot_unique
    calc
      Δ ≤ Δ ⊓ (⨆ i, f i x) := le_inf le_rfl (le.trans (onto x))
      _ = ⨆ i, Δ ⊓ f i x := inf_iSup_eq _ _
      _ ≤ ⊥ := iSup_le (fun i => (supp i x hx).le)
  rwa [all, mk_univ] at hS

/-- No nonzero context makes a short graph cofinal in a ground order.
The old cofinal subsets are already available as checked sets. -/
theorem fixedAdd_preserves_cofinality [Preorder J] (hne : Γ ≠ ⊥)
    (hf : FixedAddMap Γ f) (cofinal : ∀ y, Γ ≤ ⨆ i, ⨆ x : Ici y, f i x.val) :
    Order.cof J ≤ #I := by
  obtain ⟨S, hS, Δ, hΔ, le, supp⟩ := fixedAdd_small_image hne hf
  refine (Order.cof_le (s := S) ?_).trans hS
  intro y
  by_contra hn
  apply hΔ
  apply bot_unique
  calc
    Δ ≤ Δ ⊓ (⨆ i, ⨆ x : Ici y, f i x.val) := le_inf le_rfl (le.trans (cofinal y))
    _ = ⨆ i, Δ ⊓ (⨆ x : Ici y, f i x.val) := inf_iSup_eq _ _
    _ ≤ ⊥ := by
      refine iSup_le fun i => ?_
      rw [inf_iSup_eq]
      exact iSup_le fun x => (supp i x.val (fun hx => hn ⟨x.val, hx, x.property⟩)).le

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_small_image
#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_preserves_cardinality
#print axioms InvariantsUniversality.OmittedGroup.fixedAdd_preserves_cofinality
