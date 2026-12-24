module
public import IUPrintedBorelTensorConcreteStock
public import IUPrintedBorelTensorGroupBoundedStock

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal
open Function Set Cardinal InvariantsUniversality.KunenBorel
open IU.Root.Ch17.JointGroups
noncomputable section

def HaveBorelTable (K : Type) : Prop :=
  ∃ R : Set (InvariantsUniversality.KunenBorel.Cantor×InvariantsUniversality.KunenBorel.Cantor),
    MeasurableSet R ∧ Decoder K R

def HaveBorelTensor (K : Type) (r : ℕ) : Prop := ∃ T : ConcreteBorelTensor r,T.Universal K

def HaveBorelClassTwo (K : Type) : Prop :=
  ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧
    ∀ (G : Type) [Group G],ClassTwo G→#G≤#K→∃ f : G→*B.carrier,Injective f

def HaveBorelAbstractExponent (K : Type) (e : ℕ) : Prop :=
  ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides e G→#G≤#K→
    ∃ B : BorelGroupHost.{0},∃ f : G→*B.carrier,Injective f

def HaveBorelFixedExponent (K : Type) (e : ℕ) : Prop :=
  ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides e B.carrier ∧
    ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides e G→#G≤#K→
      ∃ f : G→*B.carrier,Injective f

def HaveBorelAbstractDerived (K : Type) (n : ℕ) : Prop :=
  ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
    ∃ B : BorelGroupHost.{0},∃ f : G→*B.carrier,Injective f

def HaveBorelFixedDerived (K : Type) (n : ℕ) : Prop :=
  ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides n (commutator B.carrier) ∧
    ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
      ∃ f : G→*B.carrier,Injective f

/-- The five actual arms of the printed equivalence; only (v) admits
a guest-dependent ambient host outside the indicated laws. -/
theorem printed_borel_equivalence {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (r : ℕ) (hr : 2≤r) :
    (Kunen K ↔ HaveBorelTable K) ∧
    (Kunen K ↔ HaveBorelTensor K r) ∧
    (Kunen K ↔ ∀ s ≥ 2,HaveBorelTensor K s) ∧
    (Kunen K ↔ HaveBorelClassTwo K) ∧
    (Kunen K ↔ HaveBorelAbstractExponent K 4) := by
  have ten (s : ℕ) (hs : 2≤s) (hK : Kunen K) : HaveBorelTensor K s := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    exact actual_borel_tensor_universal hk hkc hK n
  refine ⟨⟨kunen_single_decoder K,?_⟩,⟨ten r hr,?_⟩,⟨fun hK s hs=>ten s hs hK,?_⟩,
    ⟨fixedBorel_unrestricted_group_upper hk hkc,?_⟩,⟨?_,fixedBorel_external_exponent_lower hk 4 (by decide)⟩⟩
  · rintro ⟨R,hm,d⟩
    exact decoder_gives_kunen hm d
  · rintro ⟨B,h⟩
    exact actual_borel_tensor_implies_kunen hk hr B h
  · intro h
    obtain ⟨B,hB⟩ := h r hr
    exact actual_borel_tensor_implies_kunen hk hr B hB
  · rintro ⟨B,_,h⟩
    exact fixedBorel_external_exponent_lower hk 4 (by decide) (fun G _ hG _ hS=>
      ⟨B,h G hG hS⟩)
  · intro hK
    obtain ⟨B,_,_,h⟩ := fixedBorel_exponent_group_upper hk hkc hK 4 (by decide)
    exact fun G _ hG heG hS=>⟨B,h G hG heG hS⟩

theorem printed_borel_equivalence_bounded {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (e n : ℕ) (he : 3≤e) (hn : 2≤n) :
    (Kunen K ↔ HaveBorelFixedExponent K e) ∧ (Kunen K ↔ HaveBorelAbstractExponent K e) ∧
    (Kunen K ↔ HaveBorelFixedDerived K n) ∧ (Kunen K ↔ HaveBorelAbstractDerived K n) := by
  have ex := fun hK=>fixedBorel_exponent_group_upper hk hkc hK e he
  have de := fun hK=>fixedBorel_derived_group_upper hk hkc hK n hn
  have extEx : HaveBorelFixedExponent K e→HaveBorelAbstractExponent K e := by
    rintro ⟨B,_,_,h⟩ G _ hG heG hS
    exact ⟨B,h G hG heG hS⟩
  have extDe : HaveBorelFixedDerived K n→HaveBorelAbstractDerived K n := by
    rintro ⟨B,_,_,h⟩ G _ hG hnG hS
    exact ⟨B,h G hG hnG hS⟩
  have le := fixedBorel_external_exponent_lower hk e he
  have ld := fixedBorel_external_derived_lower hk n hn
  exact ⟨⟨ex,le∘extEx⟩,⟨extEx∘ex,le⟩,⟨de,ld∘extDe⟩,⟨extDe∘de,ld⟩⟩

#print axioms printed_borel_equivalence
#print axioms printed_borel_equivalence_bounded

end
end InvariantsUniversality.BorelTensors
