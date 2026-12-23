module
public import JointGroupsWeakBudgetExact
public import JointGroupsFixedPaletteExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem allCover_external {I : Type u} (J : ExceptionIdeal I)
    (D : Type u) [Group D] (a b : I → Cardinal.{u}) (q : Cardinal.{u}) :
    AllClassTwoCover J a b q → groupCoverExternal J D a b q :=
  joint_cover_of_coding (R:=fun i (G : ClassTwoCode (a i)) (H : ClassTwoCode (b i)) =>
    G.val.receives H.val) (S:=fun i (G : DerivedCode D (a i)) (H : ClassTwoCode (b i)) =>
    G.val.val.receives H.val) J (fun _ G => G.val) (fun _ H => H) (fun _ _ _ h => h) q

theorem all_groups_weak_palette_equiv {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i)
    (harith : ∀ i, b i ^ (ℵ₀ : Cardinal.{u}) = max (b i) (2 ^ ℵ₀))
    (q : Cardinal.{u}) :
    AllClassTwoCover J a b q ↔
      WeakTableCover J a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
  constructor
  · intro h
    let e : Multiplicative (Pp 2) →* ULift.{u} (Multiplicative (Pp 2)) :=
      MulEquiv.ulift.symm.toMonoidHom
    have he : Function.Injective e :=
      (MulEquiv.ulift : ULift.{u} (Multiplicative (Pp 2)) ≃* _).symm.injective
    have hE := (joint_groups_lower J (by decide : 2 ≤ (2 : ℕ)) e he ha hb q
      (allCover_external J _ a b q h)).2.2
    exact ⟨all_classTwo_cover_reads_weak J ha q h,hE⟩
  · rintro ⟨hW,hE⟩
    have hM := (max_continuum_setCover J (X:=fun i => ((b i)^ℵ₀).ord.ToType)
      (fun i => (Cardinal.mk_ord_toType _).trans (harith i)) q).mpr hE
    exact cofinalAt_budget_mono (max_le le_rfl le_rfl) (all_groups_upper_from_weak J ha hb hab hW hM)

theorem all_groups_small_palette_equiv {I : Type u} (J : ExceptionIdeal I)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i)
    (hsmall : ∀ i, a i ≤ (2 : Cardinal.{u}) ^ ℵ₀)
    (harith : ∀ i, b i ^ (ℵ₀ : Cardinal.{u}) = max (b i) (2 ^ ℵ₀))
    (q : Cardinal.{u}) :
    AllClassTwoCover J a b q ↔
      TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
  let k := (2 : Cardinal.{u}) ^ ℵ₀
  have hk : ℵ₀ ≤ k := (Cardinal.cantor _).le
  have hcard : Cardinal.mk (ULift.{u} (Pp 2)) ≤ k := by
    rw [Cardinal.mk_uLift]
    have h : Cardinal.lift.{u} (Cardinal.mk (Pp 2)) ≤ Cardinal.lift.{u} (ℵ₀ : Cardinal.{0}) :=
      Cardinal.lift_le.mpr (mk_primary_le 2 (by decide))
    rw [Cardinal.lift_aleph0] at h
    exact h.trans hk
  obtain ⟨u,hu⟩ := embeds_small_divisible (ULift.{u} (Pp 2)) hcard
  let liftP : Pp 2 ≃+ ULift.{u} (Pp 2) := AddEquiv.ulift.symm
  let e : Multiplicative (Pp 2) →* Multiplicative (SmallDivisible k) :=
    (u.comp liftP.toAddMonoidHom).toMultiplicative
  have he : Function.Injective e := hu.comp liftP.injective
  let D := Multiplicative (SmallDivisible k)
  have hf := joint_groups_fixed_palette_equiv J (D:=SmallDivisible k) (smallDivisible_card hk).le
    (by decide : 2 ≤ (2 : ℕ)) e he ha hb hab harith q
  refine ⟨fun h => hf.1.mp (hf.2.1.mp (allCover_external J D a b q h)),?_⟩
  intro h
  exact joint_cover_of_coding (R:=fun i (G : DerivedCode D (a i)) (H : DerivedCode D (b i)) =>
    G.val.val.receives H.val.val) (S:=fun i (G : ClassTwoCode (a i)) (H : ClassTwoCode (b i)) =>
    G.val.receives H.val) J
      (fun i G => (⟨G,classTwo_fits_smallDivisible (hsmall i) G⟩ : DerivedCode D (a i)))
      (fun _ H => H.val) (fun _ _ _ h => h) q (hf.1.mpr h)

#print axioms all_groups_weak_palette_equiv
#print axioms all_groups_small_palette_equiv
end
end IU.Root.Ch17.JointGroups
