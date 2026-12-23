module
public import JointGroupsArbitraryUpperExact
public import JointGroupsLowerExact
public import JointGroupsSequencePaletteExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem groupCoverInternal_external {I : Type u} (J : ExceptionIdeal I) (D : Type u) [Group D]
    (a b : I → Cardinal.{u}) (q : Cardinal.{u}) :
    groupCoverInternal J D a b q → groupCoverExternal J D a b q :=
  joint_cover_of_coding (R:=fun i (G : DerivedCode D (a i)) (H : DerivedCode D (b i)) =>
    G.val.val.receives H.val.val) (S:=fun i (G : DerivedCode D (a i)) (H : ClassTwoCode (b i)) =>
    G.val.val.receives H.val) J (fun _ G => G) (fun _ H => H.val) (fun _ _ _ h => h) q

theorem joint_groups_fixed_palette_equiv {I : Type u} (J : ExceptionIdeal I)
    {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {p : ℕ} (hp : 2 ≤ p) (e : Multiplicative (Pp p) →* Multiplicative D) (he : Function.Injective e)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i)
    (harith : ∀ i, b i ^ (ℵ₀ : Cardinal.{u}) = max (b i) (2 ^ ℵ₀))
    (q : Cardinal.{u}) :
    (groupCoverInternal J (Multiplicative D) a b q ↔
       (TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q)) ∧
    (groupCoverExternal J (Multiplicative D) a b q ↔ groupCoverInternal J (Multiplicative D) a b q) ∧
    (TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b q ↔
      groupCoverInternal J (Multiplicative D) a b q) := by
  have hlow := joint_groups_lower J hp e he ha hb q
  have hRlow : TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b q →
      TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
    apply continuum_table_lower J ha hb _ q
    intro i
    rw [Cardinal.mk_uLift,mk_coherent_scalars hp,Cardinal.lift_power,Cardinal.lift_aleph0]
    simp
  have hu : (TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q) →
      groupCoverInternal J (Multiplicative D) a b q := by
    rintro ⟨hB,hE⟩
    have hM := (max_continuum_setCover J (X:=fun i => ((b i)^ℵ₀).ord.ToType)
      (fun i => (Cardinal.mk_ord_toType _).trans (harith i)) q).mpr hE
    exact cofinalAt_budget_mono (max_le le_rfl le_rfl) (joint_groups_upper J hd ha hb hab hB hM)
  have hx := groupCoverInternal_external J (Multiplicative D) a b q
  exact ⟨⟨fun h => (hlow (hx h)).2,hu⟩,⟨fun h => hu (hlow h).2,hx⟩,
    ⟨fun h => hu (hRlow h),fun h => (hlow (hx h)).1⟩⟩

#print axioms joint_groups_fixed_palette_equiv
end
end IU.Root.Ch17.JointGroups
