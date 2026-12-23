module
public import JointGroupsWeakFinalExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups

/-- Simultaneous tables and groups (17.8.1, `cmp:thm:joint-groups`).
A cardinal bound on the minimum number of hosts is expressed by
`Cover ... q`, i.e. a family of size at most `q`. The assertions
hold for every `q`. All group homomorphisms used in the comparison
are ordinary embeddings; fitting in the divisible group is a
condition on the derived group and is not part of an embedding. -/
theorem joint_groups_exact {I : Type u} (J : ExceptionIdeal I)
    {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] (hd : Cardinal.mk D ≤ 2 ^ ℵ₀)
    {p : ℕ} (hp : p.Prime) (e : Multiplicative (Pp p) →* Multiplicative D) (he : Function.Injective e)
    {a b : I → Cardinal.{u}} (ha : ∀ i, ℵ₀ ≤ a i) (hb : ∀ i, ℵ₀ ≤ b i) (hab : ∀ i, a i ≤ b i) :
    let B := TableCover J (fun _ => ULift.{u} Bool) a b
    let R := TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b
    let H := groupCoverInternal J (Multiplicative D) a b
    let Hext := groupCoverExternal J (Multiplicative D) a b
    let E := SetCover J (fun _ => RealAlphabet) a b
    let M := SetCover J (fun i => ((b i)^ℵ₀).ord.ToType) a b
    let W := WeakTableCover J a b
    let A := AllClassTwoCover J a b
    (∀ q, (R q → B q ∧ E q) ∧ (H q → Hext q) ∧ (Hext q → R q)) ∧
    (∀ q r, B q → M r → H (max q r)) ∧
    ((∀ i, b i ^ (ℵ₀ : Cardinal.{u}) = max (b i) (2 ^ ℵ₀)) →
      (∀ q, (H q ↔ B q ∧ E q) ∧ (Hext q ↔ H q) ∧ (R q ↔ H q) ∧ (A q ↔ W q ∧ E q)) ∧
      ((∀ i, a i ≤ (2 : Cardinal.{u}) ^ ℵ₀) → ∀ q, A q ↔ B q ∧ E q)) := by
  dsimp only
  have hp₂ := hp.two_le
  have hR (q : Cardinal.{u}) :
      TableCover J (fun _ => ULift.{u} (CoherentScalars p)) a b q →
        TableCover J (fun _ => ULift.{u} Bool) a b q ∧ SetCover J (fun _ => RealAlphabet) a b q := by
    apply continuum_table_lower J ha hb _ q
    intro i
    rw [Cardinal.mk_uLift,mk_coherent_scalars hp₂,Cardinal.lift_power,Cardinal.lift_aleph0]
    simp
  refine ⟨fun q => ⟨hR q,groupCoverInternal_external J _ a b q,
    fun h => (joint_groups_lower J hp₂ e he ha hb q h).1⟩,fun _ _ => joint_groups_upper J hd ha hb hab,?_⟩
  intro hh
  exact ⟨fun q => by
    obtain ⟨h₁,h₂,h₃⟩ := joint_groups_fixed_palette_equiv J hd hp₂ e he ha hb hab hh q
    exact ⟨h₁,h₂,h₃,all_groups_weak_palette_equiv J ha hb hab hh q⟩,
    fun hsm q => all_groups_small_palette_equiv J ha hb hab hsm hh q⟩

#print axioms joint_groups_exact
end IU.Root.Ch17.JointGroups
