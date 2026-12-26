import UniFSigma1633

/-! The two power equalities after §16.3.3, expressed on the donor's
complete Boolean algebra. A single name can equal at most countably many
ground subsets on nonzero pieces. -/
noncomputable section
namespace IU.Model1636
open Cardinal LockedRows IU1631
open DeltaCount (Stage)
open scoped Classical
variable {B A : Type} [CompleteBooleanAlgebra B]
variable {κ Λ θ : Cardinal.{0}}

def finalSameBits (f g : A → B) : B := ⨅ i, biimp (f i) (g i)

/-- The test of §16.3.5 for an arbitrary complete Boolean algebra.
The index covering a given subset in the first clause may be mixed.
The second clause gives one subset missed on every positive piece. -/
def FinalPower (B : Type) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{0}) : Prop :=
  (∃ f : Stage θ → Stage κ → B, ∀ g : Stage κ → B, (⨆ i, finalSameBits g (f i)) = ⊤) ∧
  ∀ μ : Cardinal.{0}, μ < θ → ∀ f : Stage μ → Stage κ → B,
    ∃ g : Stage κ → B, ∀ i, finalSameBits g (f i) = ⊥

private def subsetBits (B : Type) [CompleteBooleanAlgebra B] (S : Set A) (x : A) : B :=
  if x ∈ S then ⊤ else ⊥

private theorem bit_restrict {p : B} {f g : A → B} (h : p ≤ finalSameBits f g) (x : A) :
    p ⊓ f x = p ⊓ g x := by
  have hx : p ≤ biimp (f x) (g x) := h.trans (iInf_le _ x)
  exact le_antisymm (le_inf inf_le_left (le_himp_iff.mp (hx.trans inf_le_left)))
    (le_inf inf_le_left (le_himp_iff.mp (hx.trans inf_le_right)))

private theorem distinct_pure (t : A → B) (S T : Set A) (hne : S ≠ T) :
    Disjoint (finalSameBits (subsetBits B S) t) (finalSameBits (subsetBits B T) t) := by
  apply disjoint_iff.mpr
  by_contra h
  apply hne
  ext x
  let p := finalSameBits (subsetBits B S) t ⊓ finalSameBits (subsetBits B T) t
  have e : p ⊓ subsetBits B S x = p ⊓ subsetBits B T x :=
    (bit_restrict (g := t) inf_le_left x).trans (bit_restrict inf_le_right x).symm
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T
  · exact iff_of_true hs ht
  · simp only [subsetBits,ite_eq_left hs,ite_eq_right ht,inf_top_eq,inf_bot_eq] at e
    exact (h e).elim
  · simp only [subsetBits,ite_eq_right hs,ite_eq_left ht,inf_bot_eq,inf_top_eq] at e
    exact (h e.symm).elim
  · exact iff_of_false hs ht

private def possibleGround (t : A → B) : Set (Set A) :=
  {S | finalSameBits (subsetBits B S) t ≠ ⊥}

/-- Positive equality values for distinct ground subsets form an antichain. -/
private theorem possibleGround_count (hc : CCC B) (t : A → B) :
    #(possibleGround t) ≤ ℵ₀ := by
  let f (S : possibleGround t) := finalSameBits (subsetBits B S.val) t
  have ha : IsAntichainBV (Set.range f) := by
    constructor
    · rintro ⟨S,hS⟩
      exact S.property hS
    · rintro _ ⟨S,rfl⟩ _ ⟨T,rfl⟩ h
      exact distinct_pure t _ _ (fun e => h (congrArg f (Subtype.ext e)))
  have hinj : Function.Injective f := by
    intro S T h
    by_contra hne
    have hd : Disjoint (f S) (f T) := distinct_pure t _ _ (fun e => hne (Subtype.ext e))
    rw [← h] at hd
    exact S.property (disjoint_self.mp hd)
  have he : #(Set.range f) = #(possibleGround t) := by
    simpa only [lift_id] using mk_range_eq_of_injective hinj
  exact he.symm.trans_le (hc _ ha).le_aleph0

theorem final_power (hκ : ℵ₀ ≤ κ) (_hΛ : ℵ₀ ≤ Λ) (hB : #B ≤ Λ) (hle : Λ ≤ θ)
    (hp : (2 : Cardinal.{0}) ^ κ = θ) (hc : CCC B) : FinalPower B κ θ := by
  constructor
  · have hsize : #(Stage κ → B) ≤ #(Stage θ) := by
      rw [mk_arrow, lift_id, lift_id, mk_ord_toType, mk_ord_toType]
      apply (power_le_power_right (hB.trans hle)).trans_eq
      rw [← hp, ← power_mul, mul_eq_self hκ]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hsize
    have surj := (Function.leftInverse_invFun e.injective).surjective
    refine ⟨Function.invFun e, fun g => ?_⟩
    obtain ⟨i,hi⟩ := surj g
    apply top_unique
    apply le_iSup_of_le i
    rw [hi]
    exact le_iInf fun _ => le_inf (le_himp_iff.mpr inf_le_right) (le_himp_iff.mpr inf_le_right)
  · intro μ hμ f
    let T (i : Stage μ) := possibleGround (f i)
    have hl : ℵ₀ < θ := hκ.trans_lt ((Cardinal.cantor κ).trans_eq hp)
    have small : #(⋃ i, T i) < θ := by
      have hu : (⨆ i, #(T i)) ≤ ℵ₀ := ciSup_le' fun i => possibleGround_count hc (f i)
      apply (mk_iUnion_le T).trans_lt
      apply (mul_le_max _ _).trans_lt
      exact max_lt (max_lt ((mk_ord_toType μ).trans_lt hμ) (hu.trans_lt hl)) hl
    have miss : ∃ S, S ∉ ⋃ i, T i := by
      by_contra! h
      have hcover : (Set.univ : Set (Set (Stage κ))) ⊆ ⋃ i, T i := fun S _ => h S
      have hh := (mk_le_mk_of_subset hcover).trans_lt small
      rw [mk_univ,mk_set,mk_ord_toType,hp] at hh
      exact lt_irrefl _ hh
    obtain ⟨S,hS⟩ := miss
    exact ⟨subsetBits B S,fun i => by
      by_contra h
      exact hS (Set.mem_iUnion.mpr ⟨i,h⟩)⟩

/-- At the exact density and arithmetic hypotheses of the realization,
the size estimate follows from the public ccc counting theorem. -/
theorem final_power_of_density [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hΛ : ℵ₀ ≤ Λ)
    (hpow : Λ ^ ℵ₀ = Λ) (hle : Λ ≤ θ) (hp : (2 : Cardinal.{0}) ^ κ = θ)
    (hc : CCC B) (hd : DensityLE B Λ) : FinalPower B κ θ :=
  final_power hκ hΛ (IU1631.size_le hΛ (IU1631.count_of_ccc hΛ hc hd hpow)) hle hp hc

#print axioms final_power
#print axioms final_power_of_density
end IU.Model1636
