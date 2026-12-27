import SmallCenter1639

/-! A basis is thinned by deleting inactive and zero vectors.
Positive occurrences of different remaining vectors at one label
are disjoint, by independence. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

theorem thin_fibers {I X : Type} (hk : ℵ₀ ≤ κ) (ht : Thin κ B)
    (f : I → X) (hx : #X ≤ κ) (b : I → B) (hb : ∀ i, ⊥ < b i)
    (he : ∀ i j, f i = f j → ⊥ < b i ⊓ b j → i = j) : #I ≤ κ := by
  let S (x : X) := {i : I | f i = x}
  have h (x) : #(S x) ≤ κ := by
    let v (i : S x) := b i.val
    have hv : Function.Injective v := by
      intro i j e
      have hh : ⊥ < v i ⊓ v j := by rw [e,inf_idem];exact hb _
      exact Subtype.ext (he _ _ (i.property.trans j.property.symm) hh)
    rw [← mk_range_eq v hv]
    apply ht
    constructor
    · rintro ⟨i,hi⟩
      exact (hb _).ne' hi
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    apply disjoint_iff.mpr
    by_contra hn
    exact hne (congrArg b (he _ _ (i.property.trans j.property.symm)
      (bot_lt_iff_ne_bot.mpr hn)))
  have hu : (⋃ x, S x) = Set.univ := Set.eq_univ_of_forall fun i =>
    Set.mem_iUnion.mpr ⟨f i,rfl⟩
  have hcard := (mk_iUnion_le S).trans ((mul_le_mul' hx (ciSup_le' h)).trans_eq
    (Cardinal.mul_eq_self hk))
  rwa [hu,mk_univ] at hcard

variable {T : Canvas μ B C} {L : Fiber μ B} {hg : ClassTwo L.Point}
  {U : Projection T L.congruence hg} {l : ℕ}

theorem shrink (W : U.Basis n l) :
    ∃ V : U.Basis n l, ∀ i : V.S, ⊥ < i.val.1 ∧ i.val.2 ≠ 0 := by
  let S := {i ∈ W.S | ⊥ < i.1 ∧ i.2 ≠ 0}
  let e (i : S) : W.S := ⟨i.val,i.property.1⟩
  have hi : Indep S := by
    intro i h p hp he k hk
    exact W.hi i h.1 p hp he k (move (S := S \ {i}) (T := W.S \ {i}) (fun _ hh => ⟨hh.1.1,hh.2⟩) le_rfl hk)
  have hm : Total (level U.chart l.factorial) S := by
    intro r hr y hy
    obtain ⟨s,hs,hsr,h⟩ := W.total r hr y hy
    refine ⟨s,hs,hsr,span_le (P := span S s) ?_ h⟩
    intro p x hx hsp
    by_cases h0 : x = 0
    · rw [h0]
      exact zero_mem _
    exact basic ⟨hx,hs.trans_le hsp,h0⟩ hsp
  exact ⟨⟨S,hi,hm,W.g ∘ e,fun i => W.val (e i),fun i => W.central (e i),
    fun i => W.divides (e i)⟩,fun i => i.property.2⟩

theorem basis_bound (ht : Thin K B) (hL : Net K L.congruence) (W : U.Basis n l)
    (hW : ∀ i : W.S, ⊥ < i.val.1 ∧ i.val.2 ≠ 0) : #W.S ≤ K := by
  obtain ⟨v,hv⟩ := hL
  choose f hf using fun i : W.S =>
    refine_sup (le_top.trans (hv (W.g i))) (hW i).1
  let b (i : W.S) := i.val.1 ⊓ L.congruence.eq (W.g i) (v (f i))
  refine thin_fibers second_regular.aleph0_le ht f (mk_ord_toType _).le b hf ?_
  intro i j e hp
  have h (i : W.S) := ((W.val i).mono (inf_le_left : b i ≤ _)).change
    (flipEq (inf_le_right : b i ≤ L.congruence.eq (W.g i) (v (f i))))
  have he : U.value (b i) (v (f j)) i.val.2 := by rw [← e];exact h i
  have eq := (he.mono inf_le_left).unique ((h j).mono inf_le_right) hp
  by_contra hn
  have hx : (1 : ℤ) • i.val.2 ∈ span (W.S \ {i.val}) (b i ⊓ b j) := by
    rw [one_smul,eq]
    exact basic ⟨j.property,fun e => hn (Subtype.ext e.symm)⟩
      (inf_le_right.trans inf_le_left)
  have hz := W.hi _ i.property _ hp (inf_le_left.trans inf_le_left) _ hx
  rw [one_smul] at hz
  exact (hW i).2 hz

end IU1639.NamedGroup.Successive
