import Comparison1634
import OwnerPower1634

/-! §16.3.4. Transport of cardinal preservation and cardinality of
the full power set along the complete order equivalence swapping
the two forcing coordinates. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B C : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
  {a κ θ : Cardinal.{u}}

/-- The density equivalence of the public regular-open construction
applied to exchanging the two coordinates of the actual order. -/
def swapRO (P Q : Type u) [Preorder P] [Preorder Q] :
    PosetRO (P × Q) ≃o PosetRO (Q × P) :=
  let e : Q × P ≃o P × Q := OrderIso.prodComm
  denseROIso e (fun _ _ => e.le_iff_le) (fun t => ⟨e.symm t,(e.apply_symm_apply t).le⟩)

theorem preservedOrderIso (e : B ≃o C) (h : (cardinalCollapseTruth κ : B) = ⊥) :
    (cardinalCollapseTruth κ : C) = ⊥ := by
  refine preserved_of_noShortPartition fun I hi x => ?_
  apply e.symm.injective
  rw [e.symm.map_iInf,e.symm.map_bot]
  simp only [e.symm.map_iSup]
  refine noShortMatrix h hi (fun j i => e.symm ((x j).piece i)) ?_
  intro j i k hik
  apply disjoint_iff.mpr
  rw [← e.symm.map_inf,disjoint_iff.mp ((x j).apart hik),e.symm.map_bot]

theorem orderIsoBits (e : B ≃o C) (x y : Color a → B) :
    beq (bitsName (e ∘ x)) (bitsName (e ∘ y)) =
      e (beq (bitsName x) (bitsName y)) := by
  have himp (v w : B) : e (v ⇨ w) = (e v ⇨ e w) := by
    apply eq_of_forall_le_iff
    intro z
    obtain ⟨t,rfl⟩ := e.surjective z
    rw [e.le_iff_le,le_himp_iff,le_himp_iff,← e.map_inf,e.le_iff_le]
  simp only [bitsName_eq,e.map_iInf,e.map_inf,himp,Function.comp_apply]

theorem powerOrderIso {P : Type u} [Preorder P] [Nonempty P] (e : PosetRO P ≃o C)
    (hκ : ℵ₀ ≤ κ) (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥)
    (h : Power (PosetRO P) a κ) : Power C a κ := by
  obtain ⟨f,hf⟩ := h.witness
  obtain ⟨D,hD⟩ := (toPowerEq h).1
  have hu (v : Color a → PosetRO P) :
      (⨆ j, beq (bitsName v) (bitsName (D j))) = ⊤ := by
    simp only [bitsName_eq]
    exact hD v
  refine powerFromList hκ (preservedOrderIso e hh) (fun i => e ∘ f i) ?_ (fun j => e ∘ D j) ?_
  · intro i j hij
    rw [orderIsoBits,hf i j hij,e.map_bot]
  · intro v
    have he : e ∘ (e.symm ∘ v) = v := funext fun i => e.apply_symm_apply _
    have hm := congrArg e (hu (e.symm ∘ v))
    simp only [e.map_iSup,← orderIsoBits,he,e.map_top] at hm
    exact hm

theorem Arithmetic.orderIso {P : Type u} [Preorder P] [Nonempty P]
    (h : Arithmetic (PosetRO P)) (e : PosetRO P ≃o C) : Arithmetic C :=
  ⟨fun μ hm => preservedOrderIso e (h.preserved μ hm),
    powerOrderIso e inf2 (h.preserved _ inf2) h.continuum,
    powerOrderIso e inf3 (h.preserved _ inf3) h.subsets⟩

/-- Preserving the ground size of the old power set forces the new
power to be at least that size. Thus the actual preparation supplies
the ground bound needed for name counting without any extra GCH input. -/
theorem groundPowerLe [Nontrivial B] (h : Power B a θ)
    (hh : (cardinalCollapseTruth (2 ^ a) : B) = ⊥) : 2 ^ a ≤ θ := by
  classical
  by_contra! hlt
  have hs : #(Color (2 ^ a)) = #(Set (Color a)) := by rw [mk_set,mk_ord_toType,mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hs
  let f (i : Color (2 ^ a)) (j : Color a) : B := if j ∈ e i then ⊤ else ⊥
  have hn (i j : Color (2 ^ a)) (hij : i ≠ j) : beq (bitsName (f i)) (bitsName (f j)) = ⊥ := by
    obtain ⟨k,hk⟩ := not_forall.mp (Set.ext_iff.not.mp (e.injective.ne hij))
    rw [bitsName_eq]
    refine bot_unique ((iInf_le _ k).trans ?_)
    by_cases hi : k ∈ e i
    · have hj : k ∉ e j := fun t => hk (iff_of_true hi t)
      simp [f,hi,hj]
    · have hj : k ∈ e j := Classical.byContradiction fun t => hk (iff_of_false hi t)
      simp [f,hi,hj]
  obtain ⟨E,hE,he,_⟩ := h
  have hm (i : Color (2 ^ a)) : mem (bitsName (f i)) E = ⊤ := (hE _).trans (bitsName_sub _)
  exact top_ne_bot (he.symm.trans (noShortEnumeration hh E _ hm hn θ hlt))

/-- The public two empty rows satisfy the owner's coherence condition. -/
instance prepNonempty1634 : Nonempty (IU1635.Q K2.{u} K3 K1) :=
  ⟨⟨(LockedRows.empty (aleph0_pos.trans_le inf2),LockedRows.empty (aleph0_pos.trans_le inf1)),
    fun _ => Set.empty_subset _⟩⟩

theorem withRealsNonempty : Nonempty (IU1635.WithReals K2.{u} K3 K1) := inferInstance

theorem withRealsNontrivial : Nontrivial (PosetRO (IU1635.WithReals K2.{u} K3 K1)) := by
  let p := Classical.arbitrary (IU1635.WithReals K2.{u} K3 K1)
  exact ⟨⟨condition p,⊥,fun e => roSet_bot p ((condition_le_iff _ _).mp e.le)⟩⟩

theorem preparationGroundBound (prep : IU1635.Preparation K2.{u} K3 K1) :
    (2 : Cardinal.{u}) ^ K2 = K3 := by
  let P := IU1635.Q K2.{u} K3 K1
  let p := Classical.arbitrary P
  have ht : condition p ≠ ⊥ := fun e => roSet_bot p ((condition_le_iff _ _).mp e.le)
  let : Nontrivial (PosetRO P) := ⟨⟨condition p,⊥,ht⟩⟩
  obtain ⟨_,_,_,hh,hp,_⟩ := prep
  have hsize : Power (PosetRO P) K2 K3 := ofPowerEq inf3 hp.2 (hh.1 _ inf3)
  exact le_antisymm (groundPowerLe hsize (hh.1 _ (inf2.trans (cantor K2).le)))
    (succ_le_of_lt (cantor K2))

/-- Exact nominal negative ending. The producer need only supply its
preparation. No cardinal arithmetic of the continuation is assumed. -/
theorem withRealsArithmetic (hCH : (2 : Cardinal.{u}) ^ ℵ₀ = K1)
    (prep : IU1635.Preparation K2.{u} K3 K1) :
    Arithmetic (PosetRO (IU1635.WithReals K2.{u} K3 K1)) := by
  let P := IU1635.Q K2.{u} K3 K1
  have hG := preparationGroundBound prep
  obtain ⟨hs,hcl,hcc,hh,hp,_⟩ := prep
  have hd : ∃ D : Set P, #D ≤ K3 ∧ SparseNames.DenseBelow (fun p => p ∈ D) :=
    ⟨Set.univ,mk_univ.trans_le hs.le,fun p => ⟨p,le_rfl,Set.mem_univ _⟩⟩
  obtain ⟨f,hf⟩ := ownerWitness hp.1
  obtain ⟨hc,hr,h1,_⟩ := productArithmeticPreserved hCH hG hcl hh.1 hcc hd f hf
  have h : Arithmetic (PosetRO (P × Add K2.{u})) := ⟨hc,hr,h1⟩
  exact h.orderIso (swapRO P (Add K2.{u}))

end IU1634
end
