module
public import AntonyanDominatingNumberExact

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u
namespace IU.FixedGroupHosts
noncomputable section

theorem countable_factor_product_weight {I : Type u} {X : I → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, Nonempty (X i)]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : Cardinal.mk I ≤ κ) :
    WeightAtMost (∀ i, X i) κ := by
  let B (i : I) := countableBasis (X i)
  have hB (i : I) : (B i).Nonempty := by
    obtain ⟨U,hU,_,_⟩ := (isBasis_countableBasis (X i)).exists_subset_of_mem_open
      (Set.mem_univ (Classical.arbitrary (X i))) isOpen_univ
    exact ⟨U,hU⟩
  choose e he using fun i => (countable_countableBasis (X i)).exists_eq_range (hB i)
  let W (c : Finset (I × ℕ)) : Set (∀ i, X i) :=
    ⋂ p ∈ c, (fun x : (∀ i, X i) => x p.1) ⁻¹' e p.1 p.2
  refine ⟨Set.range W,?_,Cardinal.mk_range_le.trans ?_⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨c,rfl⟩
      refine isOpen_biInter_finset fun p _ => ?_
      have hp : e p.1 p.2 ∈ B p.1 := by
        change e p.1 p.2 ∈ countableBasis (X p.1)
        rw [he]
        exact Set.mem_range_self _
      exact (isOpen_of_mem_countableBasis hp).preimage (continuous_apply _)
    · intro x U hx hU
      obtain ⟨V,⟨q,F,hq,rfl⟩,hxV,hVU⟩ := (isTopologicalBasis_pi
        (fun i => isBasis_countableBasis (X i))).exists_subset_of_mem_open hx hU
      have hchoose (i : I) (hi : i ∈ F) : ∃ n, e i n = q i := by
        have h := hq i hi
        rw [he] at h
        exact h
      choose! L hL using hchoose
      let c := F.image fun i => (i,L i)
      refine ⟨W c,Set.mem_range_self c,?_,?_⟩
      · apply Set.mem_iInter.mpr
        rintro ⟨i,n⟩
        apply Set.mem_iInter.mpr
        intro hi
        obtain ⟨j,hj,heq⟩ := Finset.mem_image.mp hi
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
        change x j ∈ e j (L j)
        rw [hL j hj]
        exact hxV j hj
      · intro y hy
        refine hVU fun i hi => ?_
        have hh := Set.mem_iInter.mp (Set.mem_iInter.mp hy (i,L i)) (Finset.mem_image_of_mem _ hi)
        change y i ∈ e i (L i) at hh
        rw [hL i hi] at hh
        exact hh
  · refine (Cardinal.mk_le_of_surjective List.toFinset_surjective).trans
      ((Cardinal.mk_list_le_max _).trans (max_le hκ ?_))
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id',Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact (mul_le_mul' hI hκ).trans_eq (Cardinal.mul_eq_self hκ)

theorem weight_lower_of_discrete_spikes {I X : Type u} [TopologicalSpace X]
    {κ : Cardinal.{u}} (hX : WeightAtMost X κ) (p : I → X) (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hp : ∀ i, p i ∈ U i)
    (hx : ∀ i j, p j ∈ U i → j=i) : Cardinal.mk I ≤ κ := by
  obtain ⟨B,hB,hκ⟩ := hX
  choose V hVB hpV hVU using fun i => hB.exists_subset_of_mem_open (hp i) (hU i)
  let e (i : I) : B := ⟨V i,hVB i⟩
  have he : Function.Injective e := by
    intro i j hij
    have hj : p j ∈ V i := by
      rw [show V i = V j from congrArg Subtype.val hij]
      exact hpV j
    exact (hx i j (hVU i hj)).symm
  exact (Cardinal.mk_le_of_injective he).trans hκ

def productFixedAction {I : Type u} {X : I → Type} [∀ i, TopologicalSpace (X i)]
    (A : ∀ i, FixedAction (X i)) : FixedAction (∀ i, X i) where
  act g x i := (A i).act g (x i)
  continuity := continuous_pi fun i =>
    (A i).continuity.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  zero_act := by intro x; funext i; exact (A i).zero_act (x i)
  add_act := by intro g h x; funext i; exact (A i).add_act g h (x i)

def idleFixedAction (X : Type u) [TopologicalSpace X] : FixedAction X where
  act := fun _ x => x
  continuity := continuous_snd
  zero_act _ := rfl
  add_act _ _ _ := rfl

#print axioms countable_factor_product_weight
#print axioms weight_lower_of_discrete_spikes
end
end IU.FixedGroupHosts
