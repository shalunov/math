import BGCuts

/-! Data recorded by a single presentation on the global block labels. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

structure Profile (T : Set Law) (n : ℕ) (μ : Cardinal.{u}) (Y D : Type u) [CommGroup D] where
  G : Type u
  inst : Group G
  C : Subgroup G
  central : C ≤ Subgroup.center G
  η : C →* D
  faithful : Function.Injective η
  A : Set Y
  mark : F T μ Y →* G
  onto : Function.Surjective mark
  fixed : ∀ w, mark (mask T μ A w) = mark w
  last : centralLayer (F T μ Y) n ≤ C.comap mark
  invariant : (cuts T μ Y).Invariant (C.comap mark)

attribute [instance] Profile.inst

variable {T : Set Law} {n : ℕ} {μ : Cardinal.{u}} {Y D : Type u} [CommGroup D]
namespace Profile

variable (P : Profile T n μ Y D)

def R (w : F T μ Y) (d : D) : Prop :=
  ∃ c : P.C, P.mark w = c.val ∧ P.η c = d

theorem R_one : P.R 1 1 := ⟨1,map_one _,map_one _⟩

theorem R_at_one {d : D} (h : P.R 1 d) : d = 1 := by
  obtain ⟨c,hc,rfl⟩ := h
  have e : c = 1 := Subtype.ext (hc.symm.trans (map_one _))
  rw [e,map_one]

theorem R_mul {w x : F T μ Y} {d e : D} (hw : P.R w d) (hx : P.R x e) : P.R (w*x) (d*e) := by
  obtain ⟨c,hc,rfl⟩ := hw
  obtain ⟨b,hb,rfl⟩ := hx
  exact ⟨c*b,by rw [map_mul,hc,hb]; rfl,map_mul _ _ _⟩

theorem R_inv {w : F T μ Y} {d : D} (hw : P.R w d) : P.R w⁻¹ d⁻¹ := by
  obtain ⟨c,hc,rfl⟩ := hw
  exact ⟨c⁻¹,by rw [map_inv,hc]; rfl,map_inv _ _⟩

theorem R_conj {w : F T μ Y} {d : D} (hw : P.R w d) (x : F T μ Y) :
    P.R (x*w*x⁻¹) d := by
  obtain ⟨c,hc,rfl⟩ := hw
  refine ⟨c,?_,rfl⟩
  rw [map_mul,map_mul,map_inv,hc,Subgroup.mem_center_iff.mp (P.central c.property),
    mul_inv_cancel_right]

def raw (w : F T μ Y) : Option D :=
  if h : P.mark w ∈ P.C then some (P.η ⟨_,h⟩) else none

theorem raw_iff (w : F T μ Y) (d : D) : P.raw w = some d ↔ P.R w d := by
  constructor
  · unfold raw
    split
    · next h => exact fun e => ⟨⟨_,h⟩,rfl,Option.some.inj e⟩
    · simp
  · rintro ⟨c,hc,rfl⟩
    have h : P.mark w ∈ P.C := hc.symm ▸ c.property
    rw [raw,dite_eq_left h,show (⟨_,h⟩ : P.C) = c from Subtype.ext hc]

end Profile

/-- Coordinates indexed by finite subsets of blocks. -/
abbrev Coeff (Y D : Type u) [CommGroup D] := Finset Y →₀ Additive D

namespace Coeff

def cost (v : Coeff Y D) (U : Set Y) : D :=
  v.prod (fun S d => if (S : Set Y) ⊆ U then d.toMul else 1)

theorem cost_zero (U : Set Y) : cost (0 : Coeff Y D) U = 1 := by
  simp [cost]

theorem cost_add (v w : Coeff Y D) (U : Set Y) :
    cost (v+w) U = cost v U * cost w U := by
  unfold cost
  apply Finsupp.prod_add_index
  · intros
    split <;> rfl
  · intros
    split
    · rfl
    · exact (one_mul _).symm

theorem cost_neg (v : Coeff Y D) (U : Set Y) :
    cost (-v) U = (cost v U)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [←cost_add,add_neg_cancel,cost_zero]

theorem cost_single (S : Finset Y) (d : D) (U : Set Y) :
    cost (Finsupp.single S (Additive.ofMul d)) U = if (S : Set Y) ⊆ U then d else 1 := by
  unfold cost
  rw [Finsupp.prod_single_index (by split <;> rfl)]
  rfl

def keep (v : Coeff Y D) (A : Set Y) : Coeff Y D :=
  v.filter (fun S => (S : Set Y) ⊆ A)

theorem cost_keep (v : Coeff Y D) (A U : Set Y) : cost (keep v A) U = cost v (U ∩ A) := by
  unfold cost keep
  rw [Finsupp.prod_filter_index,Finsupp.support_filter,Finset.prod_filter]
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro S _
  by_cases h : (S : Set Y) ⊆ A <;> simp [Set.subset_inter_iff,h]

theorem vanish (v : Coeff Y D) (h : ∀ S ∈ v.support, cost v (S : Set Y) = 1) : v = 0 := by
  by_contra hn
  obtain ⟨S,hs,hmin⟩ := Finset.exists_min_image v.support Finset.card
    (Finsupp.support_nonempty_iff.mpr hn)
  have e := h S hs
  unfold cost at e
  rw [Finsupp.prod_eq_single S,ite_eq_left (Set.Subset.refl _)] at e
  · exact Finsupp.mem_support_iff.mp hs (Additive.toMul.injective e)
  · intro B hb hne
    apply ite_eq_right
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (hmin _ (Finsupp.mem_support_iff.mpr hb)))
  · intro _
    split <;> rfl

end Coeff

#print axioms Profile.raw_iff
#print axioms Coeff.vanish
#print axioms Coeff.cost_keep
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

