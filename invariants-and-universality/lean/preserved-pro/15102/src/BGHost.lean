import BGProfile

/-! Glue central values by their finite block supports. Each relation carries a
finitely supported vector of coefficients. Its restrictions are tested against
every compatible profile whose active labels cover the restriction. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {T : Set Law} {n : ℕ} {μ : Cardinal.{u}} {Y D : Type u} [CommGroup D]
variable (Ω : Set (Profile T n μ Y D))

def Covered (S : Finset Y) : Prop := ∃ P ∈ Ω, (S : Set Y) ⊆ P.A

def relations : Subgroup (F T μ Y × D) where
  carrier := {p | ∃ v : Coeff Y D,
    (∀ S ∈ v.support, Covered Ω S) ∧ v.cost Set.univ = p.2⁻¹ ∧
    ∀ P ∈ Ω, ∀ U ⊆ P.A, P.R (mask T μ U p.1) (v.cost U)}
  one_mem' := by
    refine ⟨0,by simp,by simp [Coeff.cost_zero],?_⟩
    intro P _ U _
    simpa only [Prod.fst_one,map_one,Coeff.cost_zero] using P.R_one
  mul_mem' := by
    rintro ⟨x,d⟩ ⟨y,e⟩ ⟨v,hv,ev,pv⟩ ⟨w,hw,ew,pw⟩
    refine ⟨v+w,?_,?_,?_⟩
    · intro S hS
      exact (Finset.mem_union.mp (Finsupp.support_add hS)).elim (hv S) (hw S)
    · rw [Coeff.cost_add,ev,ew,Prod.snd_mul,mul_inv_rev,mul_comm]
    · intro P hP U hU
      rw [Prod.fst_mul,map_mul,Coeff.cost_add]
      exact P.R_mul (pv P hP U hU) (pw P hP U hU)
  inv_mem' := by
    rintro x ⟨v,hv,ev,pv⟩
    refine ⟨-v,by rwa [Finsupp.support_neg],?_,?_⟩
    · rw [Coeff.cost_neg,ev,Prod.snd_inv]
    · intro P hP U hU
      rw [Prod.fst_inv,map_inv,Coeff.cost_neg]
      exact P.R_inv (pv P hP U hU)

instance relations_normal : (relations Ω).Normal := by
  constructor
  rintro x ⟨v,hv,ev,pv⟩ y
  refine ⟨v,hv,?_,?_⟩
  · rw [Prod.snd_mul,Prod.snd_mul,Prod.snd_inv,mul_comm y.2,mul_inv_cancel_right,ev]
  · intro P hP U hU
    rw [Prod.fst_mul,Prod.fst_mul,Prod.fst_inv,map_mul,map_mul,map_inv]
    exact P.R_conj (pv P hP U hU) _

theorem relations_mask {x : F T μ Y} {d : D} (h : (x,d) ∈ relations Ω) (A : Set Y) :
    ∃ e : D, (mask T μ A x,e) ∈ relations Ω := by
  obtain ⟨v,hv,_,pv⟩ := h
  refine ⟨((v.keep A).cost Set.univ)⁻¹,v.keep A,?_,by rw [inv_inv],?_⟩
  · intro S hS
    rw [Coeff.keep,Finsupp.support_filter] at hS
    exact hv _ (Finset.mem_filter.mp hS).1
  · intro P hP U hU
    change P.R (mask T μ U (mask T μ A x)) _
    rw [mask_mask,Coeff.cost_keep]
    exact pv P hP _ (Set.inter_subset_left.trans hU)

theorem relations_pure {S : Finset Y} {x : F T μ Y} {d : D}
    (hx : x ∈ (cuts T μ Y).brunnian S)
    (hc : Covered Ω S ∨ d = 1)
    (h : ∀ P ∈ Ω, (S : Set Y) ⊆ P.A → P.R x d) :
    (x,d⁻¹) ∈ relations Ω := by
  refine ⟨Finsupp.single S (Additive.ofMul d),?_,?_,?_⟩
  · intro U hu
    rcases hc with hc|rfl
    · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]
    · have e : Additive.ofMul (1 : D) = 0 := rfl
      simp [e] at hu
  · rw [Coeff.cost_single,ite_eq_left (Set.subset_univ _),inv_inv]
  · intro P hP U hU
    change P.R (mask T μ U x) _
    rw [mask_brunnian T μ hx,Coeff.cost_single]
    split
    · next h' => exact h P hP (h'.trans hU)
    · exact P.R_one

abbrev Host := (F T μ Y × D) ⧸ relations Ω

def proj : F T μ Y × D →* Host Ω := QuotientGroup.mk' _

def letters : F T μ Y →* Host Ω := (proj Ω).comp (MonoidHom.inl _ _)

def donor : D →* Host Ω := (proj Ω).comp (MonoidHom.inr _ _)

theorem proj_pair (x : F T μ Y) (d : D) : proj Ω (x,d) = letters Ω x * donor Ω d := by
  change _ = proj Ω (x,1) * proj Ω (1,d)
  rw [←map_mul]
  simp

theorem donor_central : (donor Ω).range ≤ Subgroup.center (Host Ω) := by
  rintro _ ⟨d,rfl⟩
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := QuotientGroup.mk'_surjective (relations Ω) z
  change proj Ω (x,y) * proj Ω (1,d) = proj Ω (1,d) * proj Ω (x,y)
  rw [←map_mul,←map_mul]
  exact congrArg (proj Ω) (Prod.ext ((mul_one x).trans (one_mul x).symm) (mul_comm y d))

instance donor_normal : (donor Ω).range.Normal := Subgroup.normal_of_le_center (donor_central Ω)

theorem donor_faithful : Function.Injective (donor Ω) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro d hd
  have h : (1,d) ∈ relations Ω := (QuotientGroup.eq_one_iff _).mp hd
  obtain ⟨v,hv,ev,pv⟩ := h
  have hz : v = 0 := by
    apply Coeff.vanish
    intro S hs
    obtain ⟨P,hP,hsub⟩ := hv _ hs
    have e := pv P hP _ hsub
    change P.R (mask T μ (S : Set Y) 1) _ at e
    rw [map_one] at e
    exact P.R_at_one e
  rw [hz,Coeff.cost_zero] at ev
  exact Subgroup.mem_bot.mpr (inv_eq_one.mp ev.symm)

theorem equal_donor {x : F T μ Y} {d : D} :
    letters Ω x = donor Ω d ↔ (x,d⁻¹) ∈ relations Ω := by
  rw [←QuotientGroup.eq_one_iff]
  change _ ↔ proj Ω (x,d⁻¹) = 1
  rw [proj_pair,map_inv,mul_inv_eq_one]

theorem host_models (hD : Models T D) : Models T (Host Ω) :=
  Models_of_surjective (Models_prod (relativelyFree_models T _) hD) (proj Ω)
    (QuotientGroup.mk'_surjective _)

theorem host_size {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hy : #Y ≤ b) (hμ : μ ≤ b)
    (hD : #D ≤ b) : #(Host Ω) ≤ b := by
  have hw : #(F T μ Y) ≤ b :=
    relativelyFree_card_le hb (slot_card_pair hb hy ((Cardinal.mk_ord_toType μ).le.trans hμ))
  exact (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective _)).trans
    (slot_card_pair hb hw hD)

#print axioms relations_mask
#print axioms relations_pure
#print axioms donor_faithful
#print axioms host_models
#print axioms host_size
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

