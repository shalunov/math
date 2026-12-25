import BGLegal

/-! Every profile in a coherent family embeds in its host. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {T : Set Law} {n : ℕ} {μ : Cardinal.{u}} {Y D : Type u} [CommGroup D]
variable (Ω : Set (Profile T n μ Y D))
variable (P : Profile T n μ Y D)

def includeMark : F T μ Y →* Host Ω := (letters Ω).comp (mask T μ P.A)

def matched : Subgroup (F T μ Y) where
  carrier := {x | ∃ c : P.C, P.mark x = c.val ∧ includeMark Ω P x = donor Ω (P.η c)}
  one_mem' := ⟨1,map_one _,by rw [map_one,map_one,map_one]⟩
  mul_mem' := by
    rintro x y ⟨c,hc,hc'⟩ ⟨d,hd,hd'⟩
    exact ⟨c*d,by rw [map_mul,hc,hd]; rfl,by rw [map_mul,hc',hd',map_mul,map_mul]⟩
  inv_mem' := by
    rintro x ⟨c,hc,hc'⟩
    exact ⟨c⁻¹,by rw [map_inv,hc]; rfl,by rw [map_inv,hc',map_inv,map_inv]⟩

theorem match_all (hΩ : Coherent Ω) (hc : centralLayer (F T μ Y) (n+1) = ⊥)
    (hP : P ∈ Ω) : P.C.comap P.mark ≤ matched Ω P := by
  refine (local_generation T μ hc _ P.invariant).trans ?_
  rw [Subgroup.closure_le]
  rintro x ⟨S,hpos,hsize,hx,hbr⟩
  by_cases hsub : (S : Set Y) ⊆ P.A
  · let c : P.C := ⟨_,hx⟩
    refine ⟨c,rfl,?_⟩
    rw [includeMark,MonoidHom.comp_apply,mask_brunnian T μ hbr,ite_eq_left hsub]
    exact (equal_donor Ω).mpr (relations_pure Ω hbr (.inl ⟨P,hP,hsub⟩)
      (hΩ S hpos hsize x hbr _ P hP hsub ⟨c,rfl,rfl⟩))
  · have hkill : mask T μ P.A x = 1 := by rw [mask_brunnian T μ hbr,ite_eq_right hsub]
    exact ⟨1,by rw [←P.fixed x,hkill,map_one]; rfl,
      by rw [includeMark,MonoidHom.comp_apply,hkill,map_one,map_one,map_one]⟩

theorem exact_kernel (hΩ : Coherent Ω) (hc : centralLayer (F T μ Y) (n+1) = ⊥)
    (hP : P ∈ Ω) : P.mark.ker = (includeMark Ω P).ker := by
  have hm := match_all Ω P hΩ hc hP
  apply le_antisymm
  · intro x hx
    have h : P.mark x = 1 := hx
    obtain ⟨c,hc,he⟩ := hm (show x ∈ P.C.comap P.mark from
      Subgroup.mem_comap.mpr (h.symm ▸ P.C.one_mem))
    have h1 : c = 1 := Subtype.ext (hc.symm.trans h)
    change includeMark Ω P x = 1
    rw [he,h1,map_one,map_one]
  · intro x hx
    have h : (mask T μ P.A x,1) ∈ relations Ω := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨v,_,_,hv⟩ := h
    have hr : P.R (mask T μ P.A (mask T μ P.A x)) (v.cost P.A) := hv P hP _ (Set.Subset.refl _)
    obtain ⟨d,hd,_⟩ := hr
    rw [P.fixed,P.fixed] at hd
    obtain ⟨c,hc,he⟩ := hm (show x ∈ P.C.comap P.mark from
      Subgroup.mem_comap.mpr (hd.symm ▸ d.property))
    have h1 : c = 1 := by
      apply P.faithful
      apply donor_faithful Ω
      rw [←he,map_one,map_one]
      exact hx
    change P.mark x = 1
    rw [hc,h1]
    rfl

theorem guest_embeds (hΩ : Coherent Ω) (hc : centralLayer (F T μ Y) (n+1) = ⊥)
    (hP : P ∈ Ω) : ∃ f : P.G →* Host Ω, Function.Injective f := by
  have hk := exact_kernel Ω P hΩ hc hP
  obtain ⟨f,hf⟩ := through P.mark P.onto (includeMark Ω P) hk.le
  refine ⟨f,(MonoidHom.ker_eq_bot_iff _).mp (le_bot_iff.mp ?_)⟩
  intro y hy
  obtain ⟨x,rfl⟩ := P.onto y
  change f (P.mark x) = 1 at hy
  rw [hf] at hy
  exact Subgroup.mem_bot.mpr (hk.ge hy)

#print axioms match_all
#print axioms exact_kernel
#print axioms guest_embeds
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

