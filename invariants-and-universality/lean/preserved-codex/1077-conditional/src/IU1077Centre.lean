import IU1077Primes

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077
noncomputable section
open Function Subgroup

variable {U J D : Type} [Group U] [Group J] [Group D]

def NoFiniteNormal (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → Finite N → N = ⊥

theorem simple_noFiniteNormal [Infinite J] [IsSimpleGroup J] : NoFiniteNormal J := by
  intro N hn hf
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h|h
  · exact h
  · subst N
    have : Finite J := Finite.of_surjective (⊤ : Subgroup J).subtype
      (fun x => ⟨⟨x,trivial⟩,rfl⟩)
    exact (not_finite J).elim

theorem finite_normal_ker (π : U →* J) (hπ : Surjective π) (h : NoFiniteNormal J)
    (N : Subgroup U) (hn : N.Normal) (hf : Finite N) : N ≤ π.ker := by
  have hf' : Finite (N.map π) :=
    ((Set.finite_coe_iff.mp hf).image π).to_subtype
  have he := h (N.map π) (hn.map π hπ) hf'
  exact fun x hx => MonoidHom.mem_ker.mpr
    ((N.map π).eq_bot_iff_forall.mp he _ (mem_map.mpr ⟨x,hx,rfl⟩))

theorem prod_noFiniteNormal (hU : NoFiniteNormal U) (hD : NoFiniteNormal D) :
    NoFiniteNormal (U × D) := by
  intro N hn hf
  have a := finite_normal_ker (MonoidHom.fst U D) (fun x => ⟨(x,1),rfl⟩) hU N hn hf
  have b := finite_normal_ker (MonoidHom.snd U D) (fun x => ⟨(1,x),rfl⟩) hD N hn hf
  exact N.eq_bot_iff_forall.mpr fun x hx =>
    Prod.ext (MonoidHom.mem_ker.mp (a hx)) (MonoidHom.mem_ker.mp (b hx))

section Family

variable (e : center U ≃* FreeCentre) (P : Pr)

/-- A quotient of the free abelian centre. -/
def scalar : center U →* CentreLaw P :=
  (exists_present P).choose.comp e.toMonoidHom

theorem scalar_onto : Surjective (scalar e P) :=
  (exists_present P).choose_spec.comp e.surjective

def cut : Subgroup U := (scalar e P).ker.map (center U).subtype

theorem cut_le : cut e P ≤ center U := map_subtype_le _

instance cut_normal : (cut e P).Normal := normal_of_le_center (cut_le e P)

abbrev Layer := U ⧸ cut e P

def projection (π : U →* J) (hker : π.ker = center U) : Layer e P →* J :=
  QuotientGroup.lift (cut e P) π (hker.symm ▸ cut_le e P)

theorem projection_onto (π : U →* J) (hker : π.ker = center U) (hπ : Surjective π) :
    Surjective (projection e P π hker) := by
  intro j
  obtain ⟨u,rfl⟩ := hπ j
  exact ⟨QuotientGroup.mk' _ u,rfl⟩

def cMap : center U →* center (Layer e P) :=
  ((QuotientGroup.mk' (cut e P)).comp (center U).subtype).codRestrict _
    (fun z => map_center_le_center (QuotientGroup.mk'_surjective (cut e P))
      (mem_map.mpr ⟨z,z.property,rfl⟩))

theorem cMap_ker : (cMap e P).ker = (scalar e P).ker := by
  apply Subgroup.ext
  intro z
  have hb : z.val ∈ cut e P ↔ z ∈ (scalar e P).ker := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact (Subtype.ext he : x = z) ▸ hx
    exact fun hz => ⟨z,hz,rfl⟩
  rw [MonoidHom.mem_ker, ← Subtype.val_inj]
  exact (QuotientGroup.eq_one_iff z.val).trans hb

theorem kernel_central (π : U →* J) (hker : π.ker = center U) :
    (projection e P π hker).ker ≤ center (Layer e P) := by
  intro y hy
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (cut e P) y
  have hu : u ∈ π.ker := MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hy)
  rw [hker] at hu
  exact (cMap e P ⟨u,hu⟩).property

variable (π : U →* J) (hker : π.ker = center U) (hπ : Surjective π) (hc : center J = ⊥)

include hπ hker hc in
theorem cMap_onto : Surjective (cMap e P) := by
  intro y
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (cut e P) y.val
  have hx : π u ∈ center J := by
    apply map_center_le_center (projection_onto e P π hker hπ)
    refine mem_map.mpr ⟨y.val,y.property,?_⟩
    rw [← hu]
    rfl
  rw [hc, mem_bot] at hx
  have hz : u ∈ center U := by rw [← hker]; exact MonoidHom.mem_ker.mpr hx
  exact ⟨⟨u,hz⟩,Subtype.ext hu⟩

def centerIso (π : U →* J) (hker : π.ker = center U) (hπ : Surjective π)
    (hc : center J = ⊥) : center (Layer e P) ≃* CentreLaw P :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (cMap_onto e P π hker hπ hc)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (cMap_ker e P)).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ (scalar_onto e P)))

include hπ hker hc in
theorem layer_noFiniteNormal (hj : NoFiniteNormal J) : NoFiniteNormal (Layer e P) := by
  intro N hn hf
  have hsub := (finite_normal_ker _ (projection_onto e P π hker hπ) hj N hn hf).trans
    (kernel_central e P π hker)
  let := Fintype.ofFinite N
  apply N.eq_bot_iff_forall.mpr
  intro x hx
  let z : center (Layer e P) := ⟨x,hsub hx⟩
  let φ := centerIso e P π hker hπ hc
  have hz : z ^ Fintype.card N = 1 := by
    apply Subtype.ext
    exact congrArg (Subtype.val : N → Layer e P) (pow_card_eq_one (x := (⟨x,hx⟩ : N)))
  have he := power_trivial (φ z) (Fintype.card_pos.ne')
    (by rw [← map_pow,hz,map_one])
  exact congrArg Subtype.val (φ.injective (he.trans (map_one φ).symm))

abbrev L (D : Type) := Layer e P × D

def quotientMove (D : Type) [Group D] : U × D →* L e P D :=
  (QuotientGroup.mk' (cut e P)).prodMap (MonoidHom.id D)

theorem quotientMove_onto : Surjective (quotientMove e P D) := by
  rintro ⟨x,d⟩
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (cut e P) x
  exact ⟨(u,d),rfl⟩

def fullCenter (π : U →* J) (hker : π.ker = center U) (hπ : Surjective π)
    (hc : center J = ⊥) (hd : center D = ⊥) : center (L e P D) ≃* CentreLaw P :=
  let e₁ := MulEquiv.subgroupCongr
    (show center (Layer e P × D) = (center (Layer e P)).prod (⊥ : Subgroup D) by
      rw [Subgroup.center_prod, hd])
  (e₁.trans ((center (Layer e P)).prodEquiv ⊥)).trans
    (MulEquiv.prodUnique.trans (centerIso e P π hker hπ hc))

include hπ hker hc in
theorem separate (hd : center D = ⊥) (Q : Pr) (f : Nonempty (L e P D ≃* L e Q D)) :
    P = Q := by
  obtain ⟨g⟩ := f
  exact prime_rigidity (((fullCenter e P π hker hπ hc hd).symm.trans
    (Subgroup.centerCongr g)).trans (fullCenter e Q π hker hπ hc hd))

end Family
end
end IU1077
