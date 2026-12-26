import IU1077Exponent

set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Presentation
noncomputable section
open Function Subgroup Integral

variable {J : Type} [Group J] [Group.IsPerfect J] (p : F₂ →* J)

omit [Group.IsPerfect J] in
theorem proj_onto (hp : Surjective p) : Surjective (proj p) := by
  intro j
  obtain ⟨w,rfl⟩ := hp j
  exact ⟨q p w,rfl⟩

/-- A lift in the other direction, using exactly the two original free generators. -/
theorem lift_back : ∃ f : E p →* Cover.U J, (Cover.π J).comp f = proj p := by
  let h : F₂ →* Cover.U J := FreeGroup.lift fun i =>
    surjInv (Cover.onto (J := J)) (p (FreeGroup.of i))
  have he : (Cover.π J).comp h = p := by
    apply FreeGroup.ext_hom
    intro i
    unfold h
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    exact surjInv_eq (Cover.onto (J := J)) _
  have hc : C p ≤ h.ker := by
    apply commutator_le.mpr
    intro a _ b hb
    have hbk : h b ∈ (Cover.π J).ker := MonoidHom.mem_ker.mpr
      ((DFunLike.congr_fun he b).trans (MonoidHom.mem_ker.mp hb))
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (Cover.central hbk) _
  refine ⟨QuotientGroup.lift _ h hc,MonoidHom.ext fun z => ?_⟩
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (C p) z
  exact DFunLike.congr_fun he w

/-- The identity over the base is forced on the derived group of any central extension. -/
theorem on_derived {A B : Type} [Group A] [Group B] (r : A →* B)
    (hc : r.ker ≤ center A) (h : A →* A) (he : r.comp h = r) :
    ∀ a ∈ _root_.commutator A, h a = a := by
  have hl : _root_.commutator A ≤ h.eqLocus (MonoidHom.id A) := by
    apply commutator_le.mpr
    intro a _ b _
    change h ⁅a,b⁆ = ⁅a,b⁆
    rw [map_commutatorElement]
    exact same_bracket r hc (DFunLike.congr_fun he a) (DFunLike.congr_fun he b)
  exact fun _ ha => hl ha

/-- Comparison of the two-generator Hopf kernel with the original
canonical multiplier based on the free group on all elements. -/
theorem compare (hp : Surjective p) :
    Nonempty (Cover.Multiplier J ≃* (restricted p).ker) := by
  obtain ⟨g,hg,_⟩ := Cover.universal _ (proj_onto p hp) (central p)
  obtain ⟨f,hf⟩ := lift_back p
  have fg : f.comp g = MonoidHom.id _ := by
    apply (Cover.universal (Cover.π J) Cover.onto Cover.central).unique
    · rw [← MonoidHom.comp_assoc,hf,hg]
    rfl
  have gf := on_derived _ (central p) (g.comp f) (by rw [← MonoidHom.comp_assoc,hg,hf])
  have hd (u : Cover.U J) : exponent p (g u) = 1 := by
    have hle : _root_.commutator (Cover.U J) ≤ ((exponent p).comp g).ker := by
      apply commutator_le.mpr
      intro a _ b _
      rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _
    have : Group.IsPerfect (Cover.U J) := Cover.perfect
    exact MonoidHom.mem_ker.mp (hle (Group.IsPerfect.mem_commutator (g := u)))
  let k : (Cover.π J).ker →* R p :=
    (g.comp (Cover.π J).ker.subtype).codRestrict _ (fun u => MonoidHom.mem_ker.mpr
      ((DFunLike.congr_fun hg u.val).trans (MonoidHom.mem_ker.mp u.property)))
  let m : (Cover.π J).ker →* (restricted p).ker :=
    k.codRestrict _ (fun u => MonoidHom.mem_ker.mpr (hd u.val))
  have hm : Bijective m := by
    constructor
    · intro a b he
      have eq : g a.val = g b.val := congrArg (fun v : (restricted p).ker => v.val.val) he
      exact Subtype.ext ((DFunLike.congr_fun fg a.val).symm.trans
        ((congrArg f eq).trans (DFunLike.congr_fun fg b.val)))
    intro a
    have ha : a.val.val ∈ _root_.commutator (E p) := by
      rw [← exp_ker]
      exact MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp a.property)
    have hk : f a.val.val ∈ (Cover.π J).ker := MonoidHom.mem_ker.mpr
      ((DFunLike.congr_fun hf _).trans (MonoidHom.mem_ker.mp a.val.property))
    exact ⟨⟨_,hk⟩,Subtype.ext (Subtype.ext (gf _ ha))⟩
  exact ⟨(Cover.hopf J).trans (MulEquiv.ofBijective m hm)⟩

theorem relation_to_multiplier (hp : Surjective p) (e : R p ≃* FreeCentre) :
    Nonempty (Cover.Multiplier J ≃* FreeCentre) := by
  let f := (restricted p).comp e.symm.toMonoidHom
  have hf : Surjective f := (restricted_onto p hp).comp e.symm.surjective
  have he : (restricted p).ker.map e.toMonoidHom = f.ker := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      rw [MonoidHom.mem_ker]
      change restricted p (e.symm (e a)) = 1
      rw [e.symm_apply_apply]
      exact MonoidHom.mem_ker.mp ha
    intro hz
    exact ⟨e.symm z,MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hz),e.apply_symm_apply z⟩
  obtain ⟨u⟩ := compare p hp
  exact ⟨((u.trans ((restricted p).ker.equivMapOfInjective e.toMonoidHom e.injective)).trans
    (MulEquiv.subgroupCongr he)).trans (kernel_equiv f hf)⟩

end
end IU1077.Presentation
