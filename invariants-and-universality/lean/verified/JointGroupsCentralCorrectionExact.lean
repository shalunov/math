module
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section
open scoped commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def CanRetractAbelian (C : Type u) [CommGroup C] : Prop :=
  ∀ (B : Type u) [CommGroup B] (e : C →* B), Function.Injective e →
    ∃ f : B →* C, ∀ x, f (e x) = x

theorem lift_by_central_correction
    {G H C W : Type u} [Group G] [Group H] [CommGroup C] [Group W]
    (s : Subgroup.center G →* C) (hs : Function.Injective s)
    (i : C →* H) (hi : Function.Injective i) (hic : i.range ≤ Subgroup.center H)
    (p : H →* W) (hp : Function.Surjective p) (hker : p.ker = i.range)
    (j : G →* W) (hj : j.ker = Subgroup.center G)
    (compat : ∀ g₁ g₂ h₁ h₂, j g₁ = p h₁ → j g₂ = p h₂ →
      ∃ z : Subgroup.center G, (z : G) = ⁅g₁,g₂⁆ ∧ i (s z) = ⁅h₁,h₂⁆)
    (hC : CanRetractAbelian C) :
    ∃ f : G →* H, Function.Injective f ∧ (∀ g, p (f g) = j g) ∧
      ∀ z : Subgroup.center G, f z = i (s z) := by
  let F : Subgroup (G × H) :=
    MonoidHom.eqLocus (j.comp (MonoidHom.fst G H)) (p.comp (MonoidHom.snd G H))
  let p₁ : F →* G := (MonoidHom.fst G H).comp F.subtype
  let p₂ : F →* H := (MonoidHom.snd G H).comp F.subtype
  have hF (x : F) : j (p₁ x) = p (p₂ x) := x.property
  have hp₁ : Function.Surjective p₁ := fun g => by
    obtain ⟨h,hh⟩ := hp (j g)
    exact ⟨⟨(g,h),hh.symm⟩,rfl⟩
  have hiK (c : C) : p (i c) = 1 :=
    MonoidHom.mem_ker.mp (hker.symm ▸ (show i c ∈ i.range from ⟨c,rfl⟩))
  have hzK (z : Subgroup.center G) : j z = 1 :=
    MonoidHom.mem_ker.mp (hj.symm ▸ z.property)
  let k : C →* F := ((1 : C →* G).prod i).codRestrict F (fun c => by
    change j 1 = p (i c)
    rw [map_one,hiK])
  have hk₁ (c : C) : p₁ (k c) = 1 := rfl
  have hk₂ (c : C) : p₂ (k c) = i c := rfl
  let u : Subgroup.center G →* F :=
    ((Subgroup.center G).subtype.prod (i.comp s)).codRestrict F (fun z => by
      change j z = p (i (s z))
      rw [hzK,hiK])
  have hu₁ (z : Subgroup.center G) : p₁ (u z) = z := rfl
  have hu₂ (z : Subgroup.center G) : p₂ (u z) = i (s z) := rfl
  have hparts {x y : F} (e₁ : p₁ x = p₁ y) (e₂ : p₂ x = p₂ y) : x = y :=
    Subtype.ext (Prod.ext e₁ e₂)
  have hcom : commutator F ≤ u.range := Subgroup.commutator_le.mpr (by
    intro x _ y _
    obtain ⟨z,hz₁,hz₂⟩ := compat (p₁ x) (p₁ y) (p₂ x) (p₂ y) (hF x) (hF y)
    exact ⟨z,hparts ((hu₁ z).trans (hz₁.trans (map_commutatorElement p₁ x y).symm))
      ((hu₂ z).trans (hz₂.trans (map_commutatorElement p₂ x y).symm))⟩)
  let : u.range.Normal := Subgroup.Normal.of_commutator_le F hcom
  let q : F →* F ⧸ u.range := QuotientGroup.mk' u.range
  let : CommGroup (F ⧸ u.range) :=
    { (inferInstance : Group (F ⧸ u.range)) with
      mul_comm := by
        intro a b
        obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective u.range a
        obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective u.range b
        apply commutatorElement_eq_one_iff_mul_comm.mp
        rw [← map_commutatorElement q]
        exact (QuotientGroup.eq_one_iff _).mpr
          (hcom (Subgroup.commutator_mem_commutator (by trivial) (by trivial))) }
  have hki : Function.Injective (q.comp k) := (injective_iff_map_eq_one _).mpr (by
    intro c hc
    obtain ⟨z,hz⟩ := (QuotientGroup.eq_one_iff (k c)).mp hc
    have hz₀ : z = 1 := Subtype.ext ((hu₁ z).symm.trans ((congrArg p₁ hz).trans (hk₁ c)))
    apply hi
    rw [map_one,← hk₂]
    rw [← hz,hz₀,map_one,map_one])
  obtain ⟨v,hv⟩ := hC _ (q.comp k) hki
  let r := v.comp q
  have hrk (c : C) : r (k c) = c := hv c
  have hru (z : Subgroup.center G) : r (u z) = 1 := by
    change v (q (u z)) = 1
    rw [show q (u z) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩,map_one]
  have hc (c : C) (x : H) : Commute (i c) x := by
    exact (Subgroup.mem_center_iff.mp (hic ⟨c,rfl⟩) x).symm
  let corr : F →* H := {
    toFun := fun x => p₂ x * (i (r x))⁻¹
    map_one' := by simp
    map_mul' := fun x y => by
      simp only [map_mul,mul_inv_rev]
      calc
        p₂ x * p₂ y * ((i (r y))⁻¹ * (i (r x))⁻¹)
            = p₂ x * p₂ y * ((i (r x))⁻¹ * (i (r y))⁻¹) := by
                rw [(hc (r x) (i (r y))).inv_left.inv_right.eq]
        _ = (p₂ x * (i (r x))⁻¹) * (p₂ y * (i (r y))⁻¹) := by
                simp only [mul_assoc]
                rw [← mul_assoc (p₂ y), (hc (r x) (p₂ y)).inv_left.symm.eq, mul_assoc] }
  have hcorrK : p₁.ker ≤ corr.ker := by
    intro x hx
    have hx₁ := MonoidHom.mem_ker.mp hx
    have hx₂ : p₂ x ∈ p.ker := MonoidHom.mem_ker.mpr ((hF x).symm.trans (by rw [hx₁,map_one]))
    obtain ⟨c,hcx⟩ := hker ▸ hx₂
    have he : k c = x := hparts ((hk₁ c).trans hx₁.symm) ((hk₂ c).trans hcx)
    exact MonoidHom.mem_ker.mpr (by
      rw [← he]
      change p₂ (k c) * (i (r (k c)))⁻¹ = 1
      rw [hk₂,hrk,mul_inv_cancel])
  let e := QuotientGroup.liftEquiv p₁.ker hp₁ rfl
  let f := (QuotientGroup.lift p₁.ker corr hcorrK).comp e.symm.toMonoidHom
  have hf (x : F) : f (p₁ x) = corr x := by
    change QuotientGroup.lift p₁.ker corr hcorrK (e.symm (p₁ x)) = corr x
    rw [show p₁ x = e (x : F ⧸ p₁.ker) from rfl,e.symm_apply_apply,QuotientGroup.lift_mk]
  have hover (g : G) : p (f g) = j g := by
    obtain ⟨x,rfl⟩ := hp₁ g
    rw [hf]
    change p (p₂ x * (i (r x))⁻¹) = j (p₁ x)
    rw [map_mul,map_inv,hiK,inv_one,mul_one,hF]
  have hcenter (z : Subgroup.center G) : f z = i (s z) := by
    rw [← hu₁ z,hf]
    change p₂ (u z) * (i (r (u z)))⁻¹ = i (s z)
    rw [hu₂,hru,map_one,inv_one,mul_one]
  refine ⟨f,(injective_iff_map_eq_one f).mpr ?_,hover,hcenter⟩
  intro g hg
  have hgz : g ∈ Subgroup.center G := hj ▸
    (MonoidHom.mem_ker.mpr (show j g = 1 by rw [← hover,hg,map_one]))
  let z : Subgroup.center G := ⟨g,hgz⟩
  have hz : z = 1 := hs (hi (by
    rw [← hcenter z,show (z : G) = g from rfl,hg,map_one,map_one]))
  exact congrArg Subtype.val hz

#print axioms lift_by_central_correction
end
end IU.Root.Ch17.JointGroups
