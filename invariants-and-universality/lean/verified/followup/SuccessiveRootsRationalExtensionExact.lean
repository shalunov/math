module
public import SuccessiveRootsDivisibleExact

@[expose] public section
universe u
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
open IU.Root.Ch17.JointGroups
open InvariantsUniversality.LevelDivision InvariantsUniversality.Coordinates
noncomputable section

theorem addOrderOf_one_div (m : ℕ) (hm : 0<m) :
    addOrderOf ((((1:ℚ)/(m:ℚ)):ℚ) : RationalCircle) = m := by
  let _ : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  have e := (AddCircle.addOrderOf_coe_rat (p := (1:ℚ)) (q := (1:ℚ)/(m:ℚ)))
  simpa only [Rat.cast_id,mul_one,one_div,Rat.inv_natCast_den_of_pos hm] using e

def cyclicParam {S : Type} [AddCommGroup S] (x : S) :
    ℤ →+ AddSubgroup.zmultiples x :=
  (AddMonoidHom.mk' (fun k : ℤ => k • x) (fun a b => add_zsmul x a b)).codRestrict _ (fun k => AddSubgroup.mem_zmultiples_iff.mpr ⟨k,rfl⟩)

theorem cyclicParam_surj {S : Type} [AddCommGroup S] (x : S) : Function.Surjective (cyclicParam x) := by
  intro a
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp a.property
  exact ⟨k,Subtype.ext hk⟩

theorem cyclic_char_separates {S : Type} [AddCommGroup S]
    (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (x : S) (hx : x ≠ 0) :
    ∃ f : S →+ RationalCircle, f x ≠ 0 := by
  let m := addOrderOf x
  obtain ⟨n,hn,hnx⟩ := hS x
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero hnx) hn
  have hm1 : m ≠ 1 := by
    intro e
    exact hx (AddMonoid.addOrderOf_eq_one_iff.mp e)
  let c : RationalCircle := (((1:ℚ)/(m:ℚ)):ℚ)
  have hc : addOrderOf c = m := addOrderOf_one_div m hm
  have hcn : c ≠ 0 := fun e => hm1 (hc.symm.trans (e ▸ addOrderOf_zero))
  let f₀ : ℤ →+ RationalCircle :=
    ⟨⟨fun z => z • c,zero_smul _ _⟩,fun a b => add_zsmul c a b⟩
  let p := cyclicParam x
  have hk : p.ker ≤ f₀.ker := by
    intro k e
    have hxk : k • x = 0 := congrArg Subtype.val e
    change k • c = 0
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero,hc]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hxk
  let f₁ := (QuotientAddGroup.lift p.ker f₀ hk).comp (QuotientAddGroup.quotientKerEquivOfSurjective p
    (cyclicParam_surj x)).symm.toAddMonoidHom
  obtain ⟨f,hf⟩ := divisible_extend circle_divisible (AddSubgroup.zmultiples x).subtype
    Subtype.val_injective f₁
  refine ⟨f,?_⟩
  have h1 := hf (p 1)
  have he : ((p 1).val : S) = x := by change (1:ℤ) • x=x; simp
  change f (p 1).val = f₁ (p 1) at h1
  rw [he] at h1
  rw [h1]
  change (QuotientAddGroup.lift p.ker f₀ hk) ((QuotientAddGroup.quotientKerEquivOfSurjective p
    (cyclicParam_surj x)).symm (p 1)) ≠ 0
  have hh : (QuotientAddGroup.quotientKerEquivOfSurjective p (cyclicParam_surj x)).symm (p 1) =
      QuotientAddGroup.mk' p.ker 1 := by
    apply (QuotientAddGroup.quotientKerEquivOfSurjective p (cyclicParam_surj x)).injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [hh]
  change (1:ℤ) • c ≠ 0
  rw [one_smul]
  exact hcn

abbrev DivReceiver (S : Type) [AddCommGroup S] := (S →+ RationalCircle) → RationalCircle

def evReceiver (S : Type) [AddCommGroup S] : S →+ DivReceiver S where
  toFun x c := c x
  map_zero' := by funext c; exact c.map_zero
  map_add' x y := by funext c; exact c.map_add _ _

theorem evReceiver_inj {S : Type} [AddCommGroup S]
    (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) : Function.Injective (evReceiver S) := by
  intro x y e
  by_contra h
  obtain ⟨c,hc⟩ := cyclic_char_separates hS (x-y) (sub_ne_zero.mpr h)
  apply hc
  rw [map_sub,show c x = c y from congrFun e c,sub_self]

structure RationalExact (S V : Type) [AddCommGroup S] [AddCommGroup V] where
  E : Type
  group : AddCommGroup E
  base : letI := group; S →+ E
  onto : letI := group; E →+ V
  inject : letI := group; Function.Injective base
  surject : letI := group; Function.Surjective onto
  exactness : letI := group; onto.ker = base.range

theorem rational_extension {S A : Type} [AddCommGroup S] [AddCommGroup A]
    (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (g : torsionPart A →+ S) :
    ∃ E : RationalExact S (QEnvelope A), letI := E.group
      ∃ f : A →+ E.E, ∀ a : torsionPart A, f a.val = E.base (g a) := by
  let J := DivReceiver S
  let e := evReceiver S
  have he := evReceiver_inj hS
  have hJ : DivisibleAbelian J := product_divisible circle_divisible
  obtain ⟨f,hf⟩ := divisible_extend hJ (inclTorsion A) Subtype.val_injective (e.comp g)
  let c := QuotientAddGroup.mk' e.range
  have he₀ (s : S) : c (e s) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨s,rfl⟩
  let f₁ := QuotientAddGroup.lift (torsionPart A) (c.comp f) (fun a ha => by
    have ff : f a = e (g ⟨a,ha⟩) := hf ⟨a,ha⟩
    change c (f a) = 0
    rw [ff,he₀])
  obtain ⟨F,hF⟩ := divisible_extend (quotient_divisible e.range hJ) (rationalInclude A)
    (rationalInclude_injective A) f₁
  let K : AddSubgroup (J × QEnvelope A) :=
    ((((c.comp (AddMonoidHom.fst _ _))) - F.comp (AddMonoidHom.snd _ _))).ker
  have mem (x : J × QEnvelope A) : x ∈ K ↔ c x.1 = F x.2 := by
    change c x.1 - F x.2 = 0 ↔ _
    exact sub_eq_zero
  let I : S →+ K := ((AddMonoidHom.inl J (QEnvelope A)).comp e).codRestrict K
    (fun x => (mem _).mpr (by change c (e x) = F 0; rw [map_zero,he₀]))
  let P : K →+ QEnvelope A := (AddMonoidHom.snd _ _).comp K.subtype
  have hs : Function.Surjective P := by
    intro v
    obtain ⟨j,hj⟩ := QuotientAddGroup.mk'_surjective e.range (F v)
    exact ⟨⟨(j,v),(mem _).mpr hj⟩,rfl⟩
  have hi : Function.Injective I := fun x y h => he (congrArg (fun p : K => p.val.1) h)
  have hx : P.ker = I.range := by
    ext z
    constructor
    · intro hz
      have hz0 : z.val.2 = 0 := hz
      have hh := (mem z.val).mp z.property
      rw [hz0,map_zero] at hh
      obtain ⟨t,ht⟩ := (QuotientAddGroup.eq_zero_iff _).mp hh
      exact ⟨t,Subtype.ext (Prod.ext ht hz0.symm)⟩
    · rintro ⟨t,rfl⟩
      rfl
  let Q := (rationalInclude A).comp (QuotientAddGroup.mk' (torsionPart A))
  let mapA : A →+ K := (f.prod Q).codRestrict K (fun a => (mem _).mpr (by
    change c (f a) = F (rationalInclude A (QuotientAddGroup.mk' (torsionPart A) a))
    rw [hF]; rfl))
  refine ⟨⟨K,inferInstance,I,P,hi,hs,hx⟩, mapA,fun a => Subtype.ext (Prod.ext (hf a) ?_)⟩
  change Q a.val = 0
  change rationalInclude A (QuotientAddGroup.mk' (torsionPart A) a.val) = 0
  rw [show QuotientAddGroup.mk' (torsionPart A) a.val = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr a.property,map_zero]

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.rational_extension
