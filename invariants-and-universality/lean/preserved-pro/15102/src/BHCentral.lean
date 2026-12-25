import BHNormalize

/-!
A central extension written in normalized base coordinates and a
donor coordinate. Product and inverse graphs are read by testing the
central values of the corresponding errors of representatives.
-/
namespace Blocks

open InvariantsUniversality.LevelDivision

theorem measurable_of_borel_graph {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (f : X → Y)
    (hs : MeasurableSet {p : X × Y | f p.1 = p.2}) : Measurable f := by
  let S := {p : X × Y | f p.1 = p.2}
  let _ : StandardBorelSpace S := hs.standardBorel
  let a := fun p : S => p.val.1
  have ma : Measurable a := measurable_subtype_coe.fst
  have ia : Function.Injective a := by
    intro p q h
    exact Subtype.ext (Prod.ext h (p.property.symm.trans ((congrArg f h).trans q.property)))
  let b := fun x : X => (⟨(x,f x),rfl⟩ : S)
  have mb : Measurable b := (ma.measurableEmbedding ia).measurable_comp_iff.mp
    (show Measurable (a ∘ b) from measurable_id)
  exact mb.subtype_coe.snd

variable {H D Q : Type} [Group H] [CommGroup D] [Group Q]

theorem central_coordinates (π : H →* Q) (δ : D →* H)
    (inj : Function.Injective δ) (ker : π.ker = δ.range)
    (r : Names.RawName → H) (c : Names.Cover Q) (eq : ∀ x, π (r x) = Names.read c x)
    (onto : ∀ x, ∃ m v j, c m v j = x) (inter : Names.Inter c) (rec : Names.Recode c) :
    Function.Bijective (fun p : Names.canonical c × D => r p.1.val * δ p.2) := by
  have bij := Names.read_bijective c onto inter rec
  have vanish (d : D) : π (δ d) = 1 := MonoidHom.mem_ker.mp
    (by rw [ker]; exact ⟨d,rfl⟩)
  constructor
  · rintro ⟨x,d⟩ ⟨y,e⟩ h
    change r x.val * δ d = r y.val * δ e at h
    have he := congrArg π h
    simp only [map_mul,eq,vanish,mul_one] at he
    have hxy : x = y := bij.1 he
    subst y
    exact Prod.ext rfl (inj (mul_left_cancel h))
  · intro x
    obtain ⟨v,hv⟩ := bij.2 (π x)
    have h : (r v.val)⁻¹ * x ∈ δ.range := by
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,eq]
      exact (congrArg (fun z : Q => z⁻¹ * π x) hv).trans (inv_mul_cancel _)
    obtain ⟨d,hd⟩ := h
    exact ⟨(v,d),by change r v.val * δ d = x; rw [hd,mul_inv_cancel_left]⟩

theorem central_coordinate_eq (δ : D →* H) (central : δ.range ≤ Subgroup.center H)
    (x y : H) (d e : D) :
    x * δ d = y * δ e ↔ x * y⁻¹ = δ (e * d⁻¹) := by
  have comm := Subgroup.mem_center_iff.mp (central (show δ (e * d⁻¹) ∈ δ.range from ⟨_,rfl⟩)) y
  rw [mul_inv_eq_iff_eq_mul, ← comm,map_mul,map_inv,← mul_assoc,eq_mul_inv_iff_mul_eq]

theorem central_borel [MeasurableSpace D] [StandardBorelSpace D]
    (mulD : Measurable (fun p : D × D => p.1 * p.2))
    (invD : Measurable (fun x : D => x⁻¹))
    (π : H →* Q) (δ : D →* H) (inj : Function.Injective δ)
    (central : δ.range ≤ Subgroup.center H) (ker : π.ker = δ.range)
    (r : Names.RawName → H) (c : Names.Cover Q) (eq : ∀ x, π (r x) = Names.read c x)
    (onto : ∀ x, ∃ m v j, c m v j = x) (test : Names.Test c) (inter : Names.Inter c)
    (rec : Names.Recode c)
    (mulTest : MeasurableSet {p : (Names.RawName × Names.RawName) × Names.RawName × D |
      r p.1.1 * r p.1.2 * (r p.2.1)⁻¹ = δ p.2.2})
    (invTest : MeasurableSet {p : Names.RawName × Names.RawName × D |
      (r p.1)⁻¹ * (r p.2.1)⁻¹ = δ p.2.2}) :
    ∃ _ : MeasurableSpace H, StandardBorelSpace H ∧
      Measurable (fun p : H × H => p.1 * p.2) ∧ Measurable (fun x : H => x⁻¹) := by
  let U := Names.canonical c
  let _ : StandardBorelSpace U := (Names.canonical_meas c test).standardBorel
  let e : U × D ≃ H :=
    Equiv.ofBijective _ (central_coordinates π δ inj ker r c eq onto inter rec)
  let _ : MeasurableSpace H := MeasurableSpace.comap e.symm inferInstance
  let std : StandardBorelSpace H := measuredModelOfEquiv e.symm
  let u := fun x : H => (e.symm x).1.val
  let d := fun x : H => (e.symm x).2
  have mu : Measurable u := (comap_measurable e.symm).fst.subtype_coe
  have md : Measurable d := (comap_measurable e.symm).snd
  have read (x : H) : r (u x) * δ (d x) = x := e.apply_symm_apply x
  have comm (a : D) (x : H) : x * δ a = δ a * x :=
    Subgroup.mem_center_iff.mp (central (show δ a ∈ δ.range from ⟨_,rfl⟩)) x
  refine ⟨inferInstance,std,measurable_of_borel_graph _ ?_,measurable_of_borel_graph _ ?_⟩
  · let f := fun p : (H × H) × H =>
      ((u p.1.1,u p.1.2), u p.2, d p.2 * (d p.1.1 * d p.1.2)⁻¹)
    have mf : Measurable f := ((mu.comp measurable_fst.fst).prodMk
      (mu.comp measurable_fst.snd)).prodMk ((mu.comp measurable_snd).prodMk
        (mulD.comp ((md.comp measurable_snd).prodMk (invD.comp (mulD.comp
          ((md.comp measurable_fst.fst).prodMk (md.comp measurable_fst.snd)))))))
    convert mf mulTest using 1
    ext p
    change p.1.1 * p.1.2 = p.2 ↔
      r (u p.1.1) * r (u p.1.2) * (r (u p.2))⁻¹ =
        δ (d p.2 * (d p.1.1 * d p.1.2)⁻¹)
    rw [← central_coordinate_eq δ central, read, map_mul, mul_assoc,
      ← mul_assoc (r (u p.1.2)),comm (d p.1.1),mul_assoc (δ (d p.1.1)),
      read, ← mul_assoc,read]
  · let f := fun p : H × H => (u p.1,u p.2,d p.2 * ((d p.1)⁻¹)⁻¹)
    have mf : Measurable f := (mu.comp measurable_fst).prodMk
      ((mu.comp measurable_snd).prodMk (mulD.comp ((md.comp measurable_snd).prodMk
        (invD.comp (invD.comp (md.comp measurable_fst))))))
    convert mf invTest using 1
    ext p
    change (p.1)⁻¹ = p.2 ↔
      (r (u p.1))⁻¹ * (r (u p.2))⁻¹ = δ (d p.2 * ((d p.1)⁻¹)⁻¹)
    rw [← central_coordinate_eq δ central,read,map_inv,← mul_inv_rev,← comm,read]

end Blocks
