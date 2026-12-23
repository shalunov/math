module
public import JointGroupsPrimeTableExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem split_odd_form {A D : Type u} [AddCommGroup A] [AddCommGroup D] {p : ℕ} (hp : Odd p)
    (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) (hA : ∀ x : A, p • x = 0) :
    ∃ t : A →+ A →+ D, ∀ x y, t x y - t y x = c x y := by
  obtain ⟨k,hk⟩ := hp
  refine ⟨(k+1) • c,fun x y => ?_⟩
  have hxy : c y x = -c x y := by
    have hh := hc (x+y)
    simp only [map_add,AddMonoidHom.add_apply,hc,zero_add,add_zero] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hkill : p • c x y = 0 := by
    rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
    rfl
  simp only [AddMonoidHom.nsmul_apply,hxy,smul_neg,sub_neg_eq_add,← add_nsmul]
  rw [show (k+1)+(k+1) = p+1 by omega,add_nsmul,hkill,one_nsmul,zero_add]

section PrimeTableHost
variable {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) {p : ℕ} (hp : p.Prime) (ho : Odd p) (H : BitTable b)

abbrev PrimeTableSlice := PrimeSlice (E:=SmallDivisible b) p (primeTableForm p H) (primeAxes_nsmul p)

include hb hp in
theorem primeTableSlice_card : Cardinal.mk (PrimeTableSlice (p:=p) H) ≤ b :=
  primeSlice_size p (primeTableForm p H) (primeAxes_nsmul p) hb
    (cyclicSum_card_le _ hb (primeTableLeft_card hb hp.pos H))
    (cyclicSum_card_le _ hb ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType b)))
    ((@Cardinal.mk_le_aleph0 PrimeCircle.{u} primeCircle_countable).trans hb)
    (smallDivisible_card hb).le

def primeTableReceiver : PrimeTensorCode b p :=
  primeSliceCode p (primeTableForm p H) (primeAxes_nsmul p) ho (primeAxes_nsmul p)
    (primeColor_card hp.pos).le (primeTableSlice_card hb hp H)

end PrimeTableHost

theorem prime_guest_receiving_table {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (hab : a ≤ b)
    {p : ℕ} (hp : p.Prime) (ho : Odd p) (G : PrimeTensorCode a p) :
    ∃ A : BitTable a, ∀ H : BitTable b, TableReceives A H →
      G.val.receives (primeTableReceiver hb hp ho H).val := by
  let : Group G.val.verts := G.val.group
  obtain ⟨hc,he,hd⟩ := G.property
  let : CommGroup (CenterQuotient G.val.verts) := centerQuotientCommGroup hc
  have hA (x : Additive (CenterQuotient G.val.verts)) : p • x = 0 :=
    exponent_centerQuotient he x.toMul
  obtain ⟨d,hed⟩ := prime_group_fits_color hp hc he hd
  let d' := (killedBy PrimeCircle.{u} p).subtype.toMultiplicative.comp d
  have hd' : Function.Injective d' := Subtype.val_injective.comp hed
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier hc ((guest_size_of_boundedCode G.val).trans hab) d' hd'
  obtain ⟨I,hI,⟨e⟩⟩ := prime_cyclic_coordinates hp hA
  have hIa : Cardinal.mk I ≤ a :=
    hI.trans ((Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G.val.verts))).trans
      (guest_size_of_boundedCode G.val))
  let c := commutatorForm hc d'
  obtain ⟨t,ht⟩ := split_odd_form ho c (commutatorForm_alternating hc d') hA
  let F (i j : I) : PrimeColor.{u} p :=
    ⟨t (e (primeUnit p i)) (e (primeUnit p j)),mem_killedBy.mpr (by
      rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
      rfl)⟩
  refine ⟨primeAskingTable hp.pos ha hIa F,fun H h => ?_⟩
  obtain ⟨l,r,hl,hm⟩ := primeBinaryTensor_receives hp.pos ha hIa e t H F (fun _ _ => rfl) h
  have hh (x y : Additive (CenterQuotient G.val.verts)) :
      primeTableForm p H (l x) (r y) - primeTableForm p H (l y) (r x) = c x y := by
    rw [hm x y,hm y x,ht]
  obtain ⟨j,hj⟩ := pairing_lifts_matching_group hc d' s hs hsd (primeTableForm p H) l r hl hh
  obtain ⟨f,hf⟩ := embeds_in_primeSlice p (primeTableForm p H) (primeAxes_nsmul p) ho he
    (primeAxes_nsmul p) j hj
  let size := primeTableSlice_card hb hp H
  let : Group (normalGroup (PrimeTableSlice (p:=p) H) size).verts := (normalGroup _ size).group
  let iso := normalGroupIso size
  exact ⟨iso.toMonoidHom.comp f,iso.injective.comp hf⟩

#print axioms prime_guest_receiving_table
end
end IU.Root.Ch17.JointGroups
