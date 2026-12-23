module
public import JointGroupsSmallDerivedHostExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem split_two_form {A D I : Type u} [AddCommGroup A] [AddCommGroup D]
    {a : Cardinal.{u}} (hI : Cardinal.mk I ≤ a) (e : PrimeAxis I 2 ≃+ A)
    (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) :
    ∃ t : A →+ A →+ D, ∀ x y, t x y - t y x = c x y := by
  let C := formPullback e.toAddMonoidHom e.toAddMonoidHom c
  have hC (x : PrimeAxis I 2) : C x x = 0 := hc (e x)
  let order := toOrdinalSlots hI
  obtain ⟨t,ht⟩ := split_alternating_cyclicSum order (fun _ => 2) C hC
  refine ⟨formPullback e.symm.toAddMonoidHom e.symm.toAddMonoidHom t,fun x y => ?_⟩
  have h := congrArg (fun F : PrimeAxis I 2 →+ PrimeAxis I 2 →+ D => F (e.symm x) (e.symm y)) ht
  change t (e.symm x) (e.symm y) - t (e.symm y) (e.symm x) = c (e (e.symm x)) (e (e.symm y)) at h
  change t (e.symm x) (e.symm y) - t (e.symm y) (e.symm x) = c x y
  simpa only [e.apply_symm_apply] using h

abbrev TwoTableAmbient {b : Cardinal.{u}} (H : BitTable b) :=
  PairingGroup (passiveTensor (E:=SmallDivisible b) (primeTableForm 2 H))

abbrev TwoTableFourSlice {b : Cardinal.{u}} (H : BitTable b) :=
  FourSlice (E:=SmallDivisible b) (primeTableForm 2 H) (primeAxes_nsmul 2)

theorem twoTableAmbient_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : BitTable b) :
    Cardinal.mk (TwoTableAmbient H) ≤ b :=
  twoPairing_size _ hb (cyclicSum_card_le _ hb (primeTableLeft_card hb (by decide : 0 < (2 : ℕ)) H))
    (cyclicSum_card_le _ hb ((Cardinal.mk_subtype_le H.cols).trans_eq (Cardinal.mk_ord_toType b)))
    (smallDivisible_card hb).le

theorem twoTableFourSlice_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : BitTable b) :
    Cardinal.mk (TwoTableFourSlice H) ≤ b :=
  (Cardinal.mk_subtype_le _).trans (twoTableAmbient_card hb H)

def twoTableHost {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : BitTable b) : SmallDerivedCode b :=
  ⟨normalGroup _ (twoTableAmbient_card hb H),normalGroup_smallDerived (twoTableAmbient_card hb H)
    (twoPairing_derived_card _ (primeAxes_nsmul 2))⟩

def twoTableHostFour {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (H : BitTable b) : SmallDerivedFourCode b :=
  ⟨normalGroup _ (twoTableFourSlice_card hb H),⟨normalGroup_smallDerived (twoTableFourSlice_card hb H)
    (fourSlice_derived_card _ (primeAxes_nsmul 2)),normalGroup_four (twoTableFourSlice_card hb H)
    (fourSlice_exponent _ (primeAxes_nsmul 2) (primeAxes_nsmul 2))⟩⟩

theorem smallDerived_guest_request {G : Type u} [Group G] (hG : Cardinal.mk (commutator G) ≤ 2)
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hSize : Cardinal.mk G ≤ a) :
    ∃ A : BitTable a, ∀ H : BitTable b, TableReceives A H →
      ∃ f : G →* TwoTableAmbient H, Function.Injective f := by
  let hc := classTwo_of_smallDerived hG
  let : CommGroup (CenterQuotient G) := centerQuotientCommGroup hc
  have hA (x : Additive (CenterQuotient G)) : (2 : ℕ) • x = 0 :=
    centerQuotient_two_of_smallDerived hG x.toMul
  obtain ⟨d,hd⟩ := smallDerived_fits_twoColor hG
  let d' := (killedBy PrimeCircle.{u} 2).subtype.toMultiplicative.comp d
  have hd' : Function.Injective d' := Subtype.val_injective.comp hd
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier hc (hSize.trans hab) d' hd'
  obtain ⟨I,hI,⟨e⟩⟩ := prime_cyclic_coordinates (by decide : Nat.Prime 2) hA
  have hIa : Cardinal.mk I ≤ a := hI.trans ((Cardinal.mk_le_of_surjective
    (QuotientGroup.mk'_surjective (Subgroup.center G))).trans hSize)
  let c := commutatorForm hc d'
  obtain ⟨t,ht⟩ := split_two_form hIa e c (commutatorForm_alternating hc d')
  let F (i j : I) : PrimeColor.{u} 2 :=
    ⟨t (e (primeUnit 2 i)) (e (primeUnit 2 j)),mem_killedBy.mpr (by
      rw [← AddMonoidHom.nsmul_apply,← map_nsmul,hA,map_zero]
      rfl)⟩
  refine ⟨primeAskingTable (by decide : 0 < (2 : ℕ)) ha hIa F,fun H h => ?_⟩
  obtain ⟨l,r,hl,hm⟩ := primeBinaryTensor_receives (by decide) ha hIa e t H F (fun _ _ => rfl) h
  have hh (x y : Additive (CenterQuotient G)) :
      primeTableForm 2 H (l x) (r y) - primeTableForm 2 H (l y) (r x) = c x y := by
    rw [hm x y,hm y x,ht]
  exact pairing_lifts_matching_group hc d' s hs hsd (primeTableForm 2 H) l r hl hh

theorem smallDerived_guest_to_table {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b)
    (hab : a ≤ b) (G : SmallDerivedCode a) :
    ∃ A : BitTable a, ∀ H : BitTable b, TableReceives A H → G.val.receives (twoTableHost hb H).val := by
  let : Group G.val.verts := G.val.group
  obtain ⟨A,hA⟩ := smallDerived_guest_request G.property ha hab (guest_size_of_boundedCode G.val)
  refine ⟨A,fun H h => ?_⟩
  obtain ⟨f,hf⟩ := hA H h
  let size := twoTableAmbient_card hb H
  let : Group (normalGroup (TwoTableAmbient H) size).verts := (normalGroup _ size).group
  let e := normalGroupIso size
  exact ⟨e.toMonoidHom.comp f,e.injective.comp hf⟩

theorem smallFour_guest_to_table {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b)
    (hab : a ≤ b) (G : SmallDerivedFourCode a) :
    ∃ A : BitTable a, ∀ H : BitTable b, TableReceives A H → G.val.receives (twoTableHostFour hb H).val := by
  let : Group G.val.verts := G.val.group
  obtain ⟨A,hA⟩ := smallDerived_guest_request G.property.1 ha hab (guest_size_of_boundedCode G.val)
  refine ⟨A,fun H h => ?_⟩
  obtain ⟨f,hf⟩ := hA H h
  have hF (x : G.val.verts) : f x ∈ TwoTableFourSlice H :=
    (fourSlice_iff _ (primeAxes_nsmul 2) (primeAxes_nsmul 2) (f x)).mpr
      (by rw [← map_pow,(show ExponentDivides 4 G.val.verts from G.property.2) x,map_one])
  let g := f.codRestrict (TwoTableFourSlice H) hF
  have hg : Function.Injective g := fun _ _ h' => hf (congrArg Subtype.val h')
  let size := twoTableFourSlice_card hb H
  let : Group (normalGroup (TwoTableFourSlice H) size).verts := (normalGroup _ size).group
  let e := normalGroupIso size
  exact ⟨e.toMonoidHom.comp g,e.injective.comp hg⟩

#print axioms smallDerived_guest_to_table
#print axioms smallFour_guest_to_table
end
end IU.Root.Ch17.JointGroups
