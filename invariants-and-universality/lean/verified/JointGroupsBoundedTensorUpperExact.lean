module
public import JointGroupsBoundedPairingExact

@[expose] public section
open scoped Cardinal DirectSum commutatorElement Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section Host
variable {b : Cardinal.{u}} {n : ℕ} (H : BoundedTensorCode b n)

local instance boundedUpperLeftAddGroup : AddCommGroup H.left.verts := H.left.agroup
local instance boundedUpperRightAddGroup : AddCommGroup H.right.verts := H.right.agroup
local instance boundedUpperColorAddGroup : AddCommGroup H.color.verts := H.color.agroup

def boundedColorEmbedding : H.color.verts →+ SmallDivisible b :=
  (embeds_small_divisible H.color.verts (abBounded_size H.color)).choose

theorem boundedColorEmbedding_injective : Function.Injective (boundedColorEmbedding H) :=
  (embeds_small_divisible H.color.verts (abBounded_size H.color)).choose_spec

def boundedReceiverForm : H.left.verts →+ H.right.verts →+ SmallDivisible b :=
  rectPostcomp (boundedColorEmbedding H) H.form

abbrev DerivedTensorHost := PairingGroup (passiveTensor (E:=SmallDivisible b) (boundedReceiverForm H))
abbrev ExponentTensorHost {e : ℕ} (he : n ∣ e) :=
  BoundedSlice (E:=SmallDivisible b) (boundedReceiverForm H) H.left.killed he

theorem derivedTensorHost_card (hb : ℵ₀ ≤ b) : Cardinal.mk (DerivedTensorHost H) ≤ b :=
  passivePairing_card _ hb (abBounded_size H.left) (abBounded_size H.right)
    (smallDivisible_card hb).le (smallDivisible_card hb).le

theorem exponentTensorHost_card {e : ℕ} (hb : ℵ₀ ≤ b) (he : n ∣ e) :
    Cardinal.mk (ExponentTensorHost H he) ≤ b :=
  (Cardinal.mk_subtype_le _).trans (derivedTensorHost_card H hb)

def derivedTensorHostCode (hb : ℵ₀ ≤ b) : DerivedBoundedCode b n :=
  let h := derivedTensorHost_card H hb
  ⟨normalGroup _ h,normalGroup_derivedBounded h PairingGroup.classTwo
    (passivePairing_derived_killed _ H.left.killed)⟩

def exponentTensorHostCode {e : ℕ} (hb : ℵ₀ ≤ b) (he : n ∣ e) (hc : n ∣ e.choose 2) :
    ExponentBoundedCode b e :=
  let h := exponentTensorHost_card H hb he
  ⟨normalGroup _ h,normalGroup_exponentBounded h
    (classTwo_of_embedding (ExponentTensorHost H he).subtype Subtype.val_injective PairingGroup.classTwo)
    (boundedSlice_exponent _ H.left.killed he H.right.killed hc)⟩
end Host

theorem split_bounded_alternating {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hsize : Cardinal.mk A ≤ a)
    {n : ℕ} (hn : 0 < n) (hA : ∀ x : A, n • x = 0)
    (c : A →+ A →+ D) (hc : ∀ x, c x x = 0) :
    ∃ t : A →+ A →+ D, ∀ x y, t x y - t y x = c x y := by
  obtain ⟨I,k,hI,⟨e⟩⟩ := bounded_torsion_cyclicDecompAt n hn ha A hsize hA
  let C := formPullback e.toAddMonoidHom e.toAddMonoidHom c
  have hC (x : ⨁ i, IntCyclic (k i)) : C x x = 0 := hc (e x)
  obtain ⟨t,ht⟩ := split_alternating_cyclicSum (toOrdinalSlots hI) k C hC
  refine ⟨formPullback e.symm.toAddMonoidHom e.symm.toAddMonoidHom t,fun x y => ?_⟩
  have h := congrArg (fun F : (⨁ i, IntCyclic (k i)) →+ (⨁ i, IntCyclic (k i)) →+ D =>
    F (e.symm x) (e.symm y)) ht
  change t (e.symm x) (e.symm y) - t (e.symm y) (e.symm x) = c (e (e.symm x)) (e (e.symm y)) at h
  change t (e.symm x) (e.symm y) - t (e.symm y) (e.symm x) = c x y
  simpa only [e.apply_symm_apply] using h

theorem boundedGroup_request_tensor {G : Type u} [Group G] (hc : ClassTwo G)
    {n : ℕ} (hn : 0 < n) (hd : ExponentDivides n (commutator G))
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hSize : Cardinal.mk G ≤ a) :
    ∃ A : BoundedTensorCode a n, ∀ H : BoundedTensorCode b n, BoundedTensorReceives A H →
      ∃ f : G →* DerivedTensorHost H, Function.Injective f := by
  let : CommGroup (CenterQuotient G) := centerQuotientCommGroup hc
  let : CommGroup (commutator G) := derivedCommGroup hc
  let V := Additive (CenterQuotient G)
  let D := Additive (commutator G)
  have hV (x : V) : n • x = 0 := centerQuotient_exponent_of_derived hc hd x.toMul
  have hD (x : D) : n • x = 0 := hd x.toMul
  have cV : Cardinal.mk V ≤ a :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G))).trans hSize
  have cD : Cardinal.mk D ≤ a := (Cardinal.mk_subtype_le _).trans hSize
  let dId : commutator G →* Multiplicative D := MonoidHom.id _
  let c := commutatorForm hc dId
  obtain ⟨t,ht⟩ := split_bounded_alternating ha cV hn hV c (commutatorForm_alternating hc dId)
  refine ⟨normalTensor hV hV hD cV cV cD t,fun H h => ?_⟩
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  let : AddCommGroup H.color.verts := H.color.agroup
  obtain ⟨l,r,z,hl,_,hz,hm⟩ := boundedTensor_readNormalized hV hV hD cV cV cD t H h
  let out := (boundedColorEmbedding H).comp z
  let d := out.toMultiplicative.comp dId
  have hdi : Function.Injective d := (boundedColorEmbedding_injective H).comp hz
  obtain ⟨s,hs,hsd⟩ := guest_center_in_fixed_carrier hc (hSize.trans hab) d hdi
  have hmatch (x y : V) : boundedReceiverForm H (l x) (r y) - boundedReceiverForm H (l y) (r x) =
      commutatorForm hc d x y := by
    rw [commutatorForm_postcomp hc dId out]
    change boundedColorEmbedding H (H.form (l x) (r y)) -
      boundedColorEmbedding H (H.form (l y) (r x)) = out (c x y)
    rw [hm x y,hm y x]
    change out (t x y) - out (t y x) = out (c x y)
    exact (map_sub out _ _).symm.trans (congrArg out (ht x y))
  exact pairing_lifts_matching_group hc d s hs hsd (boundedReceiverForm H) l r hl hmatch

theorem derived_to_tensor_host {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {n : ℕ} (hn : 0 < n) (G : DerivedBoundedCode a n) :
    ∃ A : BoundedTensorCode a n, ∀ H : BoundedTensorCode b n, BoundedTensorReceives A H →
      G.val.receives (derivedTensorHostCode H (ha.trans hab)).val := by
  let : Group G.val.verts := G.val.group
  obtain ⟨A,hA⟩ := boundedGroup_request_tensor G.property.1 hn G.property.2 ha hab (guest_size_of_boundedCode G.val)
  refine ⟨A,fun H h => ?_⟩
  obtain ⟨f,hf⟩ := hA H h
  let size := derivedTensorHost_card H (ha.trans hab)
  let : Group (normalGroup (DerivedTensorHost H) size).verts := (normalGroup _ size).group
  let z := normalGroupIso size
  exact ⟨z.toMonoidHom.comp f,z.injective.comp hf⟩

theorem exponent_to_tensor_host {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b)
    {e : ℕ} (he : 0 < e) (G : ExponentBoundedCode a e) :
    let n := Nat.gcd e (e.choose 2)
    ∃ A : BoundedTensorCode a n, ∀ H : BoundedTensorCode b n, BoundedTensorReceives A H →
      G.val.receives (exponentTensorHostCode H (ha.trans hab)
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).val := by
  let : Group G.val.verts := G.val.group
  let n := Nat.gcd e (e.choose 2)
  have hn : 0 < n := Nat.gcd_pos_of_pos_left _ he
  obtain ⟨A,hA⟩ := boundedGroup_request_tensor G.property.1 hn
    (derived_exponent_of_group_exponent G.property.1 G.property.2)
    ha hab (guest_size_of_boundedCode G.val)
  let h₁ : n ∣ e := Nat.gcd_dvd_left _ _
  let h₂ : n ∣ e.choose 2 := Nat.gcd_dvd_right _ _
  refine ⟨A,fun H h => ?_⟩
  obtain ⟨f,hf⟩ := hA H h
  let : AddCommGroup H.left.verts := H.left.agroup
  let : AddCommGroup H.right.verts := H.right.agroup
  have hF (x : G.val.verts) : f x ∈ ExponentTensorHost H h₁ :=
    (boundedSlice_iff _ H.left.killed h₁ H.right.killed h₂ (f x)).mpr
      (by rw [← map_pow,(show ExponentDivides e G.val.verts from G.property.2) x,map_one])
  let g := f.codRestrict (ExponentTensorHost H h₁) hF
  have hg : Function.Injective g := fun _ _ h' => hf (congrArg Subtype.val h')
  let size := exponentTensorHost_card H (ha.trans hab) h₁
  let : Group (normalGroup (ExponentTensorHost H h₁) size).verts := (normalGroup _ size).group
  let z := normalGroupIso size
  exact ⟨z.toMonoidHom.comp g,z.injective.comp hg⟩

#print axioms derived_to_tensor_host
#print axioms exponent_to_tensor_host
end
end IU.Root.Ch17.JointGroups
