module
public import JointGroupsWreathReceivingExact

@[expose] public section
open scoped Classical Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def QuotientFamilyNumber {θ : Cardinal.{u}} (F : Set (BoundedGroup θ)) : Cardinal.{u} :=
    sInf {q | QuotientFamilyCover F q}

def ExtensionExternalNumber {θ : Cardinal.{u}} (F : Set (BoundedGroup θ))
    (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | ExtensionExternalCover F a b q}

def ExtensionInternalNumber {θ : Cardinal.{u}} (F : Set (BoundedGroup θ))
    (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | ExtensionInternalCover F a b q}

theorem quotient_family_number_attained {θ : Cardinal.{u}} (F : Set (BoundedGroup θ)) :
    QuotientFamilyCover F (QuotientFamilyNumber F) := by
  have hN : {q | QuotientFamilyCover F q}.Nonempty := by
    refine ⟨Cardinal.mk F, Set.univ,Cardinal.mk_univ.le,fun V => ⟨V, Set.mem_univ V,?_⟩⟩
    let _ : Group V.val.verts := V.val.group
    exact ⟨MonoidHom.id _,fun _ _ h => h⟩
  exact csInf_mem hN

theorem classTwo_internal_cover_pool {a b q : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hqb : q ≤ b)
    (h : ClassTwoInternalCover a b q) : ClassTwoInternalCover a b 1 := by
  obtain ⟨L,hL,hK⟩ := h
  let V (i : L) : Type u := i.val.val.verts
  let instV (i : L) : Group (V i) := i.val.val.group
  let hc := smallGroupJoin_card V hb (hL.trans hqb) (fun (i : L) =>
    (show Cardinal.mk (V i) ≤ b from bounded_group_carrier_le i.val.val))
  have hC : ClassTwo (∀ i, V i) := by
    intro x y z
    funext i
    let f := Pi.evalMonoidHom V i
    change f (x * ⁅y,z⁆) = f (⁅y,z⁆ * x)
    simp only [map_mul,map_commutatorElement]
    exact (i.val.property _ _ _).eq
  let H : ClassTwoCode b := ⟨normalGroup _ hc,normalGroup_classTwo hc (hC.subgroup _)⟩
  let _ : Group H.val.verts := H.val.group
  let e := normalGroupIso hc
  refine ⟨{H},(Cardinal.mk_singleton H).le,fun G => ⟨H,Set.mem_singleton _,?_⟩⟩
  let _ : Group G.val.verts := G.val.group
  obtain ⟨A,hA,f,hf⟩ := hK G
  let i : L := ⟨A,hA⟩
  let _ : Group A.val.verts := A.val.group
  let j := smallGroupJoinIn V i
  exact ⟨e.toMonoidHom.comp (j.comp f),e.injective.comp ((smallGroupJoinIn_injective V i).comp hf)⟩

/-- Proposition 15.8.2 (uni:wreath), with a nonempty quotient family using its own members as
hosts. An input or internal receiving group need only admit some class-two kernel with an
isomorphic quotient in the family. The external receivers are arbitrary groups. -/
theorem small_quotient_extension_numbers {θ a b : Cardinal.{u}} {F : Set (BoundedGroup θ)}
    (hF : F.Nonempty) (hθ : ℵ₀ ≤ θ) (hθa : θ ≤ a) (hab : a ≤ b) (hp : b ^ θ = b) :
    ExtensionExternalNumber F a b = WeakArrayNumber 2 a b ∧
    ExtensionInternalNumber F a b = max (WeakArrayNumber 2 a b) (QuotientFamilyNumber F) := by
  let w := WeakArrayNumber 2 a b
  let v := QuotientFamilyNumber F
  have ha := hθ.trans hθa
  have hθb := hθa.trans hab
  have hb := ha.trans hab
  have hpω : b ^ (ℵ₀ : Cardinal.{u}) = b :=
    le_antisymm ((Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb)) hθ).trans_eq hp)
      (Cardinal.self_le_power b Cardinal.one_le_aleph0)
  have hData := (tables_tensors_and_groups_exact ha hab).2.2 hpω
  have hR : BoundedTensorCover 0 a b w := by
    dsimp only [w]
    rw [← hData.1 2 (by decide)]
    exact integralRect_cover_min ha hab
  have hA : ClassTwoInternalCover a b w := classTwoInternal_of_integral_rectangles ha hab w hR
  have hQ : QuotientFamilyCover F v := quotient_family_number_attained F
  have hEc : ExtensionExternalCover F a b w := extension_external_cover_of_kernel_cover hθ hθb hp hA
  have hIc : ExtensionInternalCover F a b (w*v) := extension_internal_cover_of_pairs hb hθb hp hA hQ
  have hElo : w ≤ ExtensionExternalNumber F a b := hData.2.1.1.symm.trans_le
    (coverNumber_antitone ⟨w,hEc⟩ (fun _ h => classTwo_external_of_extension_external ha hθa hF h))
  have hIlo : max w v ≤ ExtensionInternalNumber F a b := max_le
    (hData.2.1.1.symm.trans_le
      (coverNumber_antitone ⟨w*v,hIc⟩ (fun _ h =>
        classTwo_external_of_extension_external ha hθa hF (extension_external_of_internal h))))
    (coverNumber_antitone ⟨w*v,hIc⟩ (fun _ h => quotient_family_of_extension_internal hθ hθa h))
  refine ⟨le_antisymm (csInf_le (OrderBot.bddBelow _) hEc) hElo,le_antisymm ?_ hIlo⟩
  by_cases hw : w ≤ b
  · have h1 := extension_internal_cover_of_pairs hb hθb hp (classTwo_internal_cover_pool hb hw hA) hQ
    rw [one_mul] at h1
    exact (show ExtensionInternalNumber F a b ≤ v from csInf_le (OrderBot.bddBelow _) h1).trans (le_max_right _ _)
  · have hM : ℵ₀ ≤ max w v := hb.trans ((lt_of_not_ge hw).le.trans (le_max_left _ _))
    exact (show ExtensionInternalNumber F a b ≤ w*v from csInf_le (OrderBot.bddBelow _) hIc).trans
      ((mul_le_mul' (le_max_left w v) (le_max_right w v)).trans_eq (Cardinal.mul_eq_self hM))

#print axioms small_quotient_extension_numbers
end
end IU.Root.Ch17.JointGroups
