import GraphTruth1639

/-! The two-valued group and arrow tests characterize genuine groups
and injective homomorphisms, including proper subcarriers of the roster. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {G H : Type u} [Group G] [Group H]

theorem bit_prop (p : Prop) : bit Prop p = p := by
  by_cases hp : p
  · exact (bit_pos hp).trans (propext (iff_of_true trivial hp))
  · exact (bit_neg hp).trans (propext (iff_of_false id hp))

theorem himp_p (p q : Prop) : (p ⇨ q) = (p → q) := rfl

theorem read_group (A : Table κ Prop) :
    groupTest A ↔
      ((((∀ x y z, A.2 (x,y,z) → A.1 x ∧ A.1 y ∧ A.1 z) ∧
         (∀ x y, A.1 x ∧ A.1 y → ∃ z, A.2 (x,y,z))) ∧
        (∀ x y z w, A.2 (x,y,z) ∧ A.2 (x,y,w) → z = w)) ∧
       (∃ e, A.1 e ∧ ∀ x, A.1 x → A.2 (e,x,x) ∧ A.2 (x,e,x) ∧ ∃ y, A.2 (y,x,e))) ∧
      (∀ x y z a b c, (A.2 (x,y,a) ∧ A.2 (y,z,b) ∧ A.2 (a,z,c)) → A.2 (x,b,c)) := by
  simp only [groupTest, iInf_Prop_eq, iSup_Prop_eq, bit_prop, inf_Prop_eq, himp_p, and_assoc]

theorem code_group (s : G ↪ Slot κ) : groupTest (guestCode s) := by
  apply (read_group _).mpr
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,s 1,⟨1,rfl⟩,?_⟩,?_⟩
  · rintro x y z ⟨⟨a,b⟩,h⟩
    change (s a,s b,s (a*b)) = (x,y,z) at h
    obtain ⟨rfl,rfl,rfl⟩ := (show s a = x ∧ s b = y ∧ s (a*b) = z by
      simpa only [Prod.mk.injEq] using h)
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro _ _ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨_,(graph_mul s a b _).mpr rfl⟩
  · rintro x y z w ⟨⟨⟨a,b⟩,h⟩,hw⟩
    change (s a,s b,s (a*b)) = (x,y,z) at h
    obtain ⟨rfl,rfl,rfl⟩ := (show s a = x ∧ s b = y ∧ s (a*b) = z by
      simpa only [Prod.mk.injEq] using h)
    exact ((graph_mul s a b w).mp hw).symm
  · rintro _ ⟨x,rfl⟩
    exact ⟨(graph_mul s 1 x _).mpr (by rw [one_mul]), (graph_mul s x 1 _).mpr (by rw [mul_one]),
      s x⁻¹,(graph_mul s x⁻¹ x _).mpr (by rw [inv_mul_cancel])⟩
  · rintro x y z a b c ⟨⟨⟨i,j⟩,h⟩,⟨⟨k,l⟩,h'⟩,hc⟩
    change (s i,s j,s (i*j)) = (x,y,a) at h
    change (s k,s l,s (k*l)) = (y,z,b) at h'
    simp only [Prod.mk.injEq] at h h'
    obtain ⟨rfl,rfl,rfl⟩ := h
    obtain ⟨he,rfl,rfl⟩ := h'
    obtain rfl := s.injective he
    apply (graph_mul s _ _ _).mpr
    rw [← mul_assoc]
    exact (graph_mul s _ _ _).mp hc

theorem realize (A : Table κ Prop) (h : groupTest A) :
    ∃ (Y : Type u) (_ : Group Y) (s : Y ↪ Slot κ), guestCode s = A := by
  obtain ⟨⟨⟨⟨support,total⟩,unique⟩,e,he,idlaw⟩,assoc⟩ := (read_group A).mp h
  let Y := {x // A.1 x}
  let s : Y ↪ Slot κ := Function.Embedding.subtype A.1
  let one : Y := ⟨e,he⟩
  have product (x y : Y) : ∃ z : Y, A.2 (x.val,y.val,z.val) := by
    obtain ⟨z,hz⟩ := total x y ⟨x.property,y.property⟩
    exact ⟨⟨z,(support _ _ _ hz).2.2⟩,hz⟩
  choose m hm using product
  have inverse (x : Y) : ∃ y : Y, A.2 (y.val,x.val,e) := by
    obtain ⟨y,hy⟩ := (idlaw _ x.property).2.2
    exact ⟨⟨y,(support _ _ _ hy).1⟩,hy⟩
  choose inv hi using inverse
  let : Group Y := {
    one := one
    mul := m
    inv := inv
    one_mul := fun x => Subtype.ext (unique _ _ _ _ ⟨hm one x,(idlaw _ x.property).1⟩)
    mul_one := fun x => Subtype.ext (unique _ _ _ _ ⟨hm x one,(idlaw _ x.property).2.1⟩)
    inv_mul_cancel := fun x => Subtype.ext (unique _ _ _ _ ⟨hm (inv x) x,hi x⟩)
    mul_assoc := fun x y z => Subtype.ext (unique _ _ _ _
      ⟨assoc _ _ _ _ _ _ ⟨hm x y,hm y z,hm (m x y) z⟩,hm x (m y z)⟩)
  }
  refine ⟨Y,inferInstance,s,Prod.ext ?_ ?_⟩
  · funext x
    exact propext ⟨fun ⟨y,hy⟩ => hy ▸ y.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  · funext ⟨x,y,z⟩
    apply propext
    constructor
    · rintro ⟨⟨a,b⟩,h⟩
      exact h ▸ hm a b
    · intro ht
      obtain ⟨hx,hy,_⟩ := support _ _ _ ht
      let a : Y := ⟨x,hx⟩
      let b : Y := ⟨y,hy⟩
      exact ⟨(a,b),Prod.ext rfl (Prod.ext rfl (unique _ _ _ _ ⟨hm a b,ht⟩))⟩

end IU1639.NamedGroup
