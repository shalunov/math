import BGBase

/-! Shrinking to relevant quotient blocks and padding with trivial letters. -/
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks

variable {G J X Y : Type u} [Group G] {a μ : Cardinal.{u}}

def along (e : J ↪ X) (g : J → G) (x : X) : G :=
  if h : ∃ j, e j = x then g h.choose else 1

theorem along_read (e : J ↪ X) (g : J → G) (j : J) : along e g (e j) = g j := by
  have h : ∃ i, e i = e j := ⟨_,rfl⟩
  rw [along,dite_eq_left h,e.injective h.choose_spec]

theorem along_out (e : J ↪ X) (g : J → G) {x : X} (hx : x ∉ Set.range e) :
    along e g x = 1 := dite_eq_right hx

def Deletions (C : Subgroup G) [C.Normal] (f : Y × Slot μ → G) : Prop :=
  ∀ i : Y, ∃ d : (G ⧸ C) →* (G ⧸ C), ∀ j, d (QuotientGroup.mk' C (f j)) =
    if j.1 = i then 1 else QuotientGroup.mk' C (f j)

theorem pad_mark (C : Subgroup G) [C.Normal] (hμ : ℵ₀ ≤ μ)
    (ha : ℵ₀ ≤ a) (hs : #G ≤ a) (h : Generators μ (G ⧸ C)) :
    ∃ f : Slot a × Slot μ → G, Subgroup.closure (Set.range f) = ⊤ ∧ Deletions C f := by
  obtain ⟨J,B,g,b,hgen,hdel,hsize⟩ := h
  let Q := G ⧸ C
  let π := QuotientGroup.mk' C
  let I := {i : B // ∃ j, b j = i ∧ g j ≠ 1}
  let r : I → J := fun i => i.property.choose
  have hr (i : I) : b (r i) = i.val ∧ g (r i) ≠ 1 := i.property.choose_spec
  have hinj : Function.Injective (fun i : I => g (r i)) := by
    intro i k he
    by_contra hne
    obtain ⟨d,hd⟩ := hdel i.val
    have hki : b (r k) ≠ i.val := fun p => hne (Subtype.ext (p.symm.trans (hr k).1))
    have h' := congrArg d he
    change d (g (r i)) = d (g (r k)) at h'
    rw [hd,hd,ite_eq_left (hr i).1,ite_eq_right hki] at h'
    exact (hr k).2 h'.symm
  have hi : #I ≤ a := (Cardinal.mk_le_of_injective hinj).trans
    ((Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective C)).trans hs)
  have hc : #C ≤ a := (Cardinal.mk_le_of_injective Subtype.val_injective).trans hs
  have hi' : #(I ⊕ C) ≤ a := by
    rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    exact (add_le_add hi hc).trans_eq (Cardinal.add_eq_self ha)
  let e := toOrdinalSlots hi'
  let s (i : I) : {j | b j = i.val} ↪ Slot μ := toOrdinalSlots (hsize i.val)
  let l (j : J) := (QuotientGroup.mk'_surjective C (g j)).choose
  let f₀ : (I ⊕ C) → Slot μ → G :=
    Sum.elim (fun i => along (s i) (fun j => l j.val)) (fun c _ => c.val)
  let f : Slot a × Slot μ → G := fun p => along e (fun i => f₀ i p.2) p.1
  have read (i : I ⊕ C) (k : Slot μ) : f (e i,k) = f₀ i k := along_read _ _ _
  have proj (i : I) (j : {j | b j = i.val}) :
      π (f (e (.inl i),s i j)) = g j.val := by
    rw [read]
    change π (along (s i) (fun j => l j.val) (s i j)) = _
    rw [along_read]
    exact (QuotientGroup.mk'_surjective C (g j.val)).choose_spec
  have projC (c : C) (k : Slot μ) : π (f (e (.inr c),k)) = 1 := by
    rw [read]
    exact (QuotientGroup.eq_one_iff _).mpr c.property
  refine ⟨f,?_,?_⟩
  · let H := Subgroup.closure (Set.range f)
    have hall : H.map π = ⊤ := by
      apply le_antisymm le_top
      rw [←hgen,Subgroup.closure_le]
      rintro _ ⟨j,rfl⟩
      by_cases h0 : g j = 1
      · rw [h0]
        exact Subgroup.one_mem _
      let i : I := ⟨b j, j, rfl, h0⟩
      exact ⟨_,Subgroup.subset_closure ⟨_,rfl⟩,proj i ⟨j,rfl⟩⟩
    have hμ' : ℵ₀ ≤ #(Slot μ) := by rw [Cardinal.mk_ord_toType]; exact hμ
    have : Infinite (Slot μ) := Cardinal.infinite_iff.mpr hμ'
    let k : Slot μ := Classical.choice inferInstance
    apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := (show π x ∈ H.map π by rw [hall]; exact Subgroup.mem_top _)
    have hxy : x * y⁻¹ ∈ C := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (x * y⁻¹) = 1
      rw [map_mul,map_inv,he,mul_inv_cancel]
    have hmem : x * y⁻¹ ∈ H := Subgroup.subset_closure
      ⟨_,read (.inr ⟨_,hxy⟩) k⟩
    simpa only [inv_mul_cancel_right] using H.mul_mem hmem hy
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hi
      have hlocal : ∃ d : Q →* Q, ∀ (v : I ⊕ C) k, d (π (f (e v,k))) =
          if v = t then 1 else π (f (e v,k)) := by
        cases t with
        | inl t =>
          obtain ⟨d,hd⟩ := hdel t.val
          refine ⟨d,?_⟩
          rintro (i|c) k
          · by_cases hk : k ∈ Set.range (s i)
            · obtain ⟨j,rfl⟩ := hk
              rw [proj,hd,j.property]
              simp [Subtype.val_inj]
            · have hz : f (e (.inl i),k) = 1 :=
                (read _ _).trans (along_out (s i) (fun j => l j.val) hk)
              simp [hz]
          · simp [projC]
        | inr c =>
          refine ⟨MonoidHom.id _,?_⟩
          rintro (i|c') k
          · simp
          · simp [projC]
      obtain ⟨d,hd⟩ := hlocal
      refine ⟨d,?_⟩
      rintro ⟨j,k⟩
      by_cases hj : j ∈ Set.range e
      · obtain ⟨v,rfl⟩ := hj
        simpa only [e.injective.eq_iff] using hd v k
      · have hz : f (j,k) = 1 := along_out e (fun i => f₀ i k) hj
        simp [hz]
    · refine ⟨MonoidHom.id _,?_⟩
      rintro ⟨j,k⟩
      by_cases hj : j = i
      · subst j
        have hz : f (i,k) = 1 := along_out e (fun i => f₀ i k) hi
        simp [hz]
      · simp [hj]

#print axioms pad_mark
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end

