import IU311CrossBank

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open InvariantsUniversality.RowCore InvariantsUniversality.RowPermutation
open IU311FiniteSymbols IU311MarkingCoordinates IU311CrossBank
open scoped Classical IU311FiniteSymbols Topology

namespace IU311OverlapLayout

noncomputable def leftMark (F G : Finset ℕ) (x : Rows (F : Set ℕ)) (y : Rows (G : Set ℕ)) : OneMark :=
  ⟨(F,F.filter (fun i => ∃ hi : i ∈ F, x ⟨i,hi⟩ ∈ range y)),Finset.filter_subset _ _⟩

theorem small_iff {F G : Finset ℕ} {x : Rows (F : Set ℕ)} {y : Rows (G : Set ℕ)}
    (i : F) : i.val ∈ Shared (leftMark F G x y) ↔ x ⟨i.val,i.property⟩ ∈ range y := by
  change i.val ∈ F.filter (fun v => ∃ hv : v ∈ F, x ⟨v,hv⟩ ∈ range y) ↔ _
  simp [Finset.mem_filter,i.property]

variable {F G : Finset ℕ}
variable (x : Rows (F : Set ℕ)) (y : Rows (G : Set ℕ))

noncomputable abbrev LMark : OneMark := leftMark F G x y
noncomputable abbrev RMark : OneMark := leftMark G F y x

def restrictShared (i : Shared (LMark x y)) : Cantor :=
  x ⟨i,subset (LMark x y) i.property⟩

def restrictPrivate (i : Private (LMark x y)) : Cantor := x ⟨i,i.property.1⟩

theorem restrictShared_injective (hx : Injective x) : Injective (restrictShared x y) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun z : (F : Set ℕ) => z.val) (hx h)

theorem restrictPrivate_injective (hx : Injective x) : Injective (restrictPrivate x y) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun z : (F : Set ℕ) => z.val) (hx h)

theorem counterpart (i : Shared (LMark x y)) :
    ∃ j : Shared (RMark x y), restrictShared y x j = restrictShared x y i := by
  let iF : F := ⟨i,subset (LMark x y) i.property⟩
  have v : x ⟨i.val,iF.property⟩ ∈ range y := (small_iff (x := x) (y := y) iF).mp i.property
  obtain ⟨j,eq⟩ := v
  have v' : y j ∈ range x := ⟨⟨i.val,iF.property⟩,eq.symm⟩
  exact ⟨⟨j,(small_iff (x := y) (y := x) ⟨j.val,j.property⟩).mpr v'⟩,eq⟩

noncomputable def actualMatch (hx : Injective x) (hy : Injective y) :
    Shared (LMark x y) ≃ Shared (RMark x y) where
  toFun i := (counterpart x y i).choose
  invFun j := (counterpart y x j).choose
  left_inv i := restrictShared_injective x y hx
    ((counterpart y x _).choose_spec.trans (counterpart x y i).choose_spec)
  right_inv j := restrictShared_injective y x hy
    ((counterpart x y _).choose_spec.trans (counterpart y x j).choose_spec)

theorem matching_values (hx : Injective x) (hy : Injective y) (i : Shared (LMark x y)) :
    restrictShared y x (actualMatch x y hx hy i) = restrictShared x y i :=
  (counterpart x y i).choose_spec

theorem actual_overlap :
    range (restrictShared x y) = range x ∩ range y := by
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨⟨i,subset (LMark x y) i.property⟩,rfl⟩,
      (small_iff (x := x) (y := y) ⟨i,subset (LMark x y) i.property⟩).mp i.property⟩
  · rintro ⟨⟨i,rfl⟩,hy⟩
    exact ⟨⟨i,(small_iff (x := x) (y := y) ⟨i.val,i.property⟩).mpr hy⟩,rfl⟩

abbrev Tags := (↥(Shared (LMark x y)) ⊕ ↥(Private (LMark x y))) ⊕ ↥(Private (RMark x y))

def noRepeat : Tags x y → Cantor :=
  Sum.elim (Sum.elim (restrictShared x y) (restrictPrivate x y)) (restrictPrivate y x)

theorem private_not_in_other (i : Private (RMark x y)) :
    restrictPrivate y x i ∉ range x := by
  exact fun h => i.property.2 ((small_iff (x := y) (y := x) (⟨i,i.property.1⟩ : G)).mpr h)

theorem noRepeat_injective (hx : Injective x) (hy : Injective y) : Injective (noRepeat x y) := by
  rintro (⟨l⟩|r) (⟨m⟩|s) h
  · cases l with
    | inl a =>
      cases m with
      | inl b => exact congrArg (Sum.inl ∘ Sum.inl) (restrictShared_injective x y hx h)
      | inr b =>
        have e : a.val = b.val := congrArg Subtype.val (hx h)
        exact (b.property.2 (e ▸ a.property)).elim
    | inr a =>
      cases m with
      | inl b =>
        have e : a.val = b.val := congrArg Subtype.val (hx h)
        exact (a.property.2 (e.symm ▸ b.property)).elim
      | inr b => exact congrArg (Sum.inl ∘ Sum.inr) (restrictPrivate_injective x y hx h)
  · cases l with
    | inl a => exact (private_not_in_other x y s ⟨⟨a,subset (LMark x y) a.property⟩,h⟩).elim
    | inr a => exact (private_not_in_other x y s ⟨⟨a,a.property.1⟩,h⟩).elim
  · cases m with
    | inl b => exact (private_not_in_other x y r ⟨⟨b,subset (LMark x y) b.property⟩,h.symm⟩).elim
    | inr b => exact (private_not_in_other x y r ⟨⟨b,b.property.1⟩,h.symm⟩).elim
  · exact congrArg Sum.inr (restrictPrivate_injective y x hy h)

theorem noRepeat_range (i : Tags x y) : noRepeat x y i ∈ range x ∪ range y := by
  rcases i with (a|b)|c
  · exact Or.inl ⟨⟨a,subset (LMark x y) a.property⟩,rfl⟩
  · exact Or.inl ⟨⟨b,b.property.1⟩,rfl⟩
  · exact Or.inr ⟨⟨c,c.property.1⟩,rfl⟩

end IU311OverlapLayout

#print axioms IU311OverlapLayout.matching_values
#print axioms IU311OverlapLayout.actual_overlap
#print axioms IU311OverlapLayout.noRepeat_injective

namespace IU311OverlapLayout

open IU311Omit
variable {F G : Finset ℕ}
variable (x : Rows (F : Set ℕ)) (y : Rows (G : Set ℕ))

noncomputable def matchChart (hx : Injective x) (hy : Injective y) :
    Rows (Shared (LMark x y)) ≃ₜ Rows (Shared (RMark x y)) :=
  Homeomorph.piCongrLeft (Y := fun _ => Cantor) (actualMatch x y hx hy)

theorem matchChart_traces (hx : Injective x) (hy : Injective y) :
    matchChart x y hx hy (restrictShared x y) = restrictShared y x := by
  funext j
  obtain ⟨i,rfl⟩ := (actualMatch x y hx hy).surjective j
  rw [show matchChart x y hx hy (restrictShared x y) (actualMatch x y hx hy i) =
    restrictShared x y i from Homeomorph.piCongrLeft_apply_apply _ _ _]
  exact (matching_values x y hx hy i).symm

theorem left_head_recovers :
    headChart (subset (LMark x y)) (Homeomorph.refl (Rows (Shared (LMark x y))))
      (restrictShared x y,restrictPrivate x y) = x :=
  (markedSplit (subset (LMark x y))).symm_apply_apply x

theorem right_head_recovers (hx : Injective x) (hy : Injective y) :
    headChart (subset (RMark x y)) (matchChart x y hx hy)
      (restrictShared x y,restrictPrivate y x) = y := by
  change (markedSplit (subset (RMark x y))).symm
    (matchChart x y hx hy (restrictShared x y),restrictPrivate y x) = y
  rw [matchChart_traces]
  exact (markedSplit (subset (RMark x y))).symm_apply_apply y

theorem finiteMarkedChart_inv_eq (S P Q : Set ℕ) [Finite S] [Finite P] [Finite Q]
    (u : Rows S) (v : Rows P) (z : Rows Q) :
    (finiteMarkedChart S P Q).symm ((u,v),z) =
      (Sum.elim (Sum.elim u v) z) ∘ (Finite.equivFin ((↥S ⊕ ↥P) ⊕ ↥Q)).symm := rfl

theorem actual_pair_overlap_for_banked_marks {K : Type} {n : K → ℕ}
    (H : ∀ k, ListObservation (n k)) (i j : ChartIndex n)
    {U : ℕ → Set ValueList} (B : ActualThreeColumnBank U)
    (tests : ∀ (i : TestIndex n) (v : Fin (width i) → Cantor), Injective v →
      (∀ j, ∃ a b, B.point a b = v j) → CrossProperty H i (chart i v))
    (hx : Injective x) (hy : Injective y)
    (bx : ∀ i, ∃ a b, B.point a b = x i) (by' : ∀ i, ∃ a b, B.point a b = y i) :
    literal F (chartValue H i) (residual (Rows ((F : Set ℕ)ᶜ))) x ∩
      literal G (chartValue H j) (residual (Rows ((G : Set ℕ)ᶜ))) y ⊆
    literal (Shared (LMark x y)) (chartValue H i) (residual (Rows (Shared (LMark x y))ᶜ))
        (restrictShared x y) ∩
      literal (Shared (RMark x y)) (chartValue H j) (residual (Rows (Shared (RMark x y))ᶜ))
        (restrictShared y x) := by
  let i' : TestIndex n := ((i,j),⟨LMark x y,RMark x y,actualMatch x y hx hy⟩)
  let p := ((restrictShared x y,restrictPrivate x y),restrictPrivate y x)
  let v := (chart i').symm p
  have veq : v = noRepeat x y ∘ (Finite.equivFin (Tags x y)).symm := by
    exact finiteMarkedChart_inv_eq _ _ _ _ _ _
  have vi : Injective v := by rw [veq]; exact (noRepeat_injective x y hx hy).comp (Equiv.injective _)
  have vb (l : Fin (width i')) : ∃ a b, B.point a b = v l := by
    rw [veq]
    rcases noRepeat_range x y ((Finite.equivFin (Tags x y)).symm l) with ⟨j,h⟩|⟨j,h⟩
    · obtain ⟨a,b,ab⟩ := bx j
      exact ⟨a,b,ab.trans h⟩
    · obtain ⟨a,b,ab⟩ := by' j
      exact ⟨a,b,ab.trans h⟩
  have hcross := tests i' v vi vb
  have vread : chart i' v = p := (chart i').apply_symm_apply p
  rw [vread] at hcross
  have eL := left_head_recovers x y
  have eR := right_head_recovers x y hx hy
  have er := matchChart_traces x y hx hy
  change literal F (chartValue H i) (residual (Rows ((F : Set ℕ)ᶜ)))
      (headChart (subset (LMark x y)) (Homeomorph.refl (Rows (Shared (LMark x y)))) p.1) ∩
    literal G (chartValue H j) (residual (Rows ((G : Set ℕ)ᶜ)))
      (headChart (subset (RMark x y)) (matchChart x y hx hy) (p.1.1,p.2)) ⊆
    literal (Shared (LMark x y)) (chartValue H i) (residual (Rows (Shared (LMark x y))ᶜ)) p.1.1 ∩
      literal (Shared (RMark x y)) (chartValue H j) (residual (Rows (Shared (RMark x y))ᶜ))
        (matchChart x y hx hy p.1.1) at hcross
  rw [eL,eR,er] at hcross
  exact hcross

end IU311OverlapLayout

#print axioms IU311OverlapLayout.actual_pair_overlap_for_banked_marks
