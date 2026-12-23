module
public import WideRankRowSupportExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal
noncomputable section

theorem RankedSet.rect_pullback {X Y X' Y' : Type} {δ : Cardinal.{0}} {r : Ordinal.{0}}
    {R : Set (X'×Y')} (h : RankedSet δ (RectFamily X' Y') r R) (f : X → X') (g : Y → Y') :
    RankedSet δ (RectFamily X Y) r ((fun z : X×Y => (f z.1,g z.2)) ⁻¹' R) := by
  apply (h.preimage _).mono_generators
  rintro _ ⟨S,⟨A,_,B,_,rfl⟩,rfl⟩
  exact ⟨f ⁻¹' A,Set.mem_univ _,g ⁻¹' B,Set.mem_univ _,rfl⟩

theorem RectGenerated.pullback {X Y X' Y' : Type} {δ : Cardinal.{0}} {R : Set (X'×Y')}
    (h : RectGenerated δ X' Y' R) (f : X → X') (g : Y → Y') :
    RectGenerated δ X Y ((fun z : X×Y => (f z.1,g z.2)) ⁻¹' R) :=
  ⟨h.choose,h.choose_spec.rect_pullback f g⟩

theorem RankedSet.rect_swap {X Y : Type} {δ : Cardinal.{0}} {r : Ordinal.{0}} {R : Set (X×Y)}
    (h : RankedSet δ (RectFamily X Y) r R) : RankedSet δ (RectFamily Y X) r (Prod.swap ⁻¹' R) := by
  apply (h.preimage _).mono_generators
  rintro _ ⟨S,⟨A,_,B,_,rfl⟩,rfl⟩
  refine ⟨B,Set.mem_univ _,A,Set.mem_univ _,?_⟩
  ext x
  exact and_comm

theorem RectGenerated.pushforward {X Y X' Y' : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {R : Set (X×Y)} (h : RectGenerated δ X Y R) (f : X ↪ X') (g : Y ↪ Y') :
    RectGenerated δ X' Y' ((fun z : X×Y => (f z.1,g z.2)) '' R) := by
  let F (z : X×Y) := (f z.1,g z.2)
  have hi : Function.Injective F := fun a b e =>
    Prod.ext (f.injective (congrArg Prod.fst e)) (g.injective (congrArg Prod.snd e))
  let C := RectFamily X' Y'
  let cg := (generated_is_closed δ C).2.2.2
  let cc := (generated_is_closed δ C).2.2.1
  apply generated_is_least δ (RectFamily X Y) (fun S => RectGenerated δ X' Y' (F '' S)) _ _ _ _ h
  · rintro _ ⟨A,_,B,_,rfl⟩
    have e : F '' (A.prod B) = (f '' A) ×ˢ (g '' B) := by
      ext z
      constructor
      · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
        exact ⟨⟨a,ha,rfl⟩,b,hb,rfl⟩
      · rintro ⟨⟨a,ha,ea⟩,b,hb,eb⟩
        exact ⟨(a,b),⟨ha,hb⟩,Prod.ext ea eb⟩
    rw [e]
    exact rect_basic δ _ _
  · rw [Set.image_empty]
    exact (generated_is_closed δ C).2.1
  · intro R hr
    have e : F '' Rᶜ = Set.range f ×ˢ Set.range g ∩ (F '' R)ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨a,b⟩,ha,rfl⟩
        refine ⟨⟨⟨a,rfl⟩,b,rfl⟩,?_⟩
        rintro ⟨w,hw,e⟩
        exact ha (hi e ▸ hw)
      · rintro ⟨⟨⟨a,ea⟩,b,eb⟩,hz⟩
        refine ⟨(a,b),?_ ,Prod.ext ea eb⟩
        exact fun hh => hz ⟨(a,b),hh,Prod.ext ea eb⟩
    rw [e]
    exact generated_inter δ hδ C (rect_basic δ _ _) (cc _ hr)
  · intro I hI S hs
    rw [Set.image_iUnion]
    exact cg I hI _ hs

theorem SmallPresentation.inherit {X Y : Type} {δ : Cardinal.{0}} (h : SmallPresentation δ X)
    (e : Y ↪ X) : SmallPresentation δ Y := by
  intro F hF
  let F' := (fun U : Set Y => e '' U) '' F
  have hf' : Cardinal.mk F' ≤ Cardinal.mk X :=
    (Cardinal.mk_image_le.trans hF).trans (Cardinal.mk_le_of_injective e.injective)
  obtain ⟨D,hD,hDD⟩ := h F' hf'
  let D' := (fun V : Set X => e ⁻¹' V) '' D
  refine ⟨D',Cardinal.mk_image_le.trans hD,fun U hU => ?_⟩
  obtain ⟨r,hr⟩ := hDD _ ⟨U,hU,rfl⟩
  have hh := hr.preimage e
  rw [Set.preimage_image_eq _ e.injective] at hh
  exact ⟨r,hh⟩

theorem uniform_over_small_dictionary {X : Type} {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    {D E : Set (Set X)} (hD : Cardinal.mk D ≤ δ) (hAll : ∀ d ∈ D, Generated δ E d) :
    ∃ b < (Order.succ δ).ord, ∀ d ∈ D, ∃ r ≤ b, RankedSet δ E r d := by
  choose r hr using fun d : D => hAll d.val d.property
  let b := ⨆ d : D, r d
  have hb : b < (Order.succ δ).ord := by
    apply Ordinal.iSup_lt_of_lt_cof _ (fun i => (hr i).lt_succ hδ)
    rw [(Cardinal.isRegular_succ hδ).cof_ord]
    exact hD.trans_lt (Order.lt_succ δ)
  exact ⟨b,hb,fun d hd => ⟨r ⟨d,hd⟩,Ordinal.le_iSup r ⟨d,hd⟩,hr ⟨d,hd⟩⟩⟩

end
end InvariantsUniversality.RankPacking
#print axioms InvariantsUniversality.RankPacking.RectGenerated.pushforward
#print axioms InvariantsUniversality.RankPacking.SmallPresentation.inherit
