module

public import FiniteLadderBottomPools

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section
variable {N : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)

/-- For this branch, one bottom menu of at most b exact requests is
fixed before building the higher entry-b catalogs. -/
abbrev BottomChoice (b : Cardinal.{u}) := SmallSubset (ExactBottomPool D b) b

def bottomSelected (b : Cardinal.{u}) (A : BottomChoice D b) :
    CountedBags (D.Token (bottomRank D)) (bottomRank D).value b :=
  ⟨Subtype.val '' A.val,Cardinal.mk_image_le.trans A.property⟩

theorem bottomSelected_valid (b : Cardinal.{u}) (A : BottomChoice D b)
    {s : SmallSubset (D.Token (bottomRank D)) (bottomRank D).value}
    (hs : s ∈ (bottomSelected D b A).bank) :
    s.val ⊆ bottomTokenPool D b := by
  obtain ⟨z,_,rfl⟩ := hs
  exact z.property

structure FiniteEntryCatalogue (b : Cardinal.{u}) (A : BottomChoice D b) where
  atRank : ∀ r : DegreeCode κ, CountedBags (D.Token r) r.value b
  legal : ∀ r s, s ∈ (atRank r).bank →
    s.val ⊆ LegalToken D b r (fun t _ => (atRank t).bank)
  cover_above : ∀ r, θ < r.value →
    ∀ s ∈ allLegalBags (LegalToken D b r (fun t _ => (atRank t).bank)) r.value,
      ∃ t ∈ (atRank r).bank, s.val ⊆ t.val
  bottom_bank : (atRank (bottomRank D)).bank = (bottomSelected D b A).bank

theorem finite_ladder_carrier_cover {b : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (hθb : θ ≤ b)
    (hbκ : b < κ) (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (r : Cardinal.{u}) (hr : θ ≤ r) (X : Type u) (hX : Cardinal.mk X ≤ b) :
    HasSmallCover X r b := by
  classical
  let f : X ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hX.trans_eq (Cardinal.mk_ord_toType b).symm))
  apply hasSmallCover_of_embedding f
  obtain ⟨n,hn⟩ := ladderCard_surj_interval θ κ b hSup hθb hbκ
  rw [← hn]
  exact small_covers_finite_successor θ hθ n r hr _ (Cardinal.mk_ord_toType _)

def finiteCatalogueStep (b : Cardinal.{u}) (A : BottomChoice D b) (hθ : ℵ₀ ≤ θ)
    (hθb : θ ≤ b) (hbκ : b < κ)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ b)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CountedBags (D.Token s) s.value b) :
    CountedBags (D.Token r) r.value b := by
  classical
  exact if hBot : r = bottomRank D then
    hBot.symm ▸ bottomSelected D b A
  else if hr : θ < r.value then by
    let U := LegalToken D b r (fun s h => (low s h).bank)
    have hU : Cardinal.mk U ≤ b :=
      mk_legalToken_le_finite D b r _ b (hθ.trans hθb) hN
        (fun z => prefixSlots_finite D hSup z r hr.le) (fun s hs => (low s hs).count)
    exact (lift_cofinal_bags U (finite_ladder_carrier_cover hθ hθb hbκ hSup r.value hr.le U hU)).choose
  else ⟨∅,by simp⟩

theorem finiteCatalogue_step_spec (b : Cardinal.{u}) (A : BottomChoice D b) (hθ : ℵ₀ ≤ θ)
    (hθb : θ ≤ b) (hbκ : b < κ)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ b)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CountedBags (D.Token s) s.value b) :
    let U := LegalToken D b r (fun s h => (low s h).bank)
    let R := (finiteCatalogueStep D b A hθ hθb hbκ hN hSup r low).bank
    (∀ s ∈ R, s.val ⊆ U) ∧
      (θ < r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ R, s.val ⊆ t.val) := by
  classical
  by_cases hBot : r = bottomRank D
  · subst r
    dsimp only [finiteCatalogueStep]
    simp
    intro s hs
    rw [bottomTokens_eq]
    exact bottomSelected_valid D b A hs
  · by_cases hr : θ < r.value
    · dsimp only [finiteCatalogueStep]
      simp only [dite_eq_right hBot,dite_eq_left hr]
      let U := LegalToken D b r (fun s h => (low s h).bank)
      have hU : Cardinal.mk U ≤ b :=
        mk_legalToken_le_finite D b r _ b (hθ.trans hθb) hN
          (fun z => prefixSlots_finite D hSup z r hr.le) (fun s hs => (low s hs).count)
      have hs := (lift_cofinal_bags U (finite_ladder_carrier_cover hθ hθb hbκ hSup r.value hr.le U hU)).choose_spec
      exact ⟨hs.1,fun _ => hs.2⟩
    · dsimp only [finiteCatalogueStep]
      simp only [dite_eq_right hBot,dite_eq_right hr]
      exact ⟨fun s hs => (Set.notMem_empty s hs).elim,fun h => (hr h).elim⟩

/-- Unlike the small-power construction, after the top factor chooses
one menu of exact bottom requests, every higher rank costs b, and so
will every full list. No conclusion b^θ=b is used. -/
def buildFiniteEntryCatalogue (b : Cardinal.{u}) (A : BottomChoice D b) (hθ : ℵ₀ ≤ θ)
    (hθb : θ ≤ b) (hbκ : b < κ)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ b)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) :
    FiniteEntryCatalogue D b A := by
  let step := finiteCatalogueStep D b A hθ hθb hbκ hN hSup
  let F (r : DegreeCode κ) := LabeledNameGraph.tokenWF.fix step r
  have hStep (r : DegreeCode κ) : F r = step r (fun s _ => F s) :=
    WellFounded.fix_eq _ _ _
  have H (r : DegreeCode κ) := finiteCatalogue_step_spec D b A hθ hθb hbκ hN hSup r (fun s _ => F s)
  have S (r : DegreeCode κ) :
      let U := LegalToken D b r (fun s _ => (F s).bank)
      let R := (F r).bank
      (∀ s ∈ R, s.val ⊆ U) ∧
        (θ < r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ R, s.val ⊆ t.val) := by
    let U := LegalToken D b r (fun s _ => (F s).bank)
    change (fun R : Set (SmallSubset (D.Token r) r.value) =>
      (∀ s ∈ R, s.val ⊆ U) ∧
      (θ < r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ R, s.val ⊆ t.val)) (F r).bank
    exact (congrArg (fun q : CountedBags (D.Token r) r.value b => q.bank) (hStep r)).symm ▸ H r
  refine ⟨F,fun r => (S r).1,fun r => (S r).2,?_⟩
  rw [hStep]
  dsimp only [step,finiteCatalogueStep]
  simp

end
#print axioms buildFiniteEntryCatalogue
end IU.ValencyUpper

