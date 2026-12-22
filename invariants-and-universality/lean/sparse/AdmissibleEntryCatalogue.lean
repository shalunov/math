module

public import LegalDescriptionTokens

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section

theorem mk_degreeCode_aleph_le (α : Ordinal.{u}) :
    Cardinal.mk (DegreeCode (ℵ_ α)) ≤ ℵ₀ + α.card := by
  let J := ULift.{u} ℕ ⊕ α.ToType
  let f : J → DegreeCode (ℵ_ α) := fun j => match j with
    | Sum.inl n => DegreeCode.encode (ℵ_ α) n.down
      (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _))
    | Sum.inr i => DegreeCode.encode (ℵ_ α) (ℵ_ (Ordinal.ToType.toOrd i).val)
      (Cardinal.aleph_lt_aleph.mpr (Ordinal.ToType.toOrd i).property)
  have hf : Function.Surjective f := by
    intro d
    by_cases h : d.value < ℵ₀
    · obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp h
      refine ⟨Sum.inl (ULift.up n), DegreeCode.value_injective ?_⟩
      change (DegreeCode.encode (ℵ_ α) n (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_aleph _))).value = _
      exact (DegreeCode.value_encode _ _ _).trans hn.symm
    · obtain ⟨β,hβ⟩ := Cardinal.mem_range_aleph_iff.mpr (le_of_not_gt h)
      have hβα : β < α := Cardinal.aleph_lt_aleph.mp (hβ.trans_lt d.value_lt)
      let i : α.ToType := Ordinal.ToType.mk ⟨β,hβα⟩
      have hi : (Ordinal.ToType.toOrd i).val = β :=
        congrArg (fun x : Set.Iio α => x.val) (Ordinal.ToType.mk.symm_apply_apply _)
      refine ⟨Sum.inr i,DegreeCode.value_injective ?_⟩
      change (DegreeCode.encode _ _ _).value = _
      rw [DegreeCode.value_encode,hi,hβ]
  have hJ : Cardinal.mk J = ℵ₀ + α.card := by simp [J,Cardinal.mk_sum]
  exact (Cardinal.mk_le_of_surjective hf).trans_eq hJ

theorem local_covers_below_aleph (α : Ordinal.{u}) (θ m : Cardinal.{u})
    (hθ : ℵ₀ ≤ θ) (hα : α.card ≤ θ) (hm : ℵ₀ ≤ m) (hmκ : m < ℵ_ α)
    (hp : m ^ θ = m) (r : Cardinal.{u}) (hθr : θ ≤ r)
    (X : Type u) (hX : Cardinal.mk X ≤ m) : HasSmallCover X r m := by
  by_cases hr : Cardinal.mk X ≤ r
  · exact hasSmallCover_full hr (Cardinal.one_le_aleph0.trans hm)
  · have a := small_covers_of_aleph_index α θ r (Cardinal.mk X) hθ hα hθr
        (le_of_not_ge hr) (hX.trans_lt hmκ) X rfl
    exact hasSmallCover_mono ((Cardinal.power_le_power_right hX).trans_eq hp) a

variable {T : Type u} {r m : Cardinal.{u}}

/-- Every legal bag, used at the bottom. -/
def allLegalBags (U : Set T) (r : Cardinal.{u}) : Set (SmallSubset T r) :=
  {s | s.val ⊆ U}

theorem mk_allLegalBags_le (U : Set T) (hU : Cardinal.mk U ≤ m) (hm : ℵ₀ ≤ m)
    (hp : m ^ r = m) : Cardinal.mk (allLegalBags U r) ≤ m := by
  let f (s : allLegalBags U r) : SmallSubset U r := smallPreimage ⟨Subtype.val,Subtype.val_injective⟩ s.val
  have hf : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hx' : (⟨x,s.property hx⟩ : U) ∈ (f s).val := hx
      exact (congrArg (fun b : SmallSubset U r => b.val) h ▸ hx' : (⟨x,s.property hx⟩ : U) ∈ (f t).val)
    · intro hx
      have hx' : (⟨x,t.property hx⟩ : U) ∈ (f t).val := hx
      exact (congrArg (fun b : SmallSubset U r => b.val) h.symm ▸ hx' : (⟨x,t.property hx⟩ : U) ∈ (f s).val)
  exact ((Cardinal.mk_le_of_injective hf).trans ((Cardinal.mk_bounded_set_le U r).trans
    (Cardinal.power_le_power_right (max_le hU hm)))).trans_eq hp

structure CountedBags (T : Type u) (r m : Cardinal.{u}) where
  bank : Set (SmallSubset T r)
  count : Cardinal.mk bank ≤ m

theorem lift_cofinal_bags (U : Set T) (h : HasSmallCover U r m) :
    ∃ B : CountedBags T r m,
      (∀ s ∈ B.bank, s.val ⊆ U) ∧
      (∀ s ∈ allLegalBags U r, ∃ t ∈ B.bank, s.val ⊆ t.val) := by
  obtain ⟨C,hC,hcov⟩ := h
  let incl : U ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  let f : SmallSubset U r → SmallSubset T r := smallImage incl
  refine ⟨⟨f '' C,Cardinal.mk_image_le.trans hC⟩,?_,?_⟩
  · rintro _ ⟨c,_,rfl⟩ _ ⟨x,_,rfl⟩
    exact x.property
  · intro s hs
    obtain ⟨t,ht,hts⟩ := hcov (smallPreimage incl s)
    refine ⟨f t,⟨t,ht,rfl⟩,fun x hx => ?_⟩
    exact ⟨⟨x,hs hx⟩,hts hx,rfl⟩

variable {N : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)

/-- Rank-wise entry bank, with exact bottom and cofinal higher bags.
Legality is interpreted using *this very bank* at every smaller slot. -/
structure EntryCatalogue (b m : Cardinal.{u}) where
  atRank : ∀ r : DegreeCode κ, CountedBags (D.Token r) r.value m
  legal : ∀ r s, s ∈ (atRank r).bank →
    s.val ⊆ LegalToken D b r (fun t _ => (atRank t).bank)
  cover : ∀ r, θ ≤ r.value → r.value < b →
    ∀ s ∈ allLegalBags (LegalToken D b r (fun t _ => (atRank t).bank)) r.value,
      ∃ t ∈ (atRank r).bank, s.val ⊆ t.val
  exact_bottom : ∀ r, r.value = θ → θ < b →
    ∀ s ∈ allLegalBags (LegalToken D b r (fun t _ => (atRank t).bank)) r.value, s ∈ (atRank r).bank

/-- One recursion step; above the first rank a small-cover family suffices.
The large cardinal m is not the retention budget b. -/
def catalogueStep (b m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ m)
    (hRank : Cardinal.mk (DegreeCode κ) ≤ θ) (hp : m ^ θ = m)
    (hLocal : ∀ r, θ ≤ r → ∀ X : Type u, Cardinal.mk X ≤ m → HasSmallCover X r m)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CountedBags (D.Token s) s.value m) :
    CountedBags (D.Token r) r.value m := by
  classical
  let U := LegalToken D b r (fun s h => (low s h).bank)
  have hU : Cardinal.mk U ≤ m := mk_legalToken_le D b r _ m hm hN hRank hp (fun s h => (low s h).count)
  exact if hLower : θ ≤ r.value then
    if hBottom : r.value = θ then
      ⟨allLegalBags U r.value,mk_allLegalBags_le U hU hm (hBottom.symm ▸ hp)⟩
    else (lift_cofinal_bags U (hLocal r.value hLower U hU)).choose
  else ⟨∅,by simp⟩

theorem catalogueStep_spec (b m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ m)
    (hRank : Cardinal.mk (DegreeCode κ) ≤ θ) (hp : m ^ θ = m)
    (hLocal : ∀ r, θ ≤ r → ∀ X : Type u, Cardinal.mk X ≤ m → HasSmallCover X r m)
    (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → CountedBags (D.Token s) s.value m) :
    let U := LegalToken D b r (fun s h => (low s h).bank)
    let B := (catalogueStep D b m hm hN hRank hp hLocal r low).bank
    (∀ s ∈ B, s.val ⊆ U) ∧
    (θ ≤ r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ B, s.val ⊆ t.val) ∧
    (r.value = θ → ∀ s ∈ allLegalBags U r.value, s ∈ B) := by
  classical
  dsimp only [catalogueStep]
  by_cases hr : θ ≤ r.value
  · by_cases he : r.value = θ
    · simp only [dite_eq_left hr,dite_eq_left he]
      exact ⟨fun _ hs => hs,fun _ s hs => ⟨s,hs,Set.Subset.rfl⟩,fun _ _ hs => hs⟩
    · simp only [dite_eq_left hr,dite_eq_right he]
      let U := LegalToken D b r (fun s h => (low s h).bank)
      have hU : Cardinal.mk U ≤ m := mk_legalToken_le D b r _ m hm hN hRank hp (fun s h => (low s h).count)
      have hs := (lift_cofinal_bags U (hLocal r.value hr U hU)).choose_spec
      exact ⟨hs.1,fun _ => hs.2,fun h => (he h).elim⟩
  · simp only [dite_eq_right hr]
    exact ⟨fun s hs => (Set.notMem_empty s hs).elim,fun h => (hr h).elim,
      fun h => (hr h.ge).elim⟩

/-- Actual recursively counted catalogues, not a presumed name-budget
hypothesis. This is the full exact-bottom branch (including small power). -/
def buildEntryCatalogue (b m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ m)
    (hRank : Cardinal.mk (DegreeCode κ) ≤ θ) (hp : m ^ θ = m)
    (hLocal : ∀ r, θ ≤ r → ∀ X : Type u, Cardinal.mk X ≤ m → HasSmallCover X r m) :
    EntryCatalogue D b m := by
  let step := catalogueStep D b m hm hN hRank hp hLocal
  let F (r : DegreeCode κ) := LabeledNameGraph.tokenWF.fix step r
  have hStep (r : DegreeCode κ) : F r = step r (fun s _ => F s) :=
    WellFounded.fix_eq _ _ _
  have H (r : DegreeCode κ) := catalogueStep_spec D b m hm hN hRank hp hLocal r (fun s _ => F s)
  have S (r : DegreeCode κ) :
      let U := LegalToken D b r (fun s _ => (F s).bank)
      let B := (F r).bank
      (∀ s ∈ B, s.val ⊆ U) ∧
      (θ ≤ r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ B, s.val ⊆ t.val) ∧
      (r.value = θ → ∀ s ∈ allLegalBags U r.value, s ∈ B) := by
    let U := LegalToken D b r (fun s _ => (F s).bank)
    change (fun B : Set (SmallSubset (D.Token r) r.value) =>
      (∀ s ∈ B, s.val ⊆ U) ∧
      (θ ≤ r.value → ∀ s ∈ allLegalBags U r.value, ∃ t ∈ B, s.val ⊆ t.val) ∧
      (r.value = θ → ∀ s ∈ allLegalBags U r.value, s ∈ B)) (F r).bank
    exact (congrArg (fun q : CountedBags (D.Token r) r.value m => q.bank) (hStep r)).symm ▸ H r
  exact ⟨F,fun r => (S r).1,fun r hr _ => (S r).2.1 hr,fun r hr _ => (S r).2.2 hr⟩

end
#print axioms mk_degreeCode_aleph_le
#print axioms buildEntryCatalogue
end IU.ValencyUpper

