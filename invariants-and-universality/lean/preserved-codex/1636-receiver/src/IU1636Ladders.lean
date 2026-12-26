import IU1636GroundGuess
import IU1636Guess
import UniFSigma1633

/-! A single Boolean interpretation of guessing for §§16.3.5 and 16.3.3.
The witnesses are the very same ground ladders, indexed by κ. -/
namespace IU.Model1636

open scoped Cardinal
open Order EastonGround EastonBV EastonBV.Name IU.Root.Ch17.JointGroups
open DeltaCount (Stage)

variable {κ ν : Cardinal.{0}}

/-- The unboundedness and limit closure terms of 'LockedRows.clubValue',
with values in an arbitrary complete Boolean algebra. -/
def clubTruth {B X : Type} [CompleteBooleanAlgebra B] [LinearOrder X] (f : X → B) : B :=
  (⨅ a : X, ⨆ z : Set.Ioi a, f z.val) ⊓
  (⨅ z : {z : X // IsSuccLimit z},
    ((⨅ a : Set.Iio z.val, ⨆ x : {x : X // a.val < x ∧ x < z.val}, f x.val) ⇨ f z.val))

theorem clubTruth_ro {P X : Type} [Preorder P] [LinearOrder X] (f : X → PosetRO P) :
    clubTruth f = LockedRows.clubValue f := rfl

/-- Every W-name for a club contains a whole ladder on the Boolean
region where the name satisfies the club predicate. -/
def GuessTruth (B : Type) [CompleteBooleanAlgebra B] {κ ν : Cardinal.{0}}
    (L : IntervalLadderSystem κ ν) : Prop :=
  ∀ C : Name B,
    let f := fun z : Stage κ => mem (check (ordLabel κ.ord z)) C
    clubTruth f ≤ ⨆ i, ⨅ j, f (L.ladder i j)

/-- Reindex the original set D by the ground enumeration. -/
theorem guess_from_positive {P : Type} [Preorder P] [Nonempty P]
    {D : Set (Stage ν → Stage κ)} (h : IU1635.Guesses P κ ν D) :
    ∃ L : IntervalLadderSystem κ ν, GuessTruth (PosetRO P) L := by
  obtain ⟨L, e, he⟩ := ground_guess_enumerated h
  refine ⟨L, fun C => ?_⟩
  refine (h.2.2 C).trans (iSup_le fun s => ?_)
  obtain ⟨i, rfl⟩ := e.surjective s
  apply le_iSup_of_le i
  rw [he i]

theorem ordinal_limit_to_stage {x : Stage κ} (hx : IsSuccLimit (x : Ordinal.{0})) :
    IsSuccLimit x := by
  let i : Set.Iio κ.ord <i Ordinal.{0} := PrincipalSeg.ofElement (· < ·) κ.ord
  apply Ordinal.ToType.mk.symm.toInitialSeg.isSuccLimit_apply_iff.mp
  exact i.isSuccLimit_apply_iff.mp hx

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Any condition forces its own local club to contain a single ground
ladder, simultaneously at every position. -/
private theorem localize_ladder (hκ : κ.IsRegular) (huc : ℵ₀ < κ)
    (L : IntervalLadderSystem κ ν)
    (hccc : ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → A.Countable)
    (p : B) (E : IntervalOrdinal κ → B)
    (hu : ∀ x, p ≤ ⨆ y, ⨆ _ : x < y, E y)
    (hc : ∀ δ : IntervalOrdinal κ, IsSuccLimit (δ : Ordinal.{0}) →
      p ⊓ (⨅ x, ⨅ _ : x < δ, ⨆ y, ⨆ _ : x < y, ⨆ _ : y < δ, E y) ≤ E δ) :
    ∃ i, ∀ j, p ≤ E (L.ladder i j) := by
  let := Cardinal.noMaxOrder hκ.1
  let E' := fun y => E y ⊔ pᶜ
  have he (y) : p ⊓ E' y = p ⊓ E y := by
    rw [show E' y = E y ⊔ pᶜ from rfl, inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
  have hu' (x) : (⨆ y, ⨆ _ : x < y, E' y) = ⊤ := by
    obtain ⟨y, hxy⟩ := exists_gt x
    apply eq_top_iff.mpr
    rw [← sup_compl_eq_top (x := p)]
    exact sup_le ((hu x).trans (iSup_mono fun _ => iSup_mono fun _ => le_sup_left))
      (le_iSup_of_le y (le_iSup_of_le hxy le_sup_right))
  have hc' (δ : IntervalOrdinal κ) (hδ : IsSuccLimit (δ : Ordinal.{0})) :
      (⨅ x, ⨅ _ : x < δ, ⨆ y, ⨆ _ : x < y, ⨆ _ : y < δ, E' y) ≤ E' δ := by
    unfold E'
    rw [← sdiff_le_iff', sdiff_eq, compl_compl, inf_comm]
    refine le_trans ?_ (hc δ hδ)
    refine le_inf inf_le_left (le_iInf fun x => le_iInf fun hx => ?_)
    refine (inf_le_inf_left p ((iInf_le _ x).trans (iInf_le _ hx))).trans ?_
    rw [inf_iSup_eq]
    refine iSup_mono fun y => ?_
    rw [inf_iSup_eq]
    refine iSup_mono fun _ => ?_
    rw [inf_iSup_eq]
    exact iSup_mono fun _ => (he y).le.trans inf_le_right
  obtain ⟨i, hi⟩ := ccc_preserves_guessing hκ huc L hccc E' hu' hc'
  refine ⟨i, fun j => ?_⟩
  have h := he (L.ladder i j)
  rw [hi j, inf_top_eq] at h
  exact h.le.trans inf_le_right

/-- In the ccc extension the same ladder family still guesses every
club. Applying the local lemma to the exact club value avoids any
assumption that the name is a club on the entire algebra. -/
theorem guess_after_ccc (hκ : κ.IsRegular) (hu : ℵ₀ < κ)
    (L : IntervalLadderSystem κ ν) (hc : IU1631.CCC B) : GuessTruth B L := by
  intro C
  let f := fun z : Stage κ => mem (check (ordLabel κ.ord z)) C
  let p := clubTruth f
  have hccc : ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → A.Countable :=
    fun A hA hd => hc A ⟨hA, fun _ ha _ hb h => hd ha hb h⟩
  have hub (x : Stage κ) : p ≤ ⨆ y, ⨆ _ : x < y, f y := by
    refine (inf_le_left.trans (iInf_le _ x)).trans (iSup_le fun y => ?_)
    exact le_iSup_of_le y.val (le_iSup_of_le y.property le_rfl)
  have hclosed (δ : Stage κ) (hδ : IsSuccLimit (δ : Ordinal.{0})) :
      p ⊓ (⨅ x, ⨅ _ : x < δ, ⨆ y, ⨆ _ : x < y, ⨆ _ : y < δ, f y) ≤ f δ := by
    have hz : p ≤ (⨅ a : Set.Iio δ, ⨆ y : {y : Stage κ // a.val < y ∧ y < δ}, f y.val) ⇨ f δ :=
      inf_le_right.trans (iInf_le _ (⟨δ, ordinal_limit_to_stage hδ⟩ : {z : Stage κ // IsSuccLimit z}))
    refine le_trans (inf_le_inf_left p ?_) (le_himp_iff.mp hz)
    refine le_iInf fun a => (iInf_le _ a.val).trans ((iInf_le _ a.property).trans ?_)
    refine iSup_le fun y => iSup_le fun hy => iSup_le fun hyδ => ?_
    exact le_iSup_of_le ⟨y, hy, hyδ⟩ le_rfl
  obtain ⟨i, hi⟩ := localize_ladder hκ hu L hccc p f hub hclosed
  exact le_iSup_of_le i (le_iInf hi)

#print axioms clubTruth_ro
#print axioms guess_from_positive
#print axioms ordinal_limit_to_stage
#print axioms guess_after_ccc
end IU.Model1636
