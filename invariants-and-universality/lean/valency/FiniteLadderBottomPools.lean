module

public import FiniteLadderNameBanks

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root
noncomputable section
variable {N : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)

theorem mk_legalToken_le_finite (b : Cardinal.{u}) (r : DegreeCode κ)
    (low : ∀ s : DegreeCode κ, s.value < r.value → Set (SmallSubset (D.Token s) s.value))
    (m : Cardinal.{u}) (hm : ℵ₀ ≤ m)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ m)
    (hFinite : ∀ z, Cardinal.mk (D.PrefixSlots z r) < ℵ₀)
    (hLow : ∀ s h, Cardinal.mk (low s h) ≤ m) :
    Cardinal.mk (LegalToken D b r low) ≤ m := by
  let Z := {z : {z : N // D.g z < r.value} // D.entry z.val = b}
  let Y (z : Z) := ∀ s : D.PrefixSlots z.val.val r, low s.val s.property.2
  let W := {z : N // D.entry z ≤ b} ⊕ (Σ z : Z, Y z)
  let f : W → LegalToken D b r low := fun q => match q with
    | Sum.inl z => ⟨D.nameToken r z.val,(nameToken_legal D b r low z.val).mpr z.property⟩
    | Sum.inr ⟨z,h⟩ =>
      ⟨(D.tokenEquiv r).symm (Sum.inr ⟨z.val,fun s => (h s).val⟩),by
        change TokenLegalStep D b r low (D.tokenEquiv r ((D.tokenEquiv r).symm
            (Sum.inr ⟨z.val,fun s => (h s).val⟩)))
        exact (congrArg (TokenLegalStep D b r low) ((D.tokenEquiv r).apply_symm_apply _)).mpr
          ⟨z.property,fun s => (h s).property⟩⟩
  have hf : Function.Surjective f := by
    intro t
    have ht := t.property
    change TokenLegalStep D b r low (D.tokenEquiv r t.val) at ht
    cases h : D.tokenEquiv r t.val with
    | inl z =>
      rw [h] at ht
      change D.entry z ≤ b at ht
      refine ⟨Sum.inl ⟨z,ht⟩,Subtype.ext ?_⟩
      exact (congrArg (D.tokenEquiv r).symm h.symm).trans ((D.tokenEquiv r).symm_apply_apply t.val)
    | inr p =>
      rcases p with ⟨z,av⟩
      rw [h] at ht
      change D.entry z.val = b ∧ ∀ s, av s ∈ low s.val s.property.2 at ht
      refine ⟨Sum.inr ⟨⟨z,ht.1⟩,fun s => ⟨av s,ht.2 s⟩⟩,Subtype.ext ?_⟩
      exact (congrArg (D.tokenEquiv r).symm h.symm).trans ((D.tokenEquiv r).symm_apply_apply t.val)
  have hZ : Cardinal.mk Z ≤ m := by
    let f (z : Z) : {z : N // D.entry z ≤ b} := ⟨z.val.val,z.property.le⟩
    exact (Cardinal.mk_le_of_injective (f := f) (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun z : {z : N // D.entry z ≤ b} => z.val) h)))).trans hN
  have hY (z : Z) : Cardinal.mk (Y z) ≤ m :=
    mk_pi_le_finite_budget hm (hFinite z.val.val) (fun s => hLow s.val s.property.2)
  have hSigma : Cardinal.mk (Σ z : Z, Y z) ≤ m := by
    rw [Cardinal.mk_sigma]
    exact ((Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul' hZ (ciSup_le' hY))).trans_eq
      (Cardinal.mul_eq_self hm)
  refine (Cardinal.mk_le_of_surjective hf).trans ?_
  change Cardinal.mk ({z : N // D.entry z ≤ b} ⊕ (Σ z : Z, Y z)) ≤ m
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hN hSigma).trans_eq (Cardinal.add_eq_self hm)


/-- Both indices used in actual prefix-list cardinal counting are finite
on θ^(+ω), independently of the value of 2^θ. -/
theorem prefixSlots_finite (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ)
    (z : N) (r : DegreeCode κ) (hr : θ ≤ r.value) :
    Cardinal.mk (D.PrefixSlots z r) < ℵ₀ :=
  finite_entries_below_of_ladder (fun s : D.PrefixSlots z r => s.val.value)
    (fun _ _ h => Subtype.ext (DegreeCode.value_injective h)) hSup
    (fun s => (le_max_left _ _).trans s.property.1) (fun s => s.property.2.le) hr r.value_lt

theorem profileSlots_finite (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) (z : N) :
    Cardinal.mk (profileSlots D z) < ℵ₀ :=
  finite_entries_below_of_ladder (fun s : profileSlots D z => s.val.value)
    (fun _ _ h => Subtype.ext (DegreeCode.value_injective h)) hSup
    (fun s => (le_max_left _ _).trans s.property.1) (fun s => s.property.2.le)
    (D.theta_lt_entry z).le (D.entry_lt_cap z)

def bottomRank : DegreeCode κ := DegreeCode.encode κ θ D.theta_lt_cap

@[simp] theorem bottomRank_value : (bottomRank D).value = θ :=
  DegreeCode.value_encode _ _ _

theorem eq_bottomRank {r : DegreeCode κ} (hr : r.value = θ) : r = bottomRank D :=
  DegreeCode.value_injective (hr.trans (bottomRank_value D).symm)

def bottomTokenPool (b : Cardinal.{u}) : Set (D.Token (bottomRank D)) :=
  D.nameToken (bottomRank D) '' {x : N | D.entry x ≤ b}

/-- At θ no smaller g exists: the allowed bottom tokens are exactly the
first-sort names through this entry, regardless of all lower banks. -/
theorem bottomTokens_eq (b : Cardinal.{u})
    (low : ∀ s : DegreeCode κ, s.value < (bottomRank D).value → Set (SmallSubset (D.Token s) s.value)) :
    LegalToken D b (bottomRank D) low = bottomTokenPool D b := by
  ext t
  constructor
  · intro ht
    change TokenLegalStep D b (bottomRank D) low (D.tokenEquiv (bottomRank D) t) at ht
    cases h : D.tokenEquiv (bottomRank D) t with
    | inl z =>
      rw [h] at ht
      exact ⟨z,ht,(congrArg (D.tokenEquiv (bottomRank D)).symm h.symm).trans
        ((D.tokenEquiv (bottomRank D)).symm_apply_apply t)⟩
    | inr p =>
      have hg := p.1.property
      exact ((hg.trans_eq (bottomRank_value D)).not_ge (le_max_left _ _)).elim
  · rintro ⟨z,hz,rfl⟩
    exact (nameToken_legal D b (bottomRank D) low z).mpr hz

/-- The exact bottom bags themselves, to be numbered in 2^θ and thinned
by the already checked bounded-union menu theorem. -/
def ExactBottomPool (b : Cardinal.{u}) : Set (SmallSubset (D.Token (bottomRank D)) (bottomRank D).value) :=
  allLegalBags (bottomTokenPool D b) (bottomRank D).value

theorem finiteLadder_bottom_pool_le (b : Cardinal.{u}) (hθ : ℵ₀ ≤ θ)
    (hN : Cardinal.mk {z : N | D.entry z ≤ b} ≤ b)
    (hbK : b ≤ (2 : Cardinal.{u}) ^ θ) :
    Cardinal.mk (ExactBottomPool D b) ≤ (2 : Cardinal.{u}) ^ θ := by
  have hKm : ℵ₀ ≤ (2 : Cardinal.{u}) ^ θ := hθ.trans (Cardinal.cantor θ).le
  have hKpow : ((2 : Cardinal.{u}) ^ θ) ^ (bottomRank D).value = (2 : Cardinal.{u}) ^ θ := by
    rw [bottomRank_value,← Cardinal.power_mul,Cardinal.mul_eq_self hθ]
  exact mk_allLegalBags_le _ (Cardinal.mk_image_le.trans (hN.trans hbK)) hKm hKpow

/-- A full finite-ladder successor tail, with each bottom pool of size K
or less, is covered by the same E_θ(κ,κ) budget. The coordinate types can
be different; inject them first into a common carrier of size K. -/
theorem large_continuum_independent_menus
    (κ θ k q : Cardinal.{u}) (hκ : κ.IsSingular) (hk : k < κ) (hθ : ℵ₀ ≤ θ) (hθk : θ ≤ k)
    (hSup : (⨆ i : ULift.{u} ℕ, ladderCard θ i.down) = κ) (hLarge : κ < (2 : Cardinal.{u}) ^ θ)
    (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ θ)
    (X : SuccessorEntry κ k → Type u)
    (hX : ∀ j, Cardinal.mk (X j) ≤ (2 : Cardinal.{u}) ^ θ)
    (hGlobal : GlobalSubsetCover Z κ κ q) :
    IndependentMenuCover X entryScale q := by
  have hI := mk_ladder_entry_le_aleph0 hSup hθk
  have he := finite_successor_reals_menu_equality θ κ κ q Z (SuccessorEntry κ k) entryScale
    hθ hZ le_rfl hI (fun j => hθk.trans j.property.1) (fun j => j.val.value_lt.le) hSup
    (successor_tail_iSup hκ hk) (fun h => (h.not_ge hLarge.le).elim)
  have hInd := (independent_const_menu_iff hκ.aleph0_le (hI.trans hκ.aleph0_le)
    (fun (j : SuccessorEntry κ k) => j.val.value_lt.le)).mpr (he.mpr hGlobal)
  exact independent_menu_cover_of_card_le (fun j => (hX j).trans_eq hZ.symm) hInd

end
#print axioms finiteLadder_bottom_pool_le
#print axioms large_continuum_independent_menus
end IU.ValencyUpper

