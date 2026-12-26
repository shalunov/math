import IU1637Quotient
import IU1637Ground
import IU1637Request

/-!
# The omitted-coordinate argument for arbitrary complete subforcings

A host index and one probe map work on a common refinement. A separate
row image can then be decided for each requested word. There is no joint
decision of the entire row map in the ground model.
-/
set_option autoImplicit false
set_option warningAsError true

universe u
namespace IU1637
open Cardinal Order Set EastonGround IU1637Cohen
variable {P : Type u} [Preorder P] {ρ lam κ θ : Cardinal.{u}} {M : Type u}
variable {W : Words P ρ θ} {S : Set (Word ρ θ)} {Q : Set P}
variable {H : Table P κ} {G : Labels P ρ κ}

/-- A retained decision is impossible to match on the two variants.
Here t is a single probe and a is its retained trace value. -/
theorem split_contradiction {p₀ p₁ : P} {q : Q} (hQ : Complete Q)
    (hr₀ : Reduces Q q p₀) (hr₁ : Reduces Q q p₁) {t a : PosetRO P}
    (ha : Readable Q a) (h₀ : condition p₀ ≤ tᶜ) (h₁ : condition p₁ ≤ t)
    (e₀ : condition p₀ ≤ LockedRows.biimp t a)
    (e₁ : condition p₁ ≤ LockedRows.biimp t a) : False := by
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨s, hs, hpos | hneg⟩ := decide_below b q
  · obtain ⟨v, hvs, hv₀⟩ := hr₀ s hs
    have hb := (condition_mono hvs).trans (interpret_at hpos)
    have ht := (le_inf ((condition_mono hv₀)) hb).trans
      (le_himp_iff.mp (e₀.trans inf_le_right))
    have hd := le_inf ht ((condition_mono hv₀).trans h₀)
    rw [inf_compl_eq_bot] at hd
    exact condition_nonzero v (bot_unique hd)
  · obtain ⟨v, hvs, hv₁⟩ := hr₁ s hs
    have hb := (condition_mono hvs).trans (interpret_at hneg)
    rw [interpret_compl hQ] at hb
    have ht := (condition_mono hv₁).trans h₁
    have ha := (le_inf (condition_mono hv₁) ht).trans (le_himp_iff.mp (e₁.trans inf_le_left))
    have hd := le_inf ha hb
    rw [inf_compl_eq_bot] at hd
    exact condition_nonzero v (bot_unique hd)

/-- Eliminate the full Boolean existential over all ordinal row images.
The same vanishing holds for its possibility in the retained extension. -/
theorem omitted_eludes (hQ : Complete Q) (hH : ∀ k l, Readable Q (H k l))
    (hG : ∀ r l, Readable Q (G.cell r l)) (hs : Split W S Q)
    {y : Carrier θ} {j : Carrier (succ ρ)} (hout : (y, j) ∉ S) :
    Eludes Q (W y j) H G := by
  have hn : appears (W y j) H G = ⊥ := by
    apply bot_unique
    intro p hp
    obtain ⟨t, _, k, hk⟩ := condition_choose
      ((condition_le_iff p (appears (W y j) H G)).mpr hp)
    obtain ⟨r, p₀, p₁, h₀, h₁, hb₀, hb₁, q, hr₀, hr₁⟩ := hs y j hout t
    have e := hk.trans (iInf_le _ r)
    exact (split_contradiction hQ hr₀ hr₁ (readable_trace hQ hH hG k r)
      hb₀ hb₁ ((condition_mono h₀).trans e) ((condition_mono h₁).trans e)).elim
  exact ⟨hn, bot_unique ((quotient_adjunction hQ _ _).mpr (hn.le.trans bot_le))⟩

/-- One retained condition keeps both opposite decisions possible in
the quotient and excludes every row for the entire fixed probe map. -/
theorem common_quotient_condition (hQ : Complete Q) (hH : ∀ k l, Readable Q (H k l))
    (hG : ∀ r l, Readable Q (G.cell r l)) (hs : Split W S Q)
    {y : Carrier θ} {j : Carrier (succ ρ)} (hout : (y, j) ∉ S) (p : P) :
    ∃ q : Q, ∃ r, ∃ p₀ p₁ : P, p₀ ≤ p ∧ p₁ ≤ p ∧
      condition p₀ ≤ (W y j r)ᶜ ∧ condition p₁ ≤ W y j r ∧
      condition q ≤ quotientPossible Q (condition p₀) ∧
      condition q ≤ quotientPossible Q (condition p₁) ∧
      condition q ≤ (quotientPossible Q (appears (W y j) H G))ᶜ := by
  obtain ⟨r, p₀, p₁, h₀, h₁, hb₀, hb₁, q, hr₀, hr₁⟩ := hs y j hout p
  refine ⟨q, r, p₀, p₁, h₀, h₁, hb₀, hb₁, (quotient_condition hQ q p₀).mpr hr₀,
    (quotient_condition hQ q p₁).mpr hr₁, ?_⟩
  rw [(omitted_eludes hQ hH hG hs hout).2, compl_bot]
  exact le_top

/-- For one chosen map, the same enlargement and the same complete order
work for all omitted words. -/
theorem retained_elusion (h : Retention W H S) (G : Labels P ρ κ) :
    ∃ U : Set (Word ρ θ), #U ≤ ρ ∧ ∃ D : Set P, Complete D ∧
      (∀ k l, Readable D (H k l)) ∧ (∀ r l, Readable D (G.cell r l)) ∧
      Split W (S ∪ U) D ∧
      ∀ y j, (y, j) ∉ S ∪ U → Eludes D (W y j) H G := by
  obtain ⟨_, _, _, _, extend⟩ := h.host
  obtain ⟨U, hu, D, _, hd, hh, hg, hs⟩ := extend G
  exact ⟨U, hu, D, hd, hh, hg, hs, fun _ _ hout => omitted_eludes hd hh hg hs hout⟩

/-- The supports have already been fixed before T is quantified. -/
theorem requests_retained (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ)
    (W : Words P ρ θ) (A : M → Table P κ) (S : M → Set (Word ρ θ))
    (hS : ∀ m, Retention W (A m) (S m)) (p : P) (hc : Covers lam p A) :
    ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, ∃ U : Set (Word ρ θ),
      #U ≤ ρ ∧ ∀ y ∈ T, ∀ j : Carrier (succ ρ), (y, j) ∈ S m ∪ U := by
  intro T hT
  obtain ⟨q, _, m, G, hit⟩ := choose_request hρ h W A p hc T hT
  obtain ⟨U, hu, _, _, _, _, _, eludes⟩ := retained_elusion (hS m) G
  refine ⟨m, U, hu, ?_⟩
  intro y hy j
  by_contra hout
  exact condition_nonzero q (bot_unique ((hit y hy j).trans (eludes y j hout).1.le))

theorem fixed_ground_cover (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ)
    (W : Words P ρ θ) (A : M → Table P κ) (S : M → Set (Word ρ θ))
    (hS : ∀ m, Retention W (A m) (S m)) (p : P) (hc : Covers lam p A) :
    (∀ m, #(Prod.fst '' S m) ≤ κ) ∧
      ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, T ⊆ Prod.fst '' S m :=
  ⟨fun m => mk_image_le.trans (hS m).small,
    project_cover_fixed S (fun m => (hS m).small) (requests_retained hρ h W A S hS p hc)⟩

/-- General printed lemma. The cardinal statement includes noncollapse
of the old least cost, even in the endpoint case where that cost is one. -/
theorem omitted_coordinate (P : Type u) [Preorder P] (ρ lam κ θ : Cardinal.{u}) :
    OmittedCoordinate P ρ lam κ θ := by
  intro hρ h hp W M A supports p hc
  choose S hS using supports
  have hg : GroundWordCover θ κ lam M :=
    ⟨fun m => Prod.fst '' S m, fixed_ground_cover hρ.aleph0_le h W A S hS p hc⟩
  refine ⟨hg, cover_le hg, ?_⟩
  rcases cover_cases hρ.aleph0_le h with he | hinf
  · rw [he]
    exact cardinalCollapseTruth_one
  · exact hp _ hinf

end IU1637
