import IU1637NamedSupports
import IU1637NamedTruth

/-!
# §16.3.7 for arbitrary named sets of binary hosts

TeX 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, lines 3429–3456.
The unchanged Boolean receiver is IU1637.omitted_coordinate_and_add.
For each individual host the general input asks only for an interpretation
on the given Boolean piece. The Add statement has no support hypotheses.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal Order Set EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {ρ lam κ θ μ : Cardinal.{u}}
  {W : Words P ρ θ} {b : PosetRO P} {M : Name (PosetRO P)}

def NamedLower (P : Type u) [Preorder P] (θ κ lam μ : Cardinal.{u}) : Prop :=
  GroundWordCover θ κ lam (Carrier μ) ∧ cover θ κ lam ≤ μ ∧
    (cardinalCollapseTruth (cover θ κ lam) : PosetRO P) = ⊥

theorem lower_ordinal (h : Lower P θ κ lam (Carrier μ)) : NamedLower P θ κ lam μ :=
  ⟨h.1,h.2.1.trans_eq (mk_ord_toType μ),h.2.2⟩

theorem below_positive (hb : ⊥ < b) : ∃ p : P, condition p ≤ b := by
  by_contra hn
  exact hb.not_ge (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim)

/-- The enumerated entries are total names for binary relations. These
same entries have the named support witnesses and cover on the original b. -/
theorem normalized_cover (hκ : ℵ₀ ≤ κ) (hb : ⊥ < b)
    (hs : NamedSupports κ b W M) (hc : b ≤ namedCovers lam κ μ M) :
    ∃ L, Indexing μ b M L ∧ coversOn lam b (tables κ μ L) ∧
      ∃ S : Carrier μ → Set (Word ρ θ), ∀ i : Carrier μ,
        valid κ (Raw.read L i) = ⊤ ∧ NamedRetention κ W (Raw.read L i) (S i) ∧
        Retention W (tables κ μ L i) (S i) := by
  have hf := hc.trans inf_le_left
  obtain ⟨L,hL,S,hr⟩ := supported_index hb hf hs
  exact ⟨L,hL,(named_iff_on hκ hf hL).mp hc,S,fun i =>
    ⟨(hr i).1,(hr i).2,(named_retention_iff hκ).mp (hr i).2⟩⟩

/-- Named support for Add is a consequence of the public hypotheses.
This also applies to names that are members only on the given piece. -/
theorem add_named_supports (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ)
    (hpow : ρ ^< ρ = ρ) (b : PosetRO (AddPoset ρ θ)) (M : Name (PosetRO (AddPoset ρ θ))) :
    NamedSupports κ b (addWords (columns hρ.aleph0_le h)) M := by
  have hκ := ((hρ.aleph0_le.trans (lt_succ ρ).le).trans h.repeats).trans h.guest
  intro X hv _
  obtain ⟨S,_,_,hr⟩ := add_fixed_supports hρ h hpow.le
    (fun _ : PUnit.{u+1} => matrix κ X)
  exact ⟨S PUnit.unit,(host_on_iff (le_top.trans hv.ge)).mpr
    ⟨X,hv,le_top.trans (beq_refl _).ge,(named_retention_iff hκ).mpr (hr PUnit.unit)⟩⟩

/-- Both printed conclusions at every nonzero Boolean condition. -/
theorem named_omitted_coordinate_and_add (ρ lam κ θ : Cardinal.{u})
    (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) :
    (∀ (P : Type u) [Preorder P], Preserves P →
      ∀ (W : Words P ρ θ) (μ : Cardinal.{u}) (b : PosetRO P) (M : Name (PosetRO P)),
        ⊥ < b → NamedSupports κ b W M → b ≤ namedCovers lam κ μ M →
          NamedLower P θ κ lam μ) ∧
    (ρ ^< ρ = ρ →
      ∀ (μ : Cardinal.{u}) (b : PosetRO (AddPoset ρ θ)) (M : Name (PosetRO (AddPoset ρ θ))),
        ⊥ < b → b ≤ namedCovers lam κ μ M → NamedLower (AddPoset ρ θ) θ κ lam μ) := by
  have hκ := ((hρ.aleph0_le.trans (lt_succ ρ).le).trans h.repeats).trans h.guest
  obtain ⟨general,add⟩ := IU1637.omitted_coordinate_and_add ρ lam κ θ
  constructor
  · intro P _ hp W μ b M hb hs hc
    obtain ⟨L,_,hc',S,hS⟩ := normalized_cover hκ hb hs hc
    obtain ⟨p,hp'⟩ := below_positive hb
    exact lower_ordinal (general P hρ h hp W (Carrier μ) (tables κ μ L)
      (fun i => ⟨S i,(hS i).2.2⟩) p (fun A => hp'.trans (hc' A)))
  · intro hpow μ b M hb hc
    obtain ⟨L,_,hc',_⟩ := normalized_cover hκ hb (add_named_supports hρ h hpow b M) hc
    obtain ⟨p,hp⟩ := below_positive hb
    exact lower_ordinal (add hρ h hpow (Carrier μ) (tables κ μ L) p
      (fun A => hp.trans (hc' A)))

/-- With the support hypothesis for every host name, the entire existential
truth value for a smaller covering family is zero. -/
theorem named_below (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ) (hp : Preserves P)
    (W : Words P ρ θ)
    (hs : ∀ X : Name (PosetRO P), valid κ X = ⊤ → ∃ S, NamedRetention κ W X S)
    (hlt : μ < cover θ κ lam) : familyTruth P lam κ μ = ⊥ := by
  refine bot_unique (iSup_le fun M => ?_)
  by_contra hn
  have hb := lt_of_le_not_ge bot_le hn
  have hh : NamedSupports κ (namedCovers lam κ μ M) W M := by
    intro X hx _
    obtain ⟨S,hr⟩ := hs X hx
    exact ⟨S,(host_on_iff (le_top.trans hx.ge)).mpr
      ⟨X,hx,le_top.trans (beq_refl _).ge,hr⟩⟩
  exact hlt.not_ge ((named_omitted_coordinate_and_add ρ lam κ θ hρ h).1
    P hp W μ _ M hb hh le_rfl).2.1

theorem add_named_below (hρ : ρ.IsRegular) (h : Radii ρ lam κ θ)
    (hpow : ρ ^< ρ = ρ) (hlt : μ < cover θ κ lam) :
    familyTruth (AddPoset ρ θ) lam κ μ = ⊥ := by
  refine bot_unique (iSup_le fun M => ?_)
  by_contra hn
  exact hlt.not_ge ((named_omitted_coordinate_and_add ρ lam κ θ hρ h).2
    hpow μ _ M (lt_of_le_not_ge bot_le hn) le_rfl).2.1

end IU1637.Normal
