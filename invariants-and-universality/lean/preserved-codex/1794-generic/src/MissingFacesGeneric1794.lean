import ExtensionFaces1794

/-! The face theorem for actual generic filters. A shorter ordinal may
have collapsed. It is tested at its ordinal length, not its old cardinal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
open scoped Ordinal
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}

theorem continuum_recode (hk : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G (Cantor B) κ →
      ∀ (S : IU1631.System.{u}) (τ : Ordinal.{u}),
        G.holds (outputTruth S κ (Cantor B) τ) ↔ G.holds (S.listTruth B κ τ) := by
  have h : ∀ᶠ M in club, ∀ f : Color κ → Name B, Own M f → ∀ G : Generic M B,
      G.holds (bij (Cantor B) f) ↔ Enumerates G (Cantor B) f :=
    diagonal (fun f => truth_bij _ f)
  filter_upwards [h] with M hm G hg S τ
  obtain ⟨f,hf,he⟩ := hg
  exact local_recode S hk τ _ f G ((hm f hf G).mpr he)

structure FaceNumber (G : Generic M B) (κ θ : Cardinal.{u})
    {I : Type u} [Nontrivial I] (X : I → Type u) : Prop where
  axes : ∀ i, Small G (checkedCarrier B (X i)) (ord B θ)
  upper : Universal X G κ (2 ^ κ : Cardinal.{u}).ord
  lower : ∀ j : Color (2 ^ κ), Has M j → ¬Universal X G κ j.toOrd.val

theorem face_number [Fintype I] [Nontrivial I] {X : I → Type u} (hk : ℵ₀ ≤ κ)
    (ht : IU1631.Result B κ) (hb : ℵ₀ ≤ θ) (hθ : θ < κ) (hx : Ground X κ θ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G (Cantor B) κ → FaceNumber G κ θ X := by
  let S := faceSystem X
  let q := (2 ^ κ : Cardinal.{u})
  have he := ht.systems S
  obtain ⟨L,hL⟩ := he.ascend _ (IU1631.System.v_spec hx.value).1
  have hn := (he.attained q hx.value).2.2.2.2
  have hs := faceSizes (X := X) ht hb hθ (fun i => (hx.axes i).le)
  have ax : ∀ᶠ M in club, ∀ i, ∀ G : Generic M B, Small G (checkedCarrier B (X i)) (ord B θ) :=
    each _ fun i => (truth_small _ _).yes (hs.axes i)
  have hlow : ∀ᶠ M in club, ∀ j : Color q, Has M j → ∀ G : Generic M B,
      G.holds (outputTruth S κ (Cantor B) j.toOrd.val) ↔ Universal X G κ j.toOrd.val :=
    diagonalS fun _ => truth_universal X κ _
  have hu := truth_universal (B := B) X κ q.ord
  unfold Truth at hu
  filter_upwards [ax,hlow,hu,continuum_recode (B := B) hk] with M ha hl hupper hrec G hr
  refine ⟨fun i => ha i G,(hupper G).mp ((hrec G hr S _).mpr ?_),fun j hj h => ?_⟩
  · exact G.mono (hL.ge.trans (le_iSup _ L)) G.top
  · exact G.bot (G.mono (hn _ j.toOrd.property).le
      ((hrec G hr S _).mp ((hl j hj G).mpr h)))

structure MissingFaces (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  kappa : Initial G κ
  strict : SubsetIn G (ord B θ) (ord B κ) ∧ ¬Small G (ord B κ) (ord B θ)
  power : PowerSize G κ (2 ^ κ)
  tables : ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
    (X : I → Type u), Fintype.card I = n ∧ Ground X κ θ ∧ FaceNumber G κ θ X

theorem transfer (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (ht : IU1631.Result B κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G (Cantor B) κ →
      MissingFaces G κ (theta κ.ord.cof) := by
  let t := theta κ.ord.cof
  have hb : ℵ₀ ≤ t := hc.le.trans (mu_le_theta _)
  have hθ : t < κ := theta_lt hk hs hc
  have ha : ∀ᶠ M in club, ∀ n : ULift.{u} ℕ, 2 ≤ n.down →
      ∀ G : Generic M B, Size G (Cantor B) κ →
      ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
        Fintype.card I = n.down ∧ Ground X κ t ∧ FaceNumber G κ t X := by
    apply each
    intro n
    by_cases he : 2 ≤ n.down
    · obtain ⟨I,hI,hI',X,hX,hg⟩ := ground_faces hk hs hc n.down he
      filter_upwards [face_number hk.aleph0_le ht hb hθ hg] with M hm _ G hr
      exact ⟨I,hI,hI',X,hX,hg,hm G hr⟩
    · exact Eventually.of_forall fun _ h => (he h).elim
  have subθ : sub (ord B t) (ord B κ) = ⊤ :=
    checkedOrdinal_sub_of_le (ord_le_ord.mpr hθ.le)
  filter_upwards [ha,initial_of (ht.cardinals κ le_rfl),(truth_subset _ _).yes subθ,
    (truth_small _ _).no (noSurjection ht hθ),power_of (Power.exact hk.aleph0_le ht)]
    with M h hi hsub hlt hp G hr
  exact ⟨hi G,⟨hsub G,hlt G⟩,hp G,fun n hn => h ⟨n⟩ hn G hr⟩

theorem general (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hp : #(Index B (Color κ)) = κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G (Cantor B) κ →
      MissingFaces G κ (theta κ.ord.cof) :=
  transfer hk hs hc (IU1631.result_of_count hk.aleph0_le hp)

theorem cohen (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    ∀ᶠ M in club, ∀ G : Generic M (CohenAlgebra κ),
      PowerSize G ℵ₀ κ ∧ MissingFaces G κ (theta κ.ord.cof) := by
  filter_upwards [power_of (cohen_real_count hs hc),transfer hk hs hc (cohen_transfer hs hc)]
    with M hr ht G
  exact ⟨hr G,ht G (hr G).enumeration⟩

theorem jump (hGCH : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) :
    let k : Cardinal.{u} := ℵ_ ω₁
    ∀ᶠ M in club, ∀ G : Generic M (CohenAlgebra k),
      PowerSize G ℵ₀ k ∧ Initial G (ℵ_ ω) ∧ MissingFaces G k (ℵ_ ω) := by
  obtain ⟨hk,hs,hc,hθ⟩ := gch_axes hGCH
  have h := cohen hk hs hc
  rw [hθ] at h
  filter_upwards [h,initial_of (gch_extension hGCH).2.1] with M hm hi G
  exact ⟨(hm G).1,hi G,(hm G).2⟩

end IU1794.Extension
end
