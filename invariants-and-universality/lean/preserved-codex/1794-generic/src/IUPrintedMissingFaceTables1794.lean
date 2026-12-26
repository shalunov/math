import GenericBijections1794

/-! §17.9.4, Missing face tables. Boundary-of-Universality.tex 5689–5720.
The two clauses and the Cohen specialization have a common generic-model
interpretation. All sizes are internal, even on countable ground fragments. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1637Cohen
open scoped Ordinal
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}

structure Model (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  founded : WellFounded (@Belongs B _ M G)
  ext : Extensional G
  naturals : Nonempty (Trace M N ≃ ℕ)
  omega : Roster G ℵ₀
  labels : Roster G κ
  bound : Roster G θ
  indices : Roster G (2 ^ κ)
  reals : FullPower G ℵ₀
  subsets : FullPower G κ

theorem model (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Model G κ θ := by
  filter_upwards [unfolds (B := B),world_extensional (B := B),naturals,roster (B := B) ℵ₀,
    roster (B := B) κ,roster (B := B) θ,roster (B := B) (2 ^ κ),
    full_power (B := B) ℵ₀,full_power (B := B) κ] with M hw he hn ho hk ht hq hr hp G
  exact ⟨wellFounded (hw G),he G,hn,ho G,hk G,ht G,hq G,hr G,hp G⟩

structure InterpretedFaces (G : Generic M B) (κ θ : Cardinal.{u})
    {I : Type u} [Nontrivial I] (X : I → Type u) : Prop where
  domains : Closed X M B
  semantics : Sound G I κ
  number : FaceNumber G κ θ X
  sets : ExactFamily X G κ
  upper : OrdinaryUniversal X G κ (2 ^ κ : Cardinal.{u}).ord
  lower : ∀ j : Color (2 ^ κ), Has M j → ¬OrdinaryUniversal X G κ j.toOrd.val

structure Conclusion (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  kappa : Initial G κ
  strict : SubsetIn G (ord B θ) (ord B κ) ∧ ¬Small G (ord B κ) (ord B θ)
  continuum : RealizedSize G (Cantor B) κ
  power : PowerSize G κ (2 ^ κ)
  powerGraph : InternalSize G (Power.name B κ) (2 ^ κ)
  powerValues : RealizedSize G (Power.name B κ) (2 ^ κ)
  faces : ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
    (X : I → Type u), Fintype.card I = n ∧ Ground X κ θ ∧ InterpretedFaces G κ θ X

theorem interpreted [Fintype I] [Nontrivial I] {X : I → Type u} (hk : ℵ₀ ≤ κ)
    (ht : IU1631.Result B κ) (hb : ℵ₀ ≤ θ) (hθ : θ < κ) (hx : Ground X κ θ) :
    ∀ᶠ M in club, ∀ G : Generic M B, Size G (Cantor B) κ → InterpretedFaces G κ θ X := by
  filter_upwards [face_number hk ht hb hθ hx,closed (B := B) X,sound (B := B) (I := I) κ,
    family_number (B := B) (θ := θ) X κ] with M h hc hs hf G hr
  have hn := h G hr
  exact ⟨hc,hs G,hn,hf G hn,(ordinary_iff X hc (hs G) _).mpr hn.upper,
    fun j hj he => hn.lower j hj ((ordinary_iff X hc (hs G) _).mp he)⟩

theorem conclusion (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (ht : IU1631.Result B κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, InternalSize G (Cantor B) κ →
      Conclusion G κ (theta κ.ord.cof) := by
  let t := theta κ.ord.cof
  have hb : ℵ₀ ≤ t := hc.le.trans (mu_le_theta _)
  have hθ : t < κ := theta_lt hk hs hc
  have ha : ∀ᶠ M in club, ∀ n : ULift.{u} ℕ, 2 ≤ n.down →
      ∀ G : Generic M B, Size G (Cantor B) κ →
      ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
        Fintype.card I = n.down ∧ Ground X κ t ∧ InterpretedFaces G κ t X := by
    apply each
    intro n
    by_cases h : 2 ≤ n.down
    · obtain ⟨I,hI,hI',X,hX,hg⟩ := ground_faces hk hs hc n.down h
      filter_upwards [interpreted hk.aleph0_le ht hb hθ hg] with M hm _ G hr
      exact ⟨I,hI,hI',X,hX,hg,hm G hr⟩
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [ha,transfer hk hs hc ht,internal_size (Cantor B) κ,
    realize_size (Cantor B) κ,internal_size (Power.name B κ) (2 ^ κ),
    realize_size (Power.name B κ) (2 ^ κ)] with M h hf hi hr hq hp G he
  have hc' := (hi G).mp he
  have hn := hf G hc'
  exact ⟨hn.kappa,hn.strict,hr G hc',hn.power,(hq G).mpr hn.power.enumeration,
    hp G hn.power.enumeration,fun n h' => h ⟨n⟩ h' G hc'⟩

def ArbitraryCase (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Positive B))) ∧
    ∀ H : FilterOn M (Positive B), ∃ G : Generic M B,
      Projects (positive B) H G ∧ Model G κ θ ∧ (InternalSize G (Cantor B) κ → Conclusion G κ θ)

def CohenCase (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Add κ))) ∧
    ∀ H : FilterOn M (Add κ), ∃ G : Generic M (CohenAlgebra κ),
      Projects (regular (Add κ)) H G ∧ Model G κ θ ∧
      (∀ i : Color κ, ∀ n : N, In G (checked _ n)
        (Power.bits (κ := ℵ₀) (fun j => bit ℵ₀ (i,j))) ↔
        ∃ p ∈ H.carrier, ((i,n),true) ∈ p.graph) ∧
      (∀ μ : Cardinal.{u}, Own M μ → ℵ₀ < μ → Initial G μ) ∧
      Initial G θ ∧ InternalSize G (Cantor _) κ ∧ PowerSize G ℵ₀ κ ∧ Conclusion G κ θ

theorem arbitrary_case (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hp : #(Index B (Color κ)) = κ) : ArbitraryCase B κ (theta κ.ord.cof) := by
  have : Nontrivial B := by
    by_contra h
    have : Subsingleton B := not_nontrivial_iff_subsingleton.mp h
    have : Subsingleton (Index B (Color κ)) := by
      constructor
      rintro ⟨f,_,_⟩ ⟨g,_,_⟩
      have e : f = g := Subsingleton.elim _ _
      subst g
      rfl
    have : Nonempty (Index B (Color κ)) := mk_ne_zero_iff.mp
      (hp.trans_ne (aleph0_pos.trans_le hk.aleph0_le).ne')
    exact (one_lt_aleph0.trans_le hk.aleph0_le).ne ((mk_eq_one _).symm.trans hp)
  have : Nonempty (Positive B) := ⟨⟨⊤,bot_lt_top⟩⟩
  filter_upwards [filter_exists (P := Positive B),project (positive B),
    model (B := B) κ (theta κ.ord.cof),conclusion hk hs hc (result_of_count hk.aleph0_le hp)]
    with M he hp' hm ht
  refine ⟨he,fun H => ?_⟩
  obtain ⟨G,hg⟩ := hp' H
  exact ⟨_,hg,hm G,ht G⟩

theorem cohen_case (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof) :
    CohenCase κ (theta κ.ord.cof) := by
  let t := theta κ.ord.cof
  have : Nonempty (Add κ) := ⟨blank le_rfl⟩
  have hi : ∀ᶠ M in club, ∀ μ : Cardinal.{u}, Own M μ → ℵ₀ < μ →
      ∀ G : Generic M (CohenAlgebra κ), Initial G μ := by
    apply diagonal
    intro μ
    by_cases h : ℵ₀ < μ
    · exact (initial_of (cohen_bound_preserved κ h)).mono fun _ hm _ => hm
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [filter_exists (P := Add κ),project (regular (Add κ)),
    model (B := CohenAlgebra κ) κ t,hi,own t,internal_size (Cantor (CohenAlgebra κ)) κ,
    power_of (cohen_real_count hs hc),conclusion hk hs hc (cohen_transfer hs hc)]
    with M he hp hm h ho hi' hr ht
  refine ⟨he,fun H => ?_⟩
  obtain ⟨G,hg⟩ := hp H
  have hcont := (hi' G).mpr (hr G).enumeration
  exact ⟨_,hg,hm G,cohen_bit hg,fun μ hu hμ => h μ hu hμ G,
    h t ho (hc.trans_le (mu_le_theta _)) G,hcont,hr G,ht G hcont⟩

/-- The full printed alternatives on the public forcing and name types. -/
theorem missing_face_tables_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenCase (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        ArbitraryCase B κ (theta κ.ord.cof)) ∧ CohenCase κ (theta κ.ord.cof)) := by
  constructor
  · intro hGCH
    obtain ⟨hk,hs,hc,hθ⟩ := gch_axes hGCH
    exact hθ ▸ cohen_case hk hs hc
  · exact fun _ hk hs hc =>
      ⟨fun _ _ => arbitrary_case hk hs hc,cohen_case hk hs hc⟩

end IU1794.Extension
end
