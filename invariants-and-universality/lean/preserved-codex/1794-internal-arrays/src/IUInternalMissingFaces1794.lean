import InternalModel1794

/-! §17.9.4, continuation of the public generic theorem.
No untraced external array, generic over the ambient universe, or
satisfaction hypothesis enters the proof. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

open IU1637Cohen
open scoped Ordinal

/-- Also usable with any independently chosen fixed ground axes. -/
theorem any_axes [Nontrivial I] [Fintype I] (κ θ : Cardinal.{u}) (X : I → Type u) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      FaceNumber G κ θ X → ∃ d : Domains G κ X,
        d.Exact m.model.founded m.model.omega m.Q m.T := by
  let q := (2 ^ κ : Cardinal.{u})
  have hl := diagonalS fun j : Color q => (indexing (B := B) I κ j.toOrd.val).and
    (length (B := B) j.toOrd.val)
  filter_upwards [domains (B := B) κ X, indexing (B := B) I κ q.ord,
    length (B := B) q.ord,hl,face_closed X] with M d u o l c G m hn
  exact ⟨d G,(d G).exact m.model.founded m.model.omega m.kur m.join m.im m.t m.q m.model.indices c hn
    (u G) (o G) (fun j hj => ⟨(l j hj).1 G,(l j hj).2 G⟩)⟩

def BooleanExtension (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Positive B))) ∧
    ∀ H : FilterOn M (Positive B), ∃ G : Generic M B, Projects (positive B) H G ∧
      ∃ m : Interpretation G κ θ, SetBijection m.U m.K m.R →
        Conclusion G κ θ ∧ m.Realization

def CohenExtension (κ θ : Cardinal.{u}) : Prop :=
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Add κ))) ∧
    ∀ H : FilterOn M (Add κ), ∃ G : Generic M (CohenAlgebra κ),
      Projects (regular (Add κ)) H G ∧
      (∀ i : Color κ, ∀ n : N, In G (checked _ n)
        (Power.bits (κ := ℵ₀) (fun j => bit ℵ₀ (i,j))) ↔
        ∃ p ∈ H.carrier, ((i,n),true) ∈ p.graph) ∧
      (∀ μ : Cardinal.{u}, Own M μ → ℵ₀ < μ → Initial G μ) ∧
      InternalSize G (Cantor _) κ ∧ PowerSize G ℵ₀ κ ∧ Conclusion G κ θ ∧
      ∃ m : Interpretation G κ θ, SetInitial m.U m.T ∧ m.Realization

theorem on_boolean (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hp : #(Index B (Color κ)) = κ)
    (old : ArbitraryCase B κ (theta κ.ord.cof)) : BooleanExtension B κ (theta κ.ord.cof) := by
  unfold ArbitraryCase at old
  unfold BooleanExtension
  filter_upwards [old,interpretation (B := B) κ (theta κ.ord.cof),
    realize_all hk hs hc (result_of_count hk.aleph0_le hp)] with M h hi he
  refine ⟨h.1,fun H => ?_⟩
  obtain ⟨G,hg,hm,hcon⟩ := h.2 H
  let m := hi G hm
  refine ⟨G,hg,m,fun hbij => ?_⟩
  have hr := m.continuum_iff.mp hbij
  exact ⟨hcon hr,he G m hr (hcon hr)⟩

theorem on_cohen (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (old : CohenCase κ (theta κ.ord.cof)) : CohenExtension κ (theta κ.ord.cof) := by
  unfold CohenCase at old
  unfold CohenExtension
  filter_upwards [old,interpretation (B := CohenAlgebra κ) κ (theta κ.ord.cof),
    realize_all hk hs hc (cohen_transfer hs hc)] with M h hi he
  refine ⟨h.1,fun H => ?_⟩
  obtain ⟨G,hg,hm,hbit,hpres,ht,hr,hp,hcon⟩ := h.2 H
  let m := hi G hm
  exact ⟨G,hg,hbit,hpres,hr,hp,hcon,m,
    set_initial hm.founded hm.ext m.kur _ (initialIn _ m.t ht),he G m hr hcon⟩

/-- Both printed branches, including the two Cohen specializations.
The complete internal graph sets live in a common transitive collapse. -/
theorem internal_missing_face_tables_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenExtension (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanExtension B κ (theta κ.ord.cof)) ∧ CohenExtension κ (theta κ.ord.cof)) := by
  obtain ⟨jumpProof,allProof⟩ := missing_face_tables_17_9_4.{u}
  constructor
  · intro hGCH
    obtain ⟨hk,hs,hc,hθ⟩ := gch_axes hGCH
    rw [← hθ]
    apply on_cohen hk hs hc
    rw [hθ]
    exact jumpProof hGCH
  · intro k hk hs hc
    obtain ⟨h,h'⟩ := allProof k hk hs hc
    exact ⟨fun B _ hp => on_boolean hk hs hc hp (h B hp),on_cohen hk hs hc h'⟩

end IU1794.Extension.Internal
end
