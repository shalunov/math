import OrdinaryArity1794

/-! Ordinary valuation over the preserved ground fragments.
This is a club statement, without an identification of these fragments
with arbitrary grounds of full forcing extensions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

open IU1637Cohen
open scoped Ordinal

def BooleanCase (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) :=
  Full.AllNames B κ θ ∧
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Positive B))) ∧
    ∀ H : FilterOn M (Positive B), Evaluation (positive B) H κ θ ∧
      (Continuum (positive B) H κ → Result (positive B) H κ θ)

abbrev column {κ : Cardinal.{u}} (i : Color κ) : Name (CohenAlgebra κ) :=
  Power.bits (κ := ℵ₀) (fun n => bit ℵ₀ (i,n))

def CohenColumns (H : FilterOn M (Add κ)) :=
  let e := regular (Add κ)
  ∀ i : Color κ, Has M i →
    eval e H (column i) ∈ eval e H (Cantor (CohenAlgebra κ)) ∧
    ∀ n : N, Has M n → (eval e H (checked _ n) ∈ eval e H (column i) ↔
      ∃ p ∈ H.carrier, ((i,n),true) ∈ p.graph)

def CohenCase (κ θ : Cardinal.{u}) :=
  Full.CohenNames κ θ ∧
  ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M (Add κ))) ∧
    ∀ H : FilterOn M (Add κ), Evaluation (regular (Add κ)) H κ θ ∧
      CohenColumns H ∧ SetInitial (extension H) (segment M θ) ∧ Result (regular (Add κ)) H κ θ

theorem boolean (hk : ℵ₀ ≤ κ) (hb : ℵ₀ ≤ θ) (hp : #(Index B (Color κ)) = κ)
    (h : BooleanExtension B κ θ ∧ Full.AllNames B κ θ) : BooleanCase B κ θ := by
  refine ⟨h.2,?_⟩
  have he := h.1
  unfold BooleanExtension at he
  filter_upwards [he,evaluate_all (positive B) κ θ,
    arities (positive B) hk (result_of_count hk hp) hb h.2] with M g v a
  refine ⟨g.1,fun H => ?_⟩
  obtain ⟨G,p,m,hc⟩ := g.2 H
  obtain ⟨l,t⟩ := v H G m p (faithful_positive H)
  exact ⟨t,fun hr => ⟨l.sizes (hc (l.continuum_iff.mp hr)).2,
    a H G m l ((p _).mpr (t.reflects.mpr hr))⟩⟩

theorem cohen (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (hb : ℵ₀ ≤ θ) (h : Full.CohenNames κ θ) : CohenCase κ θ := by
  let e := regular (Add κ)
  refine ⟨h,?_⟩
  have he := h.1
  unfold CohenExtension at he
  filter_upwards [he,evaluate_all e κ θ,faithful_regular (P := Add κ),
    arities e hk.aleph0_le (cohen_transfer hs hc) hb h.2.2.2,
    diagonalS fun i : Color κ => own (column i)] with M g v f a c
  refine ⟨g.1,fun H => ?_⟩
  obtain ⟨G,p,bitH,_,_,_,_,m,ht,hr⟩ := g.2 H
  obtain ⟨l,t⟩ := v H G m p (f H)
  refine ⟨t,?_,l.initial_iff.mpr ht,l.sizes hr,a H G m l (G.mono h.2.2.1.ge G.top)⟩
  intro i hi
  have ri := l.toChart.names (c _ hi)
  refine ⟨(Full.member m ri (l.toChart.names m.real)).mp ?_,fun n hn =>
    (Full.member m (l.toChart.names (m.model.omega.1 _ hn)) ri).symm.trans (bitH i n)⟩
  unfold In Cantor column
  rw [Power.mem_name,Power.bits_sub]
  exact G.top

/-- Both specializations on the ordinary extensions by all hereditary
condition-pair names in the indicated transitive ground fragments. -/
theorem ordinary_valuation_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenCase (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ (theta κ.ord.cof)) ∧ CohenCase κ (theta κ.ord.cof)) := by
  obtain ⟨jump,all⟩ := Full.face_domain_17_9_4.{u}
  constructor
  · intro hg
    obtain ⟨hk,hs,hc,eq⟩ := gch_axes hg
    exact cohen hk hs hc (eq ▸ hc.le.trans (mu_le_theta _)) (jump hg)
  · intro k hk hs hc
    obtain ⟨b,c⟩ := all k hk hs hc
    have hb := hc.le.trans (mu_le_theta _)
    exact ⟨fun B _ hp => boolean hk.aleph0_le hb hp (b B hp),cohen hk hs hc hb c⟩

end IU1794.Extension.Internal.Ordinary
end
