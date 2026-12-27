import PowerIndex1796

/-! Group diagrams for small dense subgroups with arbitrary identity bases.
Both relations may depend on the generic. There is no predetermined
refinement function on the basis, and there is no countability assumption. -/
noncomputable section
namespace IU1796.GroupDiagram
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1794 IU1794.Extension
open InvariantsUniversality.ModelHistory
universe u v
variable {κ θ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
  {M : Hull.{u}} {G : Generic M B} {h : ℵ₀ ≤ κ}
abbrev Alphabet (A : Type u) := (A × A × A) ⊕ (A × A)

def address (h : ℵ₀ ≤ κ) : Alphabet (Color κ) ↪ Color κ := by
  have k : #(Color κ) ≤ κ := (mk_ord_toType _).le
  apply Classical.choice
  apply (Cardinal.le_def _ _).mp
  rw [mk_ord_toType]
  simp only [Alphabet,mk_sum,mk_prod,lift_id]
  exact add_le_of_le h (mul_le_of_le h k (mul_le_of_le h k k)) (mul_le_of_le h k k)

def matrix (h : ℵ₀ ≤ κ) (a : Color κ → Color κ → Color κ → B) (b : Color κ → Color κ → B) :
    Name B :=
  Power.bits (κ := κ) (Function.extend (address h)
    (Sum.elim (fun t => a t.1 t.2.1 t.2.2) (fun t => b t.1 t.2)) (fun _ => ⊥))

structure Data (G : Generic M B) (κ : Cardinal.{u}) (D : Type v) [Group D]
    [TopologicalSpace D] where
  d : Trace M (Color κ) → D
  onto : Function.Surjective d
  U : Trace M (Color κ) → Set D
  basis : (𝓝 (1 : D)).HasBasis (fun _ : Trace M (Color κ) => True) U
  product : ∃ f : Color κ → Color κ → Color κ → B, Has M f ∧ ∀ i j k : Trace M (Color κ),
    G.holds (f i.val j.val k.val) ↔ d i * d j = d k
  near : ∃ f : Color κ → Color κ → B, Has M f ∧ ∀ i j : Trace M (Color κ),
    G.holds (f i.val j.val) ↔ d j ∈ U i

variable {D E : Type v} [Group D] [TopologicalSpace D] [Group E] [TopologicalSpace E]
  {P : Data G κ D} {Q : Data G κ E}

def Describes (h : ℵ₀ ≤ κ) (x : Name B) (P : Data G κ D) : Prop :=
  (∀ i j k : Trace M (Color κ),
    In G (checked B (address h (.inl (i.val,j.val,k.val)))) x ↔ P.d i * P.d j = P.d k) ∧
  ∀ i j : Trace M (Color κ),
    In G (checked B (address h (.inr (i.val,j.val)))) x ↔ P.d j ∈ P.U i

theorem represent (h : ℵ₀ ≤ κ) :
    ∀ᶠ M in club, ∀ G : Generic M B,
    ∀ (D : Type v) [Group D] [TopologicalSpace D] (P : Data G κ D),
    ∃ x : Name B, Own M x ∧ In G x (Power.name B κ) ∧ Describes h x P := by
  filter_upwards [diagonalS fun a => diagonalS fun b => own (matrix (B := B) h a b)]
    with M m G D _ _ P
  obtain ⟨a,ha,ea⟩ := P.product
  obtain ⟨b,hb,eb⟩ := P.near
  refine ⟨_,m _ ha _ hb,?_,?_,?_⟩
  · unfold In matrix
    rw [Power.mem_name,Power.bits_sub]
    exact G.top
  · intro i j k
    unfold In
    rw [matrix,Power.mem_bits,(address h).injective.extend_apply]
    exact ea i j k
  · intro i j
    unfold In
    rw [matrix,Power.mem_bits,(address h).injective.extend_apply]
    exact eb i j

def Numbered (h : ℵ₀ ≤ κ) (G : Generic M B) (L : Name B) (i : Color (2 ^ κ))
    (P : Data G κ D) : Prop :=
  Has M i ∧ ∃ x, Link G (Power.name B κ) L i x ∧ Describes h x P

section
variable [IsTopologicalGroup D] [IsTopologicalGroup E]

theorem rigid {x y : Name B} (eq : Same G x y) (a : Describes h x P) (b : Describes h y Q) :
    ∃ e : D ≃ₜ* E, (∀ i, e (P.d i) = Q.d i) ∧ ∀ i, e ⁻¹' Q.U i = P.U i := by
  have move (z : Name B) : In G z x ↔ In G z y :=
    ⟨fun t => t.move (reflexive _ _) eq,fun t => t.move (reflexive _ _) eq.symm⟩
  have mul (i j k) : P.d i * P.d j = P.d k ↔ Q.d i * Q.d j = Q.d k :=
    (a.1 i j k).symm.trans ((move _).trans (b.1 i j k))
  have near (i j) : P.d j ∈ P.U i ↔ Q.d j ∈ Q.U i :=
    (a.2 i j).symm.trans ((move _).trans (b.2 i j))
  obtain ⟨o,ho⟩ := P.onto 1
  have eo : Q.d o = 1 := mul_left_cancel ((mul o o o).mp (by rw [ho,one_mul]) |>.trans
    (mul_one _).symm)
  have compat (i j) : P.d i = P.d j ↔ Q.d i = Q.d j := by
    simpa only [ho,eo,one_mul] using mul o i j
  choose pick hp using P.onto
  let f (x : D) := Q.d (pick x)
  have lab (i) : f (P.d i) = Q.d i := (compat _ _).mp (hp _)
  have fm (x y) : f (x*y) = f x * f y := ((mul _ _ _).mp
    (show P.d (pick x) * P.d (pick y) = P.d (pick (x*y)) by rw [hp,hp,hp])).symm
  let g := MonoidHom.mk' f fm
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact (hp x).symm.trans (((compat _ _).mpr he).trans (hp y))
    · intro y
      obtain ⟨i,rfl⟩ := Q.onto y
      exact ⟨_,lab i⟩
  have sets (i) : g ⁻¹' Q.U i = P.U i := by
    ext z
    obtain ⟨j,rfl⟩ := P.onto z
    change f (P.d j) ∈ Q.U i ↔ _
    rw [lab,near]
  have ind : IsInducing g := by
    apply IsTopologicalGroup.isInducing_iff_nhds_one.mpr
    exact P.basis.ext (Q.basis.comap g) (fun i _ => ⟨i,trivial,(sets i).le⟩)
      (fun i _ => ⟨i,trivial,(sets i).ge⟩)
  let r := MulEquiv.ofBijective g bij
  have inv : Continuous r.symm := by
    apply ind.continuous_iff.mpr
    change Continuous (r ∘ r.symm)
    rw [show r ∘ r.symm = id from funext r.apply_symm_apply]
    exact continuous_id
  exact ⟨⟨r,ind.continuous,inv⟩,lab,sets⟩
end

end IU1796.GroupDiagram
