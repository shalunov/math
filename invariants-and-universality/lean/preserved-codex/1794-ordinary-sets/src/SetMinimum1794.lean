import SetPresentation1794

/-! State the ordinary consequence directly in the universe of valuations.
The continuum premise quantifies over sets in this universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}


def HasContinuum (M : Hull.{u}) (V : SetObj.{u}) (κ : Cardinal.{u}) :=
  ∃ R ∈ V, FullSubsets V (segment M ℵ₀) R ∧ SetBijection V (segment M κ) R

structure Minimum (M : Hull.{u}) (V : SetObj.{u}) (κ θ : Cardinal.{u}) : Prop where
  old : base M ⊆ V
  transitive : ∀ x ∈ V, ∀ y ∈ x, y ∈ V
  omega : PresentedOrdinal (segment M ℵ₀) (Trace M N)
  standard : Ordinal.type (α := Trace M N) (· < ·) = (ℵ₀ : Cardinal.{u}).ord
  kappa : PresentedOrdinal (segment M κ) (Trace M (Color κ))
  bound : PresentedOrdinal (segment M θ) (Trace M (Color θ))
  power : PresentedOrdinal (segment M (2 ^ κ)) (Trace M (Color (2 ^ κ)))
  initial : SetInitial V (segment M κ)
  minimum : SetInitial V (segment M (2 ^ κ))
  strict : segment M θ ⊆ segment M κ ∧ ¬SetAtMost V (segment M κ) (segment M θ)
  subsets : ∃ S ∈ V, FullSubsets V (segment M κ) S ∧ SetBijection V (segment M (2 ^ κ)) S
  faces : ∃ R ∈ V, FullSubsets V (segment M ℵ₀) R ∧ SetBijection V (segment M κ) R ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
      (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
      (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = R ∧ v.args ∈ V ∧ v.rules ∈ V ∧
      v.outputs ∈ V ∧ v.assignments ∈ V ∧ v.catalogue ∈ V ∧ Exact V θ v

variable {e : Presentation P B} {H : FilterOn M P} {V : SetObj.{u}}

theorem real_test (t : Evaluation e H κ θ) (u : V.Equiv (extension H)) :
    HasContinuum M V κ ↔ Continuum e H κ := by
  obtain ⟨G,m,l⟩ := t.witness
  have r := l.toChart.eval_in l.code m.real
  have s : FullSubsets (extension H) (segment M ℵ₀) (eval e H (Cantor B)) := by
    obtain ⟨_,_,hp⟩ := m.model.reals
    intro x hx
    rw [PSet.Mem.congr_right (l.toChart.evaluated m.real),PSet.subset_iff]
    simp only [PSet.Mem.congr_right (l.oldOrd m.count)]
    rw [← PSet.subset_iff]
    exact collapse_power m.model.founded m.model.ext hp x ((PSet.Mem.congr_right l.same).mp hx)
  simp only [HasContinuum,FullSubsets,SetBijection,PSet.Mem.congr_right u]
  constructor
  · rintro ⟨R,hR,hs,hb⟩
    have eq : R.Equiv (eval e H (Cantor B)) := by
      apply PSet.Mem.ext
      intro x
      exact ⟨fun hx => (s x (l.down hR hx)).mpr ((hs x (l.down hR hx)).mp hx),
        fun hx => (hs x (l.down r hx)).mpr ((s x (l.down r hx)).mp hx)⟩
    simpa only [Continuum,SetBijection,SetFunction,PSet.Mem.congr_right eq] using hb
  · exact fun h => ⟨_,r,s,h⟩

theorem exact_transport {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
    {W : SetObj.{u}} (u : V.Equiv W) (h : Exact W θ v) : Exact V θ v := by
  have e := @PSet.Mem.congr_right _ _ u
  refine ⟨h.positions,?_,h.points,h.faces,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [SetAtMost,e] using h.axes
  · simpa only [FullFunctions,e] using h.arguments
  · simpa only [FullFunctions,e] using h.decoderSet
  · simpa only [FullFunctions,e] using h.tableSet
  · simpa only [FullFunctions,e] using h.labelSet
  · simpa only [FullSubsets,e] using h.families
  · simpa only [FullFunctions,e] using h.lists
  · simpa only [View.Arrays,View.Families,e] using h.upper
  · simpa only [View.Arrays,View.Families,e] using h.lower

theorem minimum (t : Evaluation e H κ θ) (u : V.Equiv (extension H)) (h : Result e H κ θ) :
    Minimum M V κ θ := by
  have r := h.sizes
  have z := @PSet.Mem.congr_right _ _ u
  refine ⟨?_,?_,r.omega,r.order,r.kappa,r.bound,r.power,?_,?_,?_,
    ⟨_,(z (w := _)).mpr r.powerSet,?_,?_⟩,⟨_,(z (w := _)).mpr r.realSet,?_,?_,?_⟩⟩
  · simpa only [PSet.subset_iff,z] using t.groundSubset
  · simpa only [z] using t.transitive
  · simpa only [SetInitial,SetAtMost,z] using r.initial
  · simpa only [SetInitial,SetAtMost,z] using r.minimum
  · simpa only [SetAtMost,z] using r.strict
  · simpa only [FullSubsets,z] using r.subsets
  · simpa only [SetBijection,z] using r.cardinal
  · simpa only [FullSubsets,z] using r.reals
  · simpa only [SetBijection,z] using r.continuum
  · intro n hn
    obtain ⟨I,hi,hnt,X,he,hx,a,⟨G,d⟩,b⟩ := h.arities n hn
    have inside {j : Name B} (hj : Own M j) : eval e H j ∈ V :=
      (PSet.Mem.congr_right u).mpr ((t.range _).mpr ⟨_,hj,.refl _⟩)
    exact ⟨I,hi,hnt,X,view e H X κ,he,hx.ground,a.oldAxes,rfl,inside d.frame.inputOwn,
      inside d.frame.decoderOwn,inside d.tableOwn,inside d.labelOwn,
      inside (d.frame.laws.pow _ d.frame.decoderOwn).1,exact_transport u b⟩

end IU1794.Extension.Internal.Ordinary
end
