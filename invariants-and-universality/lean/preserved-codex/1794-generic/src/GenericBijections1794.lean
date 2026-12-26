import OrdinaryFaces1794

/-! The continuum hypothesis in the general clause concerns an internal
bijection in this very extension. No global enumeration is required. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {q : Cardinal.{u}}

def Link (G : Generic M B) (R F : Name B) (i : Color q) (x : Name B) : Prop :=
  Own M x ∧ In G x R ∧ In G (pair (checked B i) x) F

def InternalSize (G : Generic M B) (R : Name B) (q : Cardinal.{u}) : Prop :=
  ∃ F : Name B, Own M F ∧
    (∀ i : Color q, Has M i → ∃ x, Link G R F i x) ∧
    (∀ i : Color q, Has M i → ∀ x y, Link G R F i x → Link G R F i y → Same G x y) ∧
    (∀ i : Color q, Has M i → ∀ j : Color q, Has M j → ∀ x y,
      Link G R F i x → Link G R F j y → Same G x y → i = j) ∧
    (∀ x : Name B, Own M x → In G x R → ∃ i : Color q, Has M i ∧ Link G R F i x)

theorem fiber_max (R F : Name B) (i : Color q) :
    ∃ y : Name B, mem y R ⊓ mem (pair (checked B i) y) F =
      ⨆ x : Name B, mem x R ⊓ mem (pair (checked B i) x) F := by
  apply Raw.maximum
  intro x y
  refine le_inf ((inf_le_inf_left _ inf_le_left).trans (mem_congr_item _ _ _)) ?_
  exact (le_inf (pair_congr (le_top.trans (beq_refl _).ge) inf_le_left)
    (inf_le_right.trans inf_le_right)).trans (mem_congr_item _ _ _)

def fiber (R F : Name B) (i : Color q) := (fiber_max R F i).choose

theorem internal_size (R : Name B) (q : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, InternalSize G R q ↔ Size G R q := by
  have hc := diagonal fun F : Name B => own (fun i : Color q => fiber R F i)
  have hv := diagonal fun f : Color q → Name B => diagonalS fun i => own (f i)
  have hg := diagonal fun f : Color q → Name B => own (namedFamilyGraph (ordLabel q.ord) f)
  filter_upwards [hc,hv,hg] with M hm hval hgraph G
  constructor
  · rintro ⟨F,hF,ht,hfunc,hin,hcov⟩
    let f (i : Color q) := fiber R F i
    have hf : Own M f := hm _ hF
    have h (i : Color q) (hi : Has M i) : Link G R F i (f i) := by
      obtain ⟨x,_,hr,he⟩ := ht i hi
      exact ⟨hval _ hf _ hi,G.inf.mp (G.mono
        ((le_iSup (fun y => mem y R ⊓ mem (pair (checked B i) y) F) x).trans_eq
          (fiber_max R F i).choose_spec.symm) (G.meet hr he))⟩
    refine ⟨f,hf,fun i hi => (h i hi).2.1,fun i hi j hj =>
      hin _ hi _ hj _ _ (h i hi) (h j hj),fun x hx hr => ?_⟩
    obtain ⟨i,hi,he⟩ := hcov x hx hr
    exact ⟨_,hi,hfunc i hi _ _ he (h _ hi)⟩
  · rintro ⟨f,hf,ht,hi,hc'⟩
    let F := namedFamilyGraph (ordLabel q.ord) f
    have he (i : Color q) (x : Name B) : In G (pair (checked B i) x) F ↔ Same G x (f i) := by
      unfold In Same F checked
      rw [namedFamilyGraph_read _ _ (ordLabel_inj _)]
    refine ⟨F,hgraph _ hf,fun i him => ⟨_,hval _ hf i him,ht _ him,
      (he i _).mpr (reflexive _ _)⟩,?_,?_,?_⟩
    · intro i _ x y hx hy
      exact Same.trans ((he i x).mp hx.2.2) (Same.symm ((he i y).mp hy.2.2))
    · intro i him j hjm x y hx hy eq
      exact hi _ him _ hjm (Same.trans (Same.symm ((he i x).mp hx.2.2))
        (Same.trans eq ((he j y).mp hy.2.2)))
    · intro x hx hr
      obtain ⟨i,him,e⟩ := hc' _ hx hr
      exact ⟨_,him,hx,hr,(he _ _).mpr e⟩

end IU1794.Extension
end
