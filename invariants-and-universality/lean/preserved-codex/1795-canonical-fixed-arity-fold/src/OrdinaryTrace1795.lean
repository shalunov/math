import ChartMatch1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

/-- Fixed-domain relations plus the one-arity receiver. There is no
sequence of chosen old axes or omitted tables in this assertion. -/
def AtArity (M : Hull.{u}) (V : S.{u}) (κ θ : Cardinal.{u}) (k : ℕ) :=
  Nonempty (Clock (segment M ℵ₀)) ∧
  ∃ D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ),
  ∃ Rl ∈ V, FullSubsets V (segment M ℵ₀) Rl ∧ SetBijection V (segment M κ) Rl ∧
    ∃ code : ResultCode M V κ Rl, ∀ clock : Clock (segment M ℵ₀), ∀ T,
      Family V clock (segment M κ) T → shorter V T (segment M (2 ^ κ)) →
      ∃ J ∈ segment M (2 ^ κ), ∃ mapping L Y, Prepared V clock (segment M κ) T J mapping L Y ∧
      ∃ H : Hosts V, Normalized code J L Y H ∧ ∃ f, H.testGraph code J f ∧
        cofinalTests code H J L Y f ∧
      ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
        (X : I → Type u) (v : View M X κ), Fintype.card I = k ∧ Ground X κ θ ∧
        (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v ∧
        AtAxes D₀ H code clock v k T J mapping L Y f

theorem fromImages {k : ℕ} (r : WeightResult M V κ θ) (images : Images.AtArity M V κ θ k) :
    AtArity M V κ θ k := by
  have donor := r.prior.prior.donor
  obtain ⟨D,inst,G,m,c⟩ := donor.frame
  have down := ordinalDown donor.minimum.omega
  obtain ⟨Rl,hr,full,bij,code,all⟩ := images
  obtain ⟨D₀⟩ := canonicalDomains c code.omega (donor.cardinals θ (by simp)) code.kappa down
  refine ⟨clockOf donor.minimum,D₀,Rl,hr,full,bij,code,fun clock T family short => ?_⟩
  obtain ⟨J,hj,mapping,L,Y,prep,H,norm,f,test,cof,I,hi,nt,X,v,card,ground,axes,reals,d,
    orders⟩ := all clock T family short
  have j := c.down (donor.cardinals _ (by simp)) hj
  obtain ⟨ans,hans⟩ := boundedAnswers c down D₀ H code clock d.positions j
  refine ⟨J,hj,mapping,L,Y,prep,H,norm,f,test,cof,I,hi,nt,X,v,card,ground,axes,reals,d,
    ans,hans,fun _ e _ hg g => readOrder down d e hg g,fun p => ?_⟩
  obtain ⟨W,table,miss,exclude,compare⟩ := orders p
  exact ⟨W,table,miss,exclude,compare,fun _ e => ⟨originalOrder c code.omega down p d e,
    fun _ q => matchChart c down j d q miss hans⟩⟩

variable {Poset : Type u} [Preorder Poset] {e : Presentation Poset B} {flag : Bool}

def TraceBySets (e : Presentation Poset B) (κ θ : Cardinal.{u}) (flag : Bool) (k : ℕ) :=
  ∀ᶠ M in club, (M.Countable → ∃ g, GenericSet M Poset g) ∧
    ∀ g, GenericSet M Poset g → Bridge e κ θ M g ∧
      (flag = true → HasContinuum M (U M Poset g) κ ∧ SetInitial (U M Poset g) (segment M θ)) ∧
      (flag = true ∨ HasContinuum M (U M Poset g) κ →
        WeightResult M (U M Poset g) κ θ ∧ AtArity M (U M Poset g) κ θ k)

theorem traceBySets {k : ℕ} (r : Images.ImagesBySets e κ θ flag k) :
    TraceBySets e κ θ flag k := by
  unfold Images.ImagesBySets at r
  unfold TraceBySets
  filter_upwards [r] with M hm
  refine ⟨hm.1,fun g hg => ?_⟩
  obtain ⟨br,hc,w⟩ := hm.2 g hg
  exact ⟨br,hc,fun u => ⟨(w u).1,fromImages (w u).1 (w u).2⟩⟩

end IU1795.Ordinary.Canonical
end
