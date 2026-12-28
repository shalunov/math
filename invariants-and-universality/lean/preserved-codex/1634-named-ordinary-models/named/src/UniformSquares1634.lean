import NamedSigmaSyntax1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M)
    {K : ZFSet.{u}} {R : InternalForcing M}

def NamesReals (R : InternalForcing M) (ρ : ZFSet.{u}) :=
  GroundName R ρ ∧ ∀ G, Generic R G → Pow (extension R G) omega (val R G ρ)

include B in
theorem reals_name (P : InternalForcing M) : ∃ ρ, NamesReals P ρ := by
  have t := basic_name B P B.nat
  obtain ⟨ρ,m,n,r⟩ := power_name B.axioms t.1 t.2
  refine ⟨ρ,⟨m,n⟩,?_⟩
  intro G g
  have j := r g
  rwa [val_checkName P G g.nonempty] at j

def NameOfHost (R : InternalForcing M) (ρ τ : ZFSet.{u}) :=
  NamesReals R ρ ∧ GroundName R τ ∧ ∀ G, Generic R G →
    UniversalSquare (extension R G) (val R G ρ) (val R G τ)

def NameOfSigma (R : InternalForcing M) (ρ τ : ZFSet.{u}) :=
  NameOfHost R ρ τ ∧ ∀ G, Generic R G →
    InternalFSigma (extension R G) (val R G ρ) (val R G τ) ∧
    AllFSigma (val R G τ) (val R G ρ) ∧
    BorelDecoder (extension R G) (val R G ρ) (val R G τ)

variable {a b c t O H τ r : ZFSet.{u}} (v : Levels M l a b c t)
    {P : Plain M a b c} {C : Comparison P O H} {A : Continuation C τ r}

include B W v in
theorem cohen_host_name (h : PrintedEndings A) : ∃ ρ σ, NameOfHost C.full ρ σ := by
  obtain ⟨ρ,y⟩ := reals_name B C.full
  have u := comparison_size B v C
  have k := (v.steps B).2.2.square B
  have z : UniformNameFor C.full (fun G D => UniversalSquare (extension C.full G)
      (val C.full G ρ) D) := by
    apply choose_test B W k u y.1.only host_formula (@host_test)
    · intro N V w m
      exact host_test_code B.space V _ m
    · intro G g d i
      exact square_formula_iff (generic_space B.axioms g) (y.2 G g).1 i
    intro G g
    obtain ⟨D,Y,p,s⟩ := (h.cohenModel G g).1.2.1
    exact ⟨D,s.1,pow_unique p (y.2 G g) ▸ s⟩
  obtain ⟨σ,m,n⟩ := z
  exact ⟨ρ,σ,y,m,n⟩

include B W v in
theorem sigma_host_name (h : PrintedEndings A) : ∃ ρ σ, NameOfSigma A.full ρ σ := by
  obtain ⟨ρ,y⟩ := reals_name B A.full
  have u := continuation_size B v C A
  have k := (v.steps B).2.2.square B
  have c := basic_name B A.full (patch_catalog B).1
  have s := basic_name B A.full (B.transitive B.bits one_digit)
  have z := basic_name B A.full (B.transitive B.bits zero_digit)
  have d := basic_name B A.full B.bits
  have w := basic_name B A.full B.nat
  have q := y.1.head (c.head (w.head (d.head (z.head s.only))))
  have r : UniformNameFor A.full (fun G D =>
      UniversalSquare (extension A.full G) (val A.full G ρ) D ∧
      InternalFSigma (extension A.full G) (val A.full G ρ) D) := by
    apply choose_test B W k u q fsigma_formula (@fsigma_test)
    · intro N V w m
      exact fsigma_test_code B.space V _ m
    · intro G g x m
      simp only [fsigma_formula,host_formula,Arguments,push,val_checkName A.full G g.nonempty]
      exact fsigma_formula_iff (generic_space B.axioms g) B (y.2 G g).1 m
    intro G g
    obtain ⟨_,Y,D,p,t,l,_⟩ := h.sigmaModel G g
    obtain rfl := pow_unique p (y.2 G g)
    exact ⟨_,t.1,t,l⟩
  obtain ⟨σ,m,n⟩ := r
  refine ⟨ρ,σ,⟨y,m,fun G g => (n G g).1⟩,?_⟩
  intro G g
  obtain ⟨f,j⟩ := n G g
  exact ⟨j,j.external f.2.1,fsigma_borel B (generic_space B.axioms g)
    (stock_in_extension A.full g B.axioms.basic) (y.2 G g).1 f.1 f.2.1 j⟩

end IU1634.Internal
