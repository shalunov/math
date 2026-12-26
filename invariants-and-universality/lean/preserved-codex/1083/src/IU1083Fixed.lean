import IU1083Realization

/-! §10.8.3, new:rand:smythe55. The classical null ideal is model-dependent.
One finite conventional list is fixed before the countable transitive ground.
The first obstruction and both directions of every pairwise obstruction use
the public canonical stage on exactly the exhibited valuation model. -/
noncomputable section
namespace IU1083
open IU1082 IU1082.Conventional IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open InvariantsUniversality.JPCube (Cantor)
open FO.Sentences

def Package1083 (M : Z) : Prop :=
  Countable (↥M) → Verified M ∧ ModelsFixed M ∧
    (∀ c N, Adjoins M c N → ModelsFixed N)

theorem sufficient1083 : ∀ᶠ M in FO.finiteZFC, Package1083 M := by
  filter_upwards [verified realization,FO.Provider.modelsFixed,fixed_extensions] with M v f t c
  refine ⟨v c,f c,?_⟩
  rintro x N ⟨B,hx,_,rfl,_⟩
  exact t B x hx

/-- The list is selected once, among ordinary separation and collection
instances. Its choice is independent of all model and real parameters. -/
def instances1083 : List FO.Instance := Classical.choose (FO.finite_iff.mp sufficient1083)

def fixedZFC1083 : List Formula := theory instances1083

theorem fixedZFC1083_closed (s : Formula) (hs : s ∈ fixedZFC1083) :
    s.Scoped 0 ∧ s.Pure := closed instances1083 s hs

theorem fixedZFC1083_of_full {M : Z} (h : FullZFC M) :
    ∀ s ∈ fixedZFC1083, s.Realize M [] := full_satisfies h instances1083

theorem package1083 (M : Z) (count : Countable (↥M)) (tr : M.IsTransitive)
    (sat : ∀ s ∈ fixedZFC1083, s.Realize M []) :
    Verified M ∧ ModelsFixed M ∧ (∀ c N, Adjoins M c N → ModelsFixed N) :=
  Classical.choose_spec (FO.finite_iff.mp sufficient1083) M (theory_sound instances1083 tr sat) count

/-- The unmodified Printed proposition, now specialized to the canonical
stage from the actual public fixed theory. -/
theorem printed_fixed_10_8_3 (M : Z) (count : Countable (↥M)) (tr : M.IsTransitive)
    (sat : ∀ s ∈ fixedZFC1083, s.Realize M []) :
    ∃ h : ModelsFixed M, Printed (ctm_of_modelsFixed h) ∧ Price.Agreement M ∧
      ∀ c N, Adjoins M c N → ModelsFixed N ∧ Price.Agreement N ∧
        ∀ a : Code, a.raw ∈ M → Price.mass M a = Price.mass N a := by
  obtain ⟨⟨_,p,a,d,_⟩,h,k⟩ := package1083 M count tr sat
  exact ⟨h,p,a,fun c N e => ⟨k c N e,d c N e⟩⟩

/-- The numbered conclusion with the two models and the continuum family
all using the same public conventional §10.8.2 specialization. -/
theorem fixed_model_dependence_10_8_3 (M : Z) (count : Countable (↥M))
    (tr : M.IsTransitive) (sat : ∀ s ∈ fixedZFC1083, s.Realize M []) :
    ∃ h : ModelsFixed M, OrdinaryNull M ∧
    (∃ c N, ∃ k : ModelsFixed N, Adjoins M c N ∧ SameStructure M N ∧ OrdinaryNull N ∧
      Obstruction (ctm_of_modelsFixed k).random (ctm_of_modelsFixed h).random) ∧
    ∃ (C : Cantor → Cantor) (X : Cantor → Z) (K : ∀ i, ModelsFixed (X i)),
      Continuous C ∧ Function.Injective C ∧ Function.Injective X ∧
      (∀ i, Adjoins M (C i) (X i) ∧ SameStructure M (X i) ∧ OrdinaryNull (X i) ∧
        (FullZFC M → FullZFC (X i))) ∧
      ∀ i j, i ≠ j →
        Obstruction (ctm_of_modelsFixed (K i)).random (ctm_of_modelsFixed (K j)).random ∧
        Obstruction (ctm_of_modelsFixed (K j)).random (ctm_of_modelsFixed (K i)).random ∧
        Common M (X i) (X j) (C i) (C j) := by
  obtain ⟨h,⟨o,⟨c,N,_,a,b,r,q⟩,C,X,_,u,v,w,f,p⟩,_,e⟩ := printed_fixed_10_8_3 M count tr sat
  exact ⟨h,o,⟨c,N,(e c N a).1,a,b,r,q⟩,C,X,fun i => (e _ _ (f i).1).1,u,v,w,f,p⟩

end IU1083
