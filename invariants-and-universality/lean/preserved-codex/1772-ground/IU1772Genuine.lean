import IU1772ProductCode
/-! §17.7.2. Supplied generic point, actual ground interpretation and
obstruction to identifying the unchanged external ordinal scale. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open Cardinal Order EastonGround EastonBV EastonBV.Name
open SparseSpectrum MixedSupport MixedSupport.Gate Internal
open scoped Classical
variable {κ : Cardinal.{u}}

structure Actual (S : Stage P) {G : Set S.forcing.Conditions}
    (hG : Generic S.forcing G) : Prop where
  exactOrder : ∀ p q, S.forcing.le (S.iso p) (S.iso q) ↔ p ≤ q
  transitive : ∀ {x y : ZFSet.{u}}, y ∈ extension S.forcing G → x ∈ y → x ∈ extension S.forcing G
  ground : S.M ⊆ extension S.forcing G
  filter : filterSet S.forcing G ∈ extension S.forcing G
  domain : ∀ X, X ∈ extension S.forcing G ↔ ∃ x, Stage.Represents hG x X
  formulas : ∀ (v : List (Stage.Domain hG)) (φ : IUActualGroundForcing.Membership.Formula),
    Stage.sat hG v φ ↔ φ.Realize (extension S.forcing G) (v.map (Stage.read hG))
  edges : ∀ x y E X Y R, Stage.Represents hG x X → Stage.Represents hG y Y →
    Stage.Represents hG E R → (ZFSet.pair X Y ∈ R ↔
      (S.generic hG).point.sees (mem (pair x y) E))
  power : ∀ x X a, Stage.Represents hG x X → ord a ∈ S.M →
    (X ⊆ ord a ↔ ∀ y, Stage.LocalName hG y → (S.generic hG).point.sees (mem y x) →
      (S.generic hG).point.sees (mem y (check (ordPreset a))))
  noInjection : ∀ κ μ : Cardinal.{u}, μ < κ → ∀ F ∈ extension S.forcing G,
    ¬ Injects (ord κ.ord) (ord μ.ord) F
  noShorter : ∀ (a : Ordinal.{u}) (μ : Cardinal.{u}), μ < a.cof →
    ∀ F ∈ extension S.forcing G, ¬ Cofinal (ord μ.ord) (ord a) F
  noAmbient : ∀ A : Model (S.generic hG).point,
    ¬ Nonempty (A.Obj ≃ ↥(extension S.forcing G))

theorem actual (S : Stage P) (hM : ModelsGround S.M) {G : Set S.forcing.Conditions}
    (hG : Generic S.forcing G) : Actual S hG :=
  ⟨S.le,fun {_ _} => extension_transitive S.forcing G,
    ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG,
    filterSet_mem_extension S.forcing (hM.checkFragment S.forcing) hG,
    fun _ => Stage.rep_iff hG,Stage.read_formula hM hG,
    fun _ _ _ _ _ _ => Stage.edge_iff hM hG,
    fun _ _ a hx => Stage.power_members hM hG hx a,
    fun _ _ lt _ _ h => lt.not_ge (cardinal_bound h),
    fun _ _ lt _ _ h => lt.not_ge (cof_bound h),
    fun A => Stage.no_extension_model (S := S) A G⟩

/-- All five named results at the actual filter. Here the original
quantifiers over W-names are intentionally retained. -/
structure NamedAt (A : GroundScale κ 0) (S : Set (Index κ)) (T : Stage P)
    {G : Set T.forcing.Conditions} (hG : Generic T.forcing G) : Prop where
  infinite : ∀ r : Cardinal.{u}, ℵ₀ ≤ r →
    NamedMinimum (T.generic hG).point (.unrestricted (r := r))
      (if r ∈ (fun i => succ (A.ν i)) '' S then succ r else 1)
  singular : ∀ ρ : Cardinal.{u}, ρ.IsSingular → ∀ l : Levels ρ,
    let t := if ℵ_ ρ.ord = ρ ∨ sSup (((fun i => succ (A.ν i)) '' S) ∩ Set.Iio ρ) = ρ
      then succ ρ else 1
    NamedMinimum (T.generic hG).point (.ordinary l) 1 ∧
    NamedMinimum (T.generic hG).point (.bipartite l) t ∧
    NamedMinimum (T.generic hG).point (.valency l) t ∧
    NamedMinimum (T.generic hG).point (.forest l) (if ℵ_ ρ.ord = ρ then succ ρ else 1)

theorem namedAt {A : GroundScale κ 0} {S : Set (Index κ)}
    {d : ∀ i, Factor (A.ν i)} (displays : InternalDisplays A S d)
    (T : Stage (ProductOrder d)) {G : Set T.forcing.Conditions} (hG : Generic T.forcing G) :
    NamedAt A S T hG := by
  refine ⟨fun r hr => (displays.infinite r hr).2.2 _,?_⟩
  intro ρ hρ l
  obtain ⟨o,b,v,f⟩ := (displays.singular ρ hρ).2.2.2 l
  exact ⟨o.2 _,b.2 _,v.2 _,f.2 _⟩

/-- Same forcing. Genuine transitive extension for supplied M and G.
The obstruction is already visible in the first power-set display. -/
theorem uni_val_mixed_ground
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d ∧ InternalDisplays A S d ∧
      ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M), ModelsGround M →
        ∀ (G : Set (stage h).forcing.Conditions) (hG : Generic (stage h).forcing G),
          Actual (stage h) hG ∧ NamedAt A S (stage h) hG ∧
            ∀ i, Gap (ProductOrder d) (stage h) hG (A.ν i) := by
  obtain ⟨A,e,d,s,p,t,g,sim,orig,inside⟩ :=
    uni_val_mixed_internal gch hκ ν reg below cof first space S
  exact ⟨A,e,d,s,p,t,g,sim,orig,inside,fun _ h hM _ hG =>
    ⟨actual _ hM hG,namedAt inside _ hG,product_gap hκ s h hM hG⟩⟩
end MixedBV.Ground
end
