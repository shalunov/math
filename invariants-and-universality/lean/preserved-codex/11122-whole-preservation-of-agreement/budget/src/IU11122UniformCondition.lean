import IU11122JointNullSections

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen
variable {τ : V.obj}

theorem uniform_budget_condition {J' H' R' D' h' : (𝓔).obj}
    (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (fresh : OpenCatalog 𝓔 J') (tight : TightRecipes 𝓔 J' H' R' D' h' (ι Z))
    (rq : RecipeQueries V J I T q) (gp : p ∈ G₀) (bank : Bank fair P p τ q f)
    (mw : (𝓔).Map (gen.name τ) (ι I) J')
    (rows : ∀ i j, (𝓔).mem i (𝓔).omega → (𝓔).mem j (𝓔).omega →
      (𝓔).app (gen.name τ) ((𝓔).ordered i j) = (𝓔).app ((𝓔).app D' i) j)
    (tab : SectionTable V S b q H f X U) (sub : V.sub Z S)
    (all : ∀ n, V.mem n V.omega → ∀ z, V.mem z Z → V.app U (V.ordered n z) ∈ G₀) :
    ∃ L t, (∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega) ∧
      t ∈ G₀ ∧ Positive V.toSets b μ t ∧ Stronger V.toSets μ t p ∧
      (∀ y, V.mem y t → SafeParameter V L q J h f y) ∧
      ∀ n, V.mem n V.omega → ∀ z, V.mem z Z →
        Stronger V.toSets μ t (V.app U (V.ordered n z)) := by
  obtain ⟨L,sm,fin⟩ := finite_alphabet (V.refl_bound V.omega)
  have en : Enumerated V L := onto_of_small sm ⟨_,(fin _).mpr (finite_zero V _)⟩
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  have pr := fair.2.2.2.1
  have ss (w) (m : V.mem w L) := ((fin w).mp m).1
  obtain ⟨w,gw,mw',sw⟩ := exclude_bad_patterns alg pr gen bank.1 ss en (fun _ m =>
    generic_budget_valid fair P gen cat len fresh tight rq gp bank mw rows (ss _ m))
  obtain ⟨v,gv,pv,vp,below⟩ := all_sections_below fair P gen gp tab sub all
  obtain ⟨t,cap⟩ := intersection V.laws v w
  have gt := (filter_cap V.laws pr gen pv.1 mw' cap).mpr ⟨gv,gw⟩
  have vt : Positive V.toSets b μ t := gen.valid _ gt
  have tv := agrees_sub V.laws pr (show V.sub t v from fun _ m => ((cap _).mp m).1)
  have pp : Positive V.toSets b μ p := gen.valid _ gp
  refine ⟨L,t,fin,gt,vt,stronger_trans V.laws pr vt.1 pv.1 pp.1 tv vp,
    fun _ m => ((sw _).mp ((cap _).mp m).2).2,?_⟩
  intro n mn z mz
  have mi := (tab.1 _).mpr ⟨_,_,mn,sub _ mz,rfl⟩
  exact stronger_trans V.laws pr vt.1 pv.1 (tab.2.1.2 _ mi).1 tv (below _ mn _ mz)

end
end IU11122
