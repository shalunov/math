import IU11122UniformCondition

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

/-- The factor, the sections and their null/full assertions all use
the very same signed and parameter probabilities in V. -/
def GroundSectionObstruction (V : ZFCModel.{0}) (S c η Z : V.obj) :=
  ∃ s y δ ν a B W Y β D e L R, V.AtMost s V.omega ∧ Algebra V s y δ ∧
    Probability V.toSets y δ ν ∧ Positive V.toSets δ ν a ∧
    Positive V.toSets c η B ∧ V.sub Z B ∧ JointFullLocus V S c y δ ν a W B Y β D e L R ∧
    ∀ v, V.mem v a → V.app η (V.app R v) = V.empty

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen
variable {τ : V.obj}

theorem uniform_named_sections {J' H' R' D' h' S' c' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (sub : V.sub Z S) (pos : NoNullHull V c η Z)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c') (gp : p ∈ G₀)
    (fresh : OpenBook 𝓔 S' c' J' H') (tight : TightRecipes 𝓔 J' H' R' D' h' (ι Z)) :
    ∃ J H I T q τ f X U h L t s y δ r ν g W a,
      OpenBook V S c J H ∧ RecipeQueries V J I T q ∧ Bank fair P p τ q f ∧
      (𝓔).Map (gen.name τ) (ι I) J' ∧
      (∀ i j, (𝓔).mem i (𝓔).omega → (𝓔).mem j (𝓔).omega →
        (𝓔).app (gen.name τ) ((𝓔).ordered i j) = (𝓔).app ((𝓔).app D' i) j) ∧
      SectionTable V S b q H f X U ∧ LengthGraph V J h ∧
      (∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega) ∧
      t ∈ G₀ ∧ Positive V.toSets b μ t ∧ Stronger V.toSets μ t p ∧
      (∀ v, V.mem v t → SafeParameter V L q J h f v) ∧
      SectionFactor V j x b μ S q H f X U t s y δ r ν g W a ∧
      (∀ v, V.mem v a → SafeParameter V L q J h g v) ∧
      ∃ B Y β D e l R, Positive V.toSets c η B ∧ V.sub Z B ∧
        (∀ z, V.mem z B ↔ V.mem z S ∧
          ∀ n, V.mem n V.omega → Stronger V.toSets ν a (V.app W (V.ordered n z))) ∧
        JointFullLocus V S c y δ ν a W B Y β D e l R ∧
        ∀ v, V.mem v a → V.app η (V.app R v) = V.empty := by
  obtain ⟨J,H,book⟩ := open_book rc
  obtain ⟨I,T,q,rq⟩ := recipe_queries book.1
  obtain ⟨τ,f,X,U,bank,tab,mw,rows,all⟩ :=
    named_cover_bank fair P gen hs book rq gp sub hs' rc' fresh tight.1
  obtain ⟨h,len⟩ := length_graph book.1
  obtain ⟨L,t,fin,gt,vt,tp,safe,below⟩ :=
    uniform_budget_condition fair P gen book.1 len fresh.1 tight rq gp bank mw rows tab sub all
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨s,y,δ,r,ν,g,W,a,fac⟩ :=
    positive_section_factor alg fair.2.2.2.1 bank.1 tab vt
  obtain ⟨B,mb,hb⟩ :=
    full_parameter_locus rc book rq fac.alg fac.prob fac.tags fac.positive.1 fac.sections
  have sb : V.sub Z B := by
    intro z mz
    refine (hb _).mpr ⟨sub _ mz,?_⟩
    intro n mn
    have md := (fac.sections.2.1.2 _ ((fac.sections.1 _).mpr ⟨_,_,mn,sub _ mz,rfl⟩)).1
    exact stronger_on_factor fac.prob.1 fac.projection fac.law fac.positive.1 md
      fac.condition (fac.exactRead _ mn _ (sub _ mz)) (below _ mn _ mz)
  obtain ⟨Y,β,D,e,l,R,jl,zero⟩ :=
    factor_joint_null hs rc law book len rq alg bank.1 fac fin safe hb
  exact ⟨J,H,I,T,q,τ,f,X,U,h,L,t,s,y,δ,r,ν,g,W,a,book,rq,bank,mw,rows,tab,len,fin,
    gt,vt,tp,safe,fac,fun _ mv => safe_section_factor alg bank.1 fac fin safe mv,
    B,Y,β,D,e,l,R,⟨mb,fun eq => pos ⟨B,mb,eq,sb⟩⟩,sb,hb,jl,zero⟩

theorem length_loss_sections {S' c' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (law : SignedRayLaw V S c η) (sub : V.sub Z S) (pos : NoNullHull V c η Z)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c') (gp : p ∈ G₀)
    (loss : LebesgueLengthNull 𝓔 (ι Z)) : GroundSectionObstruction V S c η Z := by
  obtain ⟨J',H',fresh⟩ := open_book rc'
  obtain ⟨R',sp⟩ := recipe_space 𝓔 J'
  obtain ⟨D',h',tight⟩ :=
    tight_recipes fresh sp (checked_line_subset fair P gen hs sub hs') loss
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s,y,δ,_,ν,_,W,a,_,_,_,_,_,_,_,_,_,_,_,_,fac,_,
    B,Y,β,D,e,l,R,pb,sb,_,jl,zero⟩ :=
    uniform_named_sections fair P gen hs rc law sub pos hs' rc' gp fresh tight
  exact ⟨s,y,δ,ν,a,B,W,Y,β,D,e,l,R,fac.small,fac.alg,fac.prob,fac.positive,pb,sb,jl,zero⟩

end
end IU11122
