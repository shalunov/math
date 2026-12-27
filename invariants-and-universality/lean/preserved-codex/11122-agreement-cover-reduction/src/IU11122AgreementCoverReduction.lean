import IU11122JointFullLocus

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ η ζ ξ κ π₀ : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- A cover of the checked old set produces a positive ground hull
with full parameter sections. The real sections are also measurable.
There is no hypothesis or conclusion about their masses. -/
def CoverReduction (S β η A : V.obj) (S' β' : (𝓔).obj) :=
  ∀ p, p ∈ G → ∀ K' H' R' D', OpenBook 𝓔 S' β' K' H' →
    RecipeCovers 𝓔 K' H' R' D' (ι A) →
    ∃ K H J T q τ f X U t s y δ r ν g W a B Y c D e L R,
      OpenBook V S β K H ∧ RecipeQueries V K J T q ∧ Bank fair P p τ q f ∧
      (𝓔).Map (gen.name τ) (ι J) K' ∧
      (∀ n m, (𝓔).mem n (𝓔).omega → (𝓔).mem m (𝓔).omega →
        (𝓔).app (gen.name τ) ((𝓔).ordered n m) = (𝓔).app ((𝓔).app D' n) m) ∧
      SectionTable V S b q H f X U ∧ t ∈ G ∧ Positive V.toSets b μ t ∧
      Stronger V.toSets μ t p ∧ SectionFactor V j x b μ S q H f X U t s y δ r ν g W a ∧
      Positive V.toSets β η B ∧ V.sub A B ∧
      (∀ z, V.mem z B ↔ V.mem z S ∧
        ∀ n, V.mem n V.omega → Stronger V.toSets ν a (V.app W (V.ordered n z))) ∧
      JointFullLocus V S β y δ ν a W B Y c D e L R

theorem positive_cover_reduction {S' β' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rb : Rays V S β)
    (sub : V.sub A S) (pos : NoNullHull V β η A)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rb' : Rays 𝓔 S' β') :
    CoverReduction fair P gen S β η A S' β' := by
  obtain ⟨K,H,book⟩ := open_book rb
  intro p gp K' H' R' D' fresh cover
  obtain ⟨J,T,q,τ,f,X,U,t,s,y,δ,r,ν,g,W,a,B,rq,bank,mw,rows,tab,gt,vt,tp,fac,mb,sb,loc⟩ :=
    named_open_hull fair P gen hs rb book gp sub hs' rb' fresh cover
  obtain ⟨Y,c,D,e,L,R,joint⟩ :=
    joint_full_locus hs rb book rq fac.prob fac.tags fac.sections fac.positive loc
  exact ⟨K,H,J,T,q,τ,f,X,U,t,s,y,δ,r,ν,g,W,a,B,Y,c,D,e,L,R,book,rq,bank,mw,rows,tab,
    gt,vt,tp,fac,⟨mb,fun zero => pos ⟨B,mb,zero,sb⟩⟩,sb,loc,joint⟩

/-- For every actual total function in this extension, the Borel
readback and the reduction for *all* covers refer to one and the same
old set. Its no-null-hull assertion lives in V. -/
theorem agreement_cover_reduction {Ξ : V.obj} {S' β' f' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rb : Rays V S β)
    (pr : Probability V.toSets S β η) (agree : AgreementFor V S β η)
    (mz : V.Map z k S) (iz : V.InjOn z k)
    (zs : V.sub Ξ S) (null : UniversallyNullOn V S β Ξ)
    (range : ∀ i, V.mem i k → V.mem (V.app z i) Ξ)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rb' : Rays 𝓔 S' β')
    (mf : (𝓔).Map f' S' S') :
    ∃ A g', V.sub A S ∧ NoNullHull V β η A ∧ (𝓔).sub (ι A) S' ∧
      Meas (𝓔).toSets S' β' S' β' g' ∧
      (∀ y, (𝓔).mem y (ι A) → (𝓔).app g' y = (𝓔).app f' y) ∧
      CoverReduction fair P gen S β η A S' β' := by
  obtain ⟨A,sub,pos,sub',g',mg,hit⟩ :=
    extension_borel_agreement fair P gen hs rb pr agree mz iz zs null range hs' rb' mf
  exact ⟨A,g',sub,pos,sub',mg,hit,positive_cover_reduction fair P gen hs rb sub pos hs' rb'⟩

end
end IU11122
