import IU11122FullParameterLocus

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

/-- The levels are actual recipes on a full signed carrier. The
covered set may be nonmeasurable. No size estimate is part of coverage. -/
def RecipeCovers (V : ZFCModel.{0}) (K H R D A : V.obj) :=
  RecipeSpace V K R ∧ V.Map D V.omega R ∧
    ∀ n, V.mem n V.omega → ∀ z, V.mem z A →
      ∃ m, V.mem m V.omega ∧ V.mem z (V.app H (V.app (V.app D n) m))

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

include P gen in
/-- Membership in the generic at every old point of A is turned into a
single positive event below every one of these sections, modulo null. -/
theorem all_sections_below (gp : p ∈ G) (tab : SectionTable V S b q H f X U)
    (sub : V.sub A S)
    (all : ∀ n, V.mem n V.omega → ∀ z, V.mem z A → V.app U (V.ordered n z) ∈ G) :
    ∃ t ∈ G, Positive V.toSets b μ t ∧ Stronger V.toSets μ t p ∧
      ∀ n, V.mem n V.omega → ∀ z, V.mem z A →
        Stronger V.toSets μ t (V.app U (V.ordered n z)) := by
  obtain ⟨Z,zz⟩ := V.cartesian V.omega A
  have subZ : V.sub Z X := by
    intro i mi
    obtain ⟨n,z,mn,mz,rfl⟩ := (zz _).mp mi
    exact (tab.1 _).mpr ⟨_,_,mn,sub _ mz,rfl⟩
  obtain ⟨d,md,eq⟩ := restrict_map tab.2.1 subZ
  have pr := fair.2.2.2.1
  obtain ⟨w,gw,vw,below⟩ := ground_family_condition pr P gen md (by
    intro i mi
    rw [eq _ mi]
    obtain ⟨n,z,mn,mz,rfl⟩ := (zz _).mp mi
    exact all _ mn _ mz)
  obtain ⟨t,gt,tw,tp⟩ := gen.directed _ gw _ gp
  have vt : Positive V.toSets b μ t := gen.valid _ gt
  refine ⟨t,gt,vt,tp.2.2,?_⟩
  intro n mn z mz
  have mi := (zz _).mpr ⟨_,_,mn,mz,rfl⟩
  rw [← eq _ mi]
  exact stronger_trans V.laws pr vt.1 vw.1 (md.2 _ mi).1 tw.2.2 (below _ mi)

/-- The graph of every tag of every level of the supplied extension
family is read on a single ground bank. -/
theorem named_cover_bank {S' c' K' H' R' D' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (book : OpenBook V S c K H)
    (rq : RecipeQueries V K J T q) (gp : p ∈ G) (sub : V.sub A S)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c')
    (fresh : OpenBook 𝓔 S' c' K' H') (cover : RecipeCovers 𝓔 K' H' R' D' (ι A)) :
    ∃ τ f X U, Bank fair P p τ q f ∧ SectionTable V S b q H f X U ∧
      (𝓔).Map (gen.name τ) (ι J) K' ∧
      (∀ n m, (𝓔).mem n (𝓔).omega → (𝓔).mem m (𝓔).omega →
        (𝓔).app (gen.name τ) ((𝓔).ordered n m) = (𝓔).app ((𝓔).app D' n) m) ∧
      ∀ n, V.mem n V.omega → ∀ z, V.mem z A → V.app U (V.ordered n z) ∈ G := by
  obtain ⟨W,mw,rows⟩ := recipe_entries cover.1 cover.2.1
    (show (𝓔).Product (𝓔).omega (𝓔).omega (ι J) from check_product P gen rq.1)
  obtain ⟨τ,rfl⟩ := as_name gen W
  obtain ⟨f,bank⟩ := read_bank fair P (gen.valid _ gp) τ rq.2.2.1
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨X,U,tb⟩ := section_table alg bank.1 S q H
  refine ⟨τ,f,X,U,bank,tb,mw,fun _ _ a b => rows _ a _ b,?_⟩
  intro n mn z mz
  have mn' : (𝓔).mem (ι n) (𝓔).omega := (old_iff P gen _ _).mpr mn
  obtain ⟨L',U',run⟩ := interpret_open_recipe rc' fresh
    ((cover.1 _).mp (cover.2.1.2 _ mn').1)
  obtain ⟨m,mm,hit⟩ := cover.2.2 _ mn' (ι z) ((old_iff P gen _ _).mpr mz)
  apply (section_truth fair P gen hs book rq bank tb gp hs' fresh mw mn run
    (fun i mi => rows _ mn' _ ((old_iff P gen _ _).mpr mi)) (sub z mz)).mpr
  exact (run.union _).mpr ⟨m,mm,by rw [run.events.2.2 m mm]; exact hit⟩

/-- A Borel hull of A in V, identified on the entire signed carrier as
the full conditional parameter locus. This makes no assertion yet
that the hull has small mass. -/
theorem named_open_hull {S' c' K' H' R' D' : (𝓔).obj}
    (hs : ∀ z, V.mem z S ↔ SignedCut V z) (rc : Rays V S c)
    (book : OpenBook V S c K H) (gp : p ∈ G) (sub : V.sub A S)
    (hs' : ∀ z, (𝓔).mem z S' ↔ SignedCut 𝓔 z) (rc' : Rays 𝓔 S' c')
    (fresh : OpenBook 𝓔 S' c' K' H') (cover : RecipeCovers 𝓔 K' H' R' D' (ι A)) :
    ∃ J T q τ f X U t s y δ r ν g W a B,
      RecipeQueries V K J T q ∧ Bank fair P p τ q f ∧
      (𝓔).Map (gen.name τ) (ι J) K' ∧
      (∀ n m, (𝓔).mem n (𝓔).omega → (𝓔).mem m (𝓔).omega →
        (𝓔).app (gen.name τ) ((𝓔).ordered n m) = (𝓔).app ((𝓔).app D' n) m) ∧
      SectionTable V S b q H f X U ∧ t ∈ G ∧ Positive V.toSets b μ t ∧
      Stronger V.toSets μ t p ∧ SectionFactor V j x b μ S q H f X U t s y δ r ν g W a ∧
      V.mem B c ∧ V.sub A B ∧ (∀ z, V.mem z B ↔ V.mem z S ∧
        ∀ n, V.mem n V.omega → Stronger V.toSets ν a (V.app W (V.ordered n z))) := by
  obtain ⟨J,T,q,rq⟩ := recipe_queries book.1
  obtain ⟨τ,f,X,U,bank,tab,mw,rows,sections⟩ :=
    named_cover_bank fair P gen hs book rq gp sub hs' rc' fresh cover
  obtain ⟨t,gt,vt,tp,below⟩ := all_sections_below fair P gen gp tab sub sections
  obtain ⟨s,y,δ,r,ν,g,W,a,fac⟩ :=
    positive_section_factor ⟨fair.2.1,fair.2.2.1⟩ fair.2.2.2.1 bank.1 tab vt
  obtain ⟨B,mb,hb⟩ :=
    full_parameter_locus rc book rq fac.alg fac.prob fac.tags fac.positive.1 fac.sections
  refine ⟨J,T,q,τ,f,X,U,t,s,y,δ,r,ν,g,W,a,B,rq,bank,mw,rows,tab,gt,vt,tp,fac,mb,?_,hb⟩
  intro z mz
  refine (hb _).mpr ⟨sub _ mz,?_⟩
  intro n mn
  have md := (fac.sections.2.1.2 _ ((fac.sections.1 _).mpr ⟨_,_,mn,sub _ mz,rfl⟩)).1
  exact stronger_on_factor fac.prob.1 fac.projection fac.law fac.positive.1 md
    fac.condition (fac.exactRead _ mn _ (sub _ mz)) (below _ mn _ mz)

end
end IU11122
