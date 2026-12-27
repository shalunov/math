import IU11122SignedDecoder

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {U H Z τ σ eMap : V.obj}
variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- The only condition imposed on the original name is its signed
Dedekind cut type at every compatible generic containing p. -/
def SignedBelow (p τ : V.obj) :=
  ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
    SignedCut (extension P g) (g.name τ)

/-- Read the original signed value from the actual unique stream.
The normalized name, the signed name and the bits all use one generic. -/
def ReadsSigned (p τ σ d U Z : V.obj) :=
  let O := randomOver fair P gen
  (𝓔).mem (O.old p) O.G ∧
  (𝓔).Val O.G (O.old τ) (gen.name τ) ∧ (𝓔).Val O.G (O.old σ) (gen.name σ) ∧
  SignedCut 𝓔 (gen.name τ) ∧ Normalized 𝓔 (gen.name σ) ∧
  Phi 𝓔 (gen.name τ) (gen.name σ) ∧ Psi 𝓔 (gen.name σ) (gen.name τ) ∧
  Dyadic 𝓔 (ι d) ∧
  ∃ F W, ArrayRead fair P gen F ∧
    (∀ i v, V.mem i j → V.mem v V.two →
      ((𝓔).app F (ι i) = ι v ↔ ∃ e ∈ G, BitEvent V.toSets x i v e)) ∧
    Eval 𝓔 F (ι d) (ι U) (ι Z) W ∧
    (∀ W', Eval 𝓔 F (ι d) (ι U) (ι Z) W' → W' = W) ∧
    GridRead 𝓔 W (gen.name σ) (ι d) ∧ CutLimit 𝓔 W (gen.name σ) ∧
    ∃ B J I a Lc S f g out, Decoder 𝓔 B J I a Lc ∧ (𝓔).mem W J ∧
      Undo 𝓔 J I a Lc S f g out ∧
      (𝓔).app f (gen.name τ) = gen.name σ ∧
      (𝓔).app Lc W = gen.name σ ∧
      (𝓔).app g ((𝓔).app Lc W) = gen.name τ ∧
      (𝓔).app out W = gen.name τ

theorem read_signed (name : NormalName P τ σ) (cx : SignedCut 𝓔 (gen.name τ))
    (read : ReadsValue fair P gen p σ d U Z) :
    ReadsSigned fair P gen p τ σ d U Z := by
  obtain ⟨gp,val,dy,F,W,bits,bit,ev,uniq,B,J,I,a,Lc,dc,mw,lim⟩ := read
  have ph := normal_name_value P gen name
  obtain ⟨norm,ps⟩ := normal_name_cut P gen name cx
  obtain ⟨grid,limit,_⟩ := lim norm
  obtain ⟨S,f,g,out,un⟩ := make_undo dc
  exact ⟨gp,(extension_spec P gen).2.2.2.2.1 τ,val,cx,norm,ph,ps,dy,
    F,W,bits,bit,ev,uniq,grid,limit,B,J,I,a,Lc,S,f,g,out,dc,mw,un,
    undo_reads dc un cx ph mw limit⟩

/-- Keep the witnesses from FiniteReadback and strengthen the same last
conjunct to include signed evaluation. No further exceptional event is needed. -/
def SignedReadback (p τ σ q eMap : V.obj) :=
  ∃ s y c r h v w, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
    Meas V.toSets x b y c r ∧ Restricts V x s r ∧ V.Map h V.omega c ∧
    (∀ n, V.mem n V.omega → Pre V.toSets x r (V.app h n) (V.app eMap n)) ∧
    V.mem v c ∧ UnionSeq V.toSets h v ∧ V.mem w b ∧ UnionSeq V.toSets eMap w ∧
    Pre V.toSets x r v w ∧ ListedRows V k s ∧
    ∃ ν d f U H Z, Probability V.toSets y c ν ∧ PushLaw V x b μ c r ν ∧
      Tables V s y c ν q h d f U H ∧ Packed V d U H Z ∧ TotalEval V d U Z ∧
      (∀ n, V.mem n V.omega →
        SimpleMeas V s y c (V.app U n) (V.app Z n) (V.app d n) ∧
        SimpleMeas V j x b (V.app U n) (V.app Z n) (V.app d n)) ∧
      (∃ a t, V.mem a c ∧ V.app ν a = V.empty ∧
        (∀ z, V.mem z a ↔ V.mem z y ∧ ¬ EventuallyOff V f z) ∧
        V.mem t b ∧ Pre V.toSets x r a t ∧ V.app μ t = V.empty) ∧
      GoodFactor V y q h d f U Z ∧
      ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
        TotalEval (extension P g) (check P g d) (check P g U) (check P g Z) ∧
        ReadsValue fair P g p σ d U Z ∧ ReadsSigned fair P g p τ σ d U Z

theorem signed_from_finite (valid : SignedBelow fair P p τ) (name : NormalName P τ σ)
    (rd : FiniteReadback fair P p σ q eMap) : SignedReadback fair P p τ σ q eMap := by
  obtain ⟨s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,
    ν,d,f,U,H,Z,py,law,tab,pack,total,simple,nulls,good,read⟩ := rd
  refine ⟨s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,
    ν,d,f,U,H,Z,py,law,tab,pack,total,simple,nulls,good,?_⟩
  intro G g gp
  obtain ⟨ev,val⟩ := read g gp
  exact ⟨ev,val,read_signed fair P g name (valid g gp) val⟩

/-- §11.12.2, signed real name normalization and inversion on the
existing fair product. The one name σ and all table data are ground
objects. The hypothesis concerns only the type of τ below p. -/
theorem signed_pattern_reader (hp : Positive V.toSets b μ p) (τ : V.obj)
    (valid : SignedBelow fair P p τ) :
    ∃ σ Q q eMap, NormalName P τ σ ∧ RatioCodes V Q q ∧ Bank fair P p σ q eMap ∧
      SignedReadback fair P p τ σ q eMap := by
  obtain ⟨σ,name⟩ := make_normal_name P τ
  obtain ⟨Q,q,eMap,codes,bank,rd⟩ := finite_pattern_reader fair P hp σ
  exact ⟨σ,Q,q,eMap,name,codes,bank,signed_from_finite fair P valid name rd⟩

end
end IU11122
