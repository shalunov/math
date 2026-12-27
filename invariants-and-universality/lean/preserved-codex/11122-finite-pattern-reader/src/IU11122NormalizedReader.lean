import IU11122LimitDecoder

/-! §11.12.2, normalized value at a single name. Every approximation
is chosen on the support of the original event bank before G. -/
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {U H τ eMap : V.obj}
variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def ReadsValue (p τ d U H : V.obj) :=
  let O := randomOver fair P gen
  (𝓔).mem (O.old p) O.G ∧ (𝓔).Val O.G (O.old τ) (gen.name τ) ∧
  Dyadic 𝓔 (ι d) ∧
  ∃ F W, ArrayRead fair P gen F ∧
    (∀ i v, V.mem i j → V.mem v V.two →
      ((𝓔).app F (ι i) = ι v ↔ ∃ e ∈ G, BitEvent V.toSets x i v e)) ∧
    Eval 𝓔 F (ι d) (ι U) (ι H) W ∧
    (∀ W', Eval 𝓔 F (ι d) (ι U) (ι H) W' → W' = W) ∧
    ∃ B J I a Lc, Decoder 𝓔 B J I a Lc ∧ (𝓔).mem W J ∧
      (Normalized 𝓔 (gen.name τ) →
        GridRead 𝓔 W (gen.name τ) (ι d) ∧ CutLimit 𝓔 W (gen.name τ) ∧
        (𝓔).app Lc W = gen.name τ)

theorem read_value (gp : p ∈ G) (sj : V.sub s j) (ay : Algebra V s y c)
    (py : Probability V.toSets y c ν) (mr : Meas V.toSets x b y c r)
    (rr : Restricts V x s r) (law : PushLaw V x b μ c r ν)
    (mq : V.Map q V.omega o) (mh : V.Map h V.omega c) (me : V.Map eMap V.omega b)
    (pre : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app h i) (V.app eMap i))
    (read : ∀ i, V.mem i V.omega →
      (V.app eMap i ∈ G ↔ (𝓔).mem (ι (V.app q i)) (gen.name τ)))
    (tab : Tables V s y c ν q h d f U H) : ReadsValue fair P gen p τ d U H := by
  obtain ⟨F,mF,bit,cyl⟩ := internal_array fair P gen
  have bits : ArrayRead fair P gen F := ⟨mF,cyl⟩
  have dy := carry_dyadic P gen tab.dy
  obtain ⟨_,mH⟩ := tab.graphs
  obtain ⟨W,ev⟩ := eval_exists F dy.map (carry_positive_width P gen tab.dy)
    (check_map P gen tab.supports) (check_map P gen mH)
  obtain ⟨B,J,I,a,Lc,dc⟩ := make_decoder 𝓔
  have wj := dc.accepts ev
  refine ⟨(in_filter P gen p).mpr gp,(extension_spec P gen).2.2.2.2.1 τ,dy,F,W,bits,
    bit,ev,fun _ ev' => eval_unique dy ev' ev,B,J,I,a,Lc,dc,wj,?_⟩
  intro norm
  have grid := generic_grid fair P gen sj ay py mr rr law mq mh me pre read tab F bits ev norm
  have lim := grid_limit norm.1 dy grid
  exact ⟨grid,lim,dc.reads W wj _ norm lim⟩

/-- All data on this exact factor, with one exceptional set for the
whole stream of this name. No assertion is made across different names. -/
def Approximation (p τ q s y c r h : V.obj) :=
  ∃ ν d f U H, Probability V.toSets y c ν ∧ PushLaw V x b μ c r ν ∧
    Tables V s y c ν q h d f U H ∧
    (∀ n, V.mem n V.omega →
      SimpleMeas V s y c (V.app U n) (V.app H n) (V.app d n) ∧
      SimpleMeas V j x b (V.app U n) (V.app H n) (V.app d n)) ∧
    (∃ a w, V.mem a c ∧ V.app ν a = V.empty ∧
      (∀ z, V.mem z a ↔ V.mem z y ∧ ¬ EventuallyOff V f z) ∧
      V.mem w b ∧ Pre V.toSets x r a w ∧ V.app μ w = V.empty) ∧
    GoodFactor V y q h d f U H ∧
    ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G),
      p ∈ G → ReadsValue fair P g p τ d U H

theorem on_factor (sj : V.sub s j) (ay : Algebra V s y c)
    (mr : Meas V.toSets x b y c r) (rr : Restricts V x s r)
    (codes : RatioCodes V o q) (mh : V.Map h V.omega c) (me : V.Map eMap V.omega b)
    (pre : ∀ i, V.mem i V.omega → Pre V.toSets x r (V.app h i) (V.app eMap i))
    (read : ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G),
      p ∈ G → ∀ i, V.mem i V.omega →
        (V.app eMap i ∈ G ↔ (extension P g).mem (check P g (V.app q i)) (g.name τ))) :
    Approximation fair P p τ q s y c r h := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨ν,py,law⟩ := push_probability fair.2.2.2.1 ay.2.1 mr
  obtain ⟨d,f,U,H,tab⟩ := make_tables ay py codes mh
  refine ⟨ν,d,f,U,H,py,law,tab,?_,?_,good_factor ay codes.2.1 mh tab,?_⟩
  · intro n hn
    have fin := tab.finite n hn
    have fj : FiniteSubset V.toSets (V.app U n) j := ⟨fun i hi => sj _ (fin.1 _ hi),fin.2⟩
    have mn := (tab.dy.map.2 n hn).1
    have mp : V.mem V.empty (V.app d n) := N.lt.mp (tab.dy.pos ⟨n,hn⟩)
    exact ⟨simple_meas ay fin _ mn mp,simple_meas alg fj _ mn mp⟩
  · obtain ⟨a,_,ma,za,ae,_⟩ := null_limsup ay py tab.errors tab.dy tab.bound
    obtain ⟨w,mw,pw⟩ := mr.2 a ma
    exact ⟨a,w,ma,za,ae,mw,pw,(law _ _ ma mw pw).symm.trans za⟩
  intro G g gp
  exact read_value fair P g gp sj ay py mr rr law codes.2.1 mh me pre (read g gp) tab

def OnBank (p τ q eMap : V.obj) :=
  ∃ s y c r h v w, V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧
    Meas V.toSets x b y c r ∧ Restricts V x s r ∧ V.Map h V.omega c ∧
    (∀ n, V.mem n V.omega → Pre V.toSets x r (V.app h n) (V.app eMap n)) ∧
    V.mem v c ∧ UnionSeq V.toSets h v ∧ V.mem w b ∧ UnionSeq V.toSets eMap w ∧
    Pre V.toSets x r v w ∧ ListedRows V k s ∧ Approximation fair P p τ q s y c r h

theorem from_bank (codes : RatioCodes V o q) (bank : Bank fair P p τ q eMap) :
    OnBank fair P p τ q eMap := by
  obtain ⟨me,_,s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,_,rd⟩ := bank
  refine ⟨s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,?_⟩
  apply on_factor fair P sj ay mr rr codes mh me pre
  intro G g gp i hi
  obtain ⟨_,_,_,_,_,_,_,_,test,_⟩ := rd g gp
  exact (test i hi).1

/-- One ground code works for every compatible generic containing p.
Only the last evaluation implication needs the normalized-real hypothesis. -/
theorem normalized_reader (hp : Positive V.toSets b μ p) (τ : V.obj) :
    ∃ Q q eMap, RatioCodes V Q q ∧ Bank fair P p τ q eMap ∧ OnBank fair P p τ q eMap := by
  obtain ⟨Q,q,eMap,codes,bank,_⟩ := positive_ratio_reader fair P hp τ
  exact ⟨Q,q,eMap,codes,bank,from_bank fair P codes bank⟩

end
end IU11122
