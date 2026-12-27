import IU11122PatternLookup

/-! §11.12.2, finite assignments and dyadic simple functions.
The input to Eval consists of the bits and three ground maps, for
denominators, finite supports and finite tables respectively. -/
set_option maxHeartbeats 8500000
set_option maxRecDepth 3400
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

variable {Z : V.obj}
variable {U H τ eMap : V.obj}
variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def TotalEval (V : ZFCModel.{0}) (d U Z : V.obj) :=
  ∀ F, ∃! W, Eval V F d U Z W

theorem total_eval (dy : Dyadic V d) (mu : V.Map U V.omega u) (mz : V.Map Z V.omega z) :
    TotalEval V d U Z := by
  intro F
  obtain ⟨W,hW⟩ := eval_exists F dy.map (fun i hi => N.lt.mp (dy.pos ⟨i,hi⟩)) mu mz
  exact ⟨W,hW,fun _ hw => eval_unique dy hw hW⟩

theorem finite_readout (ay : Algebra V s y c) (tab : Tables V s y c ν q h d f U H)
    (pack : Packed V d U H Z) (read : ReadsValue fair P gen p τ d U H) :
    TotalEval 𝓔 (ι d) (ι U) (ι Z) ∧ ReadsValue fair P gen p τ d U Z := by
  obtain ⟨_,mz⟩ := pack.graphs
  obtain ⟨gp,val,dy,F,W,bits,bit,ev,_,B,J,I,a,Lc,dc,mw,lim⟩ := read
  have packed := extension_packed_eval P gen ay tab pack ev
  exact ⟨total_eval dy (check_map P gen tab.supports) (check_map P gen mz),
    gp,val,dy,F,W,bits,bit,packed,fun _ ev' => eval_unique dy ev' packed,B,J,I,a,Lc,dc,mw,lim⟩

/-- The same support, listed rows, projection, preimages and union as
the input bank. The exceptional events, tables and supports precede
the quantifier over compatible generics. -/
def FiniteReadback (p τ q eMap : V.obj) :=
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
        ReadsValue fair P g p τ d U Z

theorem finite_from_bank (codes : RatioCodes V o q) (bank : Bank fair P p τ q eMap) :
    FiniteReadback fair P p τ q eMap := by
  obtain ⟨s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,
    ν,d,f,U,H,py,law,tab,_,nulls,good,read⟩ := from_bank fair P codes bank
  obtain ⟨Z,pack⟩ := pack_tables tab
  obtain ⟨_,mz⟩ := pack.graphs
  refine ⟨s,y,c,r,h,v,w,sj,sm,ay,mr,rr,mh,pre,mv,uv,mw,uw,pw,ls,
    ν,d,f,U,H,Z,py,law,tab,pack,total_eval tab.dy tab.supports mz,?_,nulls,?_,?_⟩
  · intro n hn
    have fin := tab.finite n hn
    have fj : FiniteSubset V.toSets (V.app U n) j := ⟨fun i hi => sj _ (fin.1 _ hi),fin.2⟩
    have mn := (tab.dy.map.2 n hn).1
    have mp : V.mem V.empty (V.app d n) := N.lt.mp (tab.dy.pos ⟨n,hn⟩)
    have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
    exact ⟨simple_meas ay fin _ mn mp,simple_meas alg fj _ mn mp⟩
  · intro z zy off
    obtain ⟨W,ev,lim⟩ := good z zy off
    exact ⟨W,ground_packed_eval ay tab pack ev,lim⟩
  exact fun {_} g gp => finite_readout fair P g ay tab pack (read g gp)

/-- A single ground code, internal at every level, returning the actual
value of the name whenever that value is a normalized lower cut. -/
theorem finite_pattern_reader (hp : Positive V.toSets b μ p) (τ : V.obj) :
    ∃ Q q eMap, RatioCodes V Q q ∧ Bank fair P p τ q eMap ∧
      FiniteReadback fair P p τ q eMap := by
  obtain ⟨Q,q,eMap,codes,bank,_⟩ := positive_ratio_reader fair P hp τ
  exact ⟨Q,q,eMap,codes,bank,finite_from_bank fair P codes bank⟩

end
end IU11122
