import IU11122GroundCertificates

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

/-- Recover the ordinary internal statements from the purely ground
certificate. In particular no quantification over generics entered
Collection for this certificate. -/
theorem open_cert (codes : RatioCodes V Q q)
    (cert : Cert V V.omega V.empty V.one V.two P.carrier P.edges j x b μ p q σ
      e s y c r h d f U H Z) :
    V.Map e V.omega b ∧ (∀ n, V.mem n V.omega →
      Value V P.carrier P.edges b μ V.empty p σ (V.app q n) (V.app e n)) ∧
    V.sub s j ∧ V.AtMost s V.omega ∧ ListedRows V k s ∧ Algebra V s y c ∧
    Meas V.toSets x b y c r ∧ Restricts V x s r ∧ V.Map h V.omega c ∧
    (∀ n, V.mem n V.omega → Pre V.toSets x r (V.app h n) (V.app e n)) ∧
    ∃ ν, Probability V.toSets y c ν ∧ PushLaw V x b μ c r ν ∧
      Tables V s y c ν q h d f U H ∧ Packed V d U H Z := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  obtain ⟨me,val⟩ := (bank_rule codes.2.1).mp cert.1
  obtain ⟨sj,sm,ay,mr,rr,mh,pre⟩ := (factor_rule alg me).mp cert.2.1
  obtain ⟨ν,py,law⟩ := push_probability fair.2.2.2.1 ay.2.1 mr
  exact ⟨me,val,sj,sm,list_rows fair.1 sj sm,ay,mr,rr,mh,pre,ν,py,law,
    row_rule_elim fair.2.2.2.1 mr law cert.2.2⟩

theorem check_cert (codes : RatioCodes V Q q)
    (cert : Cert V V.omega V.empty V.one V.two P.carrier P.edges j x b μ p q σ
      e s y c r h d f U H Z)
    (name : NormalName P τ σ) (gp : p ∈ G) (cx : SignedCut 𝓔 (gen.name τ)) :
    TotalEval 𝓔 (ι d) (ι U) (ι Z) ∧ ReadsSigned fair P gen p τ σ d U Z := by
  obtain ⟨me,val,sj,_,_,ay,mr,rr,mh,pre,ν,py,law,tab,pack⟩ := open_cert fair P codes cert
  have tests (n) (hn : V.mem n V.omega) :
      V.app e n ∈ G ↔ (𝓔).mem (ι (V.app q n)) (gen.name σ) := by
    obtain ⟨_,hd,he⟩ := val _ hn
    exact represented_truth P hd he gen gp
  have read := read_value fair P gen gp sj ay py mr rr law codes.2.1 mh me pre tests tab
  obtain ⟨total,packed⟩ := finite_readout fair P gen ay tab pack read
  exact ⟨total,read_signed fair P gen name cx packed⟩

def GroundFamily (p X τ Q q F M T : V.obj) :=
  RatioCodes V Q q ∧ (∃ A, V.Map F X A) ∧ (∃ B, V.Map M X B) ∧
  (∃ C, V.Map T X C) ∧ ValueFamily P p X τ F ∧
  ∀ i, V.mem i X → NormalName P (V.app F i) (V.app M i) ∧
    GroundEntry fair P p q (V.app M i) (V.app T i)

theorem family_graph (hp : Positive V.toSets b μ p) (tot : GraphBelow P p X τ) :
    ∃ Q q F M T, GroundFamily fair P p X τ Q q F M T := by
  obtain ⟨_,F,mF,hF⟩ := value_names P tot
  obtain ⟨_,M,mM,hM⟩ := normalize_map P mF
  obtain ⟨Q,q,codes⟩ := ratio_codes V
  obtain ⟨_,T,mT,hT⟩ := collect_entries fair P hp codes mM
  exact ⟨Q,q,F,M,T,codes,⟨_,mF⟩,⟨_,mM⟩,⟨_,mT⟩,hF,fun i hi => ⟨hM _ hi,hT _ hi⟩⟩

theorem family_member (fam : GroundFamily fair P p X τ Q q F M T) (hi : V.mem i X) :
    ∃ e s y c r h d f U H Z,
      V.app T i = stamp V e s y c r h d f U H Z ∧
      Cert V V.omega V.empty V.one V.two P.carrier P.edges j x b μ p q (V.app M i)
        e s y c r h d f U H Z ∧
      ∀ {G : Set V.obj} (g : Generic (randomOrder V.laws fair.2.2.2.1) G), p ∈ G →
        g.name (V.app F i) = (extension P g).app (g.name τ) (check P g i) ∧
        ReadsSigned fair P g p (V.app F i) (V.app M i) d U Z := by
  obtain ⟨codes,_,_,_,vf,hc⟩ := fam
  obtain ⟨name,e,s,y,c,r,h,d,f,U,H,Z,eq,cert⟩ := hc i hi
  refine ⟨e,s,y,c,r,h,d,f,U,H,Z,eq,cert,?_⟩
  intro G g gp
  obtain ⟨val,cx⟩ := vf i hi g gp
  exact ⟨val,(check_cert fair P g codes cert name gp cx).2⟩

end
end IU11122
