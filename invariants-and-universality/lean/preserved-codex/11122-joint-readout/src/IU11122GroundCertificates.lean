import IU11122RowsRule

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

/-- All fields that can be collected are defined by formulas in the
ground universe. No generic or externally selected sequence occurs. -/
def Cert (V : ZFCModel.{0}) (ω nul one' two C E j x b μ p q σ e s y c r h d f U H Z : V.obj) :=
  BankRule V ω nul C E b μ p σ q e ∧ FactorRule V ω two j x b e s y c r h ∧
  RowsRule V ω nul one' x b μ s y c r h q d f U H Z

theorem dCert (V : ZFCModel.{0}) (ω nul one' two C E j x b μ p q σ e s y c r h d f U H Z : Nat) :
    V.D (fun t => Cert V (t ω) (t nul) (t one') (t two) (t C) (t E) (t j)
      (t x) (t b) (t μ) (t p) (t q) (t σ) (t e) (t s) (t y) (t c) (t r) (t h)
      (t d) (t f) (t U) (t H) (t Z)) :=
  (dBankRule V ω nul C E b μ p σ q e).both
    ((dFactorRule V ω two j x b e s y c r h).both
      (dRowsRule V ω nul one' x b μ s y c r h q d f U H Z))

def stamp (V : ZFCModel.{0}) (e s y c r h d f U H Z : V.obj) :=
  V.ordered (V.ordered e s) (V.ordered (V.ordered (V.ordered y c) (V.ordered r h))
    (V.ordered (V.ordered d f) (V.ordered U (V.ordered H Z))))

theorem dStamp (V : ZFCModel.{0}) (a e s y c r h d f U H Z : Nat) :
    V.D (fun t => t a = stamp V (t e) (t s) (t y) (t c) (t r) (t h) (t d)
      (t f) (t U) (t H) (t Z)) := by
  unfold stamp
  apply lifteq
  all_goals repeat' first | apply tIndex | apply tOrdered

def RecordAt (V : ZFCModel.{0}) (ω nul one' two C E j x b μ p q σ a : V.obj) :=
  ∃ e s y c r h d f U H Z, a = stamp V e s y c r h d f U H Z ∧
    Cert V ω nul one' two C E j x b μ p q σ e s y c r h d f U H Z

theorem dRecordAt (V : ZFCModel.{0}) (ω nul one' two C E j x b μ p q σ a : Nat) :
    V.D (fun t => RecordAt V (t ω) (t nul) (t one') (t two) (t C) (t E)
      (t j) (t x) (t b) (t μ) (t p) (t q) (t σ) (t a)) := by
  unfold RecordAt
  repeat' first | apply dStamp | apply dCert | apply D.both | apply D.some

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

def GroundEntry (p q σ a : V.obj) :=
  RecordAt V V.omega V.empty V.one V.two P.carrier P.edges j x b μ p q σ a

theorem entry_exists (hp : Positive V.toSets b μ p) (codes : RatioCodes V Q q)
    (σ : V.obj) : ∃ a, GroundEntry fair P p q σ a := by
  have alg : Algebra V j x b := ⟨fair.2.1,fair.2.2.1⟩
  have pr := fair.2.2.2.1
  obtain ⟨e,me,val⟩ := assemble alg pr P hp σ codes.2.1
  obtain ⟨s,y,c,r,h,_,_,sj,sm,ay,mr,rr,mh,pre,_⟩ := sequence_readout alg me
  obtain ⟨ν,py,law⟩ := push_probability pr ay.2.1 mr
  obtain ⟨d,f,U,H,tab⟩ := make_tables ay py codes mh
  obtain ⟨Z,pack⟩ := pack_tables tab
  exact ⟨_,e,s,y,c,r,h,d,f,U,H,Z,rfl,(bank_rule codes.2.1).mpr ⟨me,val⟩,
    (factor_rule alg me).mpr ⟨sj,sm,ay,mr,rr,mh,pre⟩,row_rule_intro pr mr law tab pack⟩

theorem collect_entries (hp : Positive V.toSets b μ p) (codes : RatioCodes V Q q)
    (mN : V.Map F X Y) :
    ∃ W T, V.Map T X W ∧ ∀ i, V.mem i X →
      GroundEntry fair P p q (V.app F i) (V.app T i) := by
  let rel : GroundRelation V := fun a i z => ∃ σ, V.atPair (a 0) i σ ∧
    RecordAt V (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10)
      (a 11) (a 12) σ z
  have dr : InternallyCodedRelation V rel := by
    intro idx i z
    unfold rel
    apply D.some
    apply D.both (D.atPair V (idx 0+1) (i+1) 0)
    apply dRecordAt
  let env := push F (push V.omega (push V.empty (push V.one (push V.two
    (push P.carrier (push P.edges (push j (push x (push b (push μ (push p (V.env q))))))))))))
  obtain ⟨W,T,mt,sel⟩ := collect_graph dr env (X := X) (by
    intro i hi
    obtain ⟨a,ha⟩ := entry_exists fair P hp codes (V.app F i)
    exact ⟨a,_,(mN.2 _ hi).2,ha⟩)
  refine ⟨W,T,mt,fun i hi => ?_⟩
  obtain ⟨σ,e,a⟩ := sel i hi
  have eq : V.app F i = σ := map_at mN e
  rw [eq]
  exact a

end
end IU11122
