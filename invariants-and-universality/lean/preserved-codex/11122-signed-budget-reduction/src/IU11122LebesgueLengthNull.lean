import IU11122OpenLengthGraph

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

theorem dLengthGraph (V : ZFCModel.{0}) (J g : Nat) :
    V.D (fun z => LengthGraph V (z J) (z g)) := by
  have raw : V.D (fun z => (∃ T, V.Map (z g) (z J) T) ∧
      ∀ i, V.mem i (z J) → ∃ w, V.atPair (z g) i w ∧ OpenLength V i w) := by
    repeat' first | apply D.graph | apply dOpenLength | apply D.atPair |
      apply D.every | apply D.some | apply D.both | apply D.imp | apply D.atom
  apply raw.congr
  intro z
  constructor
  · rintro ⟨⟨T,m⟩,sel⟩
    refine ⟨⟨T,m⟩,fun i mi => ?_⟩
    obtain ⟨w,hw,le⟩ := sel i mi
    rwa [map_at m hw]
  rintro ⟨⟨T,m⟩,sel⟩
  exact ⟨⟨T,m⟩,fun i mi => ⟨_,(m.2 _ mi).2,sel _ mi⟩⟩

/-- Cover in the literal signed rational topology with no measure parameter.
The upper test is strict, using a smaller nonmember of the point cut. -/
def IntervalHits (V : ZFCModel.{0}) (Z p : V.obj) :=
  ∀ y, V.mem y Z → ∃ n l r, V.mem n V.omega ∧
    V.atPair p n (openPair V l r) ∧ OpenTest V l r y

theorem dIntervalHits (V : ZFCModel.{0}) (Z p : Nat) :
    V.D (fun z => IntervalHits V (z Z) (z p)) := by
  unfold IntervalHits openPair
  repeat' first | apply dOpenTest | apply D.atom | apply D.every | apply D.imp |
    apply D.some | apply D.both | apply liftatPair | apply liftatom | apply tIndex |
    apply tOrdered | apply tOne | apply tOmega

def PrefixCeiling (V : ZFCModel.{0}) (s q : V.obj) :=
  ∀ n u, V.mem n V.omega → V.atPair s n u → ¬ V.mem q u

theorem dPrefixCeiling (V : ZFCModel.{0}) (s q : Nat) :
    V.D (fun z => PrefixCeiling V (z s) (z q)) := by
  unfold PrefixCeiling
  repeat' first | apply D.every | apply D.neg | apply D.imp | apply D.atPair |
    apply D.atom | apply liftatom | apply tIndex | apply tOmega

/-- Internal rational-open length outer nullity. For each positive internal
m one omega sequence covers Z and every finite sum of its lengths is ≤1/m.
The same catalog and length function are used at every precision. -/
def LebesgueLengthNull (V : ZFCModel.{0}) (Z : V.obj) :=
  ∃ J g, OpenCatalog V J ∧ LengthGraph V J g ∧
    ∀ m, V.mem m V.omega → m ≠ V.empty →
      ∃ p s, V.Map p V.omega J ∧ IntervalHits V Z p ∧
        RawCharges V g p s ∧ PrefixCeiling V s (V.ordered V.one m)

theorem dLebesgueLengthNull (V : ZFCModel.{0}) (Z : Nat) :
    V.D (fun z => LebesgueLengthNull V (z Z)) := by
  have ceil (s m : Nat) :
      V.D (fun z => PrefixCeiling V (z s) (V.ordered V.one (z m))) := by
    unfold PrefixCeiling
    repeat' first | apply D.every | apply D.neg | apply D.imp | apply D.atPair |
      apply liftatom | apply tIndex | apply tOrdered | apply tOne | apply tOmega
  unfold LebesgueLengthNull
  repeat' first | apply dOpenCatalog | apply dLengthGraph | apply dIntervalHits |
    apply dRawCharges | apply ceil | apply liftgraph | apply D.some | apply D.both | apply D.every |
    apply D.neg | apply D.imp | apply liftatom | apply lifteq |
    apply tIndex | apply tEmpty | apply tOmega

theorem raw_length_totals (len : LengthGraph V J g) (mp : V.Map p V.omega J) :
    RawCharges V g p s ↔ Totals V g p s := by
  obtain ⟨_,mg⟩ := len.1
  constructor
  · rintro ⟨⟨T,ms⟩,start,step⟩
    refine ⟨⟨T,ms⟩,map_at ms start,?_⟩
    intro n mn
    obtain ⟨a,e,u,v,sa,pe,gu,sv,ca,ad⟩ := step n mn
    rw [map_at ms sa,map_at mp pe,map_at mg gu,map_at ms sv]
    exact ⟨ca,ad⟩
  rintro ⟨⟨T,ms⟩,start,step⟩
  have init := (ms.2 _ V.laws.infinity.1.1).2
  rw [start] at init
  refine ⟨⟨T,ms⟩,init,fun n mn => ?_⟩
  have e := mp.2 _ mn
  exact ⟨_,_,_,_,(ms.2 _ mn).2,e.2,(mg.2 _ e.1).2,
    (ms.2 _ (V.laws.infinity.1.2 _ mn)).2,step _ mn⟩

theorem interval_hits_cover (sub : V.sub Z S) (book : OpenBook V S c J H)
    (mp : V.Map p V.omega J) (hit : IntervalHits V Z p) :
    ∃ f, OpenCover V J H c Z p f := by
  obtain ⟨f,ls,dec⟩ := make_event_list book mp
  refine ⟨f,ls,fun y my => ?_⟩
  obtain ⟨n,l,r,mn,tag,tst⟩ := hit y my
  exact ⟨n,mn,(dec n mn y).mpr ⟨sub y my,l,r,map_at mp tag,tst⟩⟩

end
end IU11122
