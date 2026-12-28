import IU11121RowsRecord
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}


def ValidOrder (V : ZFCModel.{0}) (c e : V.obj) :=
  (∀ x y, V.atPair e x y → V.mem x c ∧ V.mem y c) ∧
  (∀ x, V.mem x c → V.atPair e x x) ∧
    ∀ x y z, V.atPair e x y → V.atPair e y z → V.atPair e x z

theorem valid_order (P : Presentation O) : ValidOrder V P.carrier P.edges :=
  ⟨fun _ _ h => ⟨(P.valid _).mpr ((P.edge _ _).mp h).1,(P.valid _).mpr ((P.edge _ _).mp h).2.1⟩,
    fun _ m => (P.edge _ _).mpr (Forcing.self ((P.valid _).mp m)),
    fun _ _ _ u v => (P.edge _ _).mpr (((P.edge _ _).mp u).trans ((P.edge _ _).mp v))⟩

def decodedOrder (h : ValidOrder V c e) : Forcing.Order V.toSets where
  valid p := V.mem p c
  below p q := V.atPair e p q
  refl := h.2.1
  trans := fun _ _ _ => h.2.2 _ _ _

def decodedPresentation (h : ValidOrder V c e) : Presentation (V:=V) (decodedOrder h) where
  carrier := c
  edges := e
  valid _ := Iff.rfl
  edge _ _ := ⟨fun k => ⟨(h.1 _ _ k).1,(h.1 _ _ k).2,k⟩,fun k => k.2.2⟩

def NameRoom (V : ZFCModel.{0}) (f H B : V.obj) :=
  V.isTrans H ∧ V.mem f H ∧ ∃ T, V.Product H H T ∧ ∀ z, V.mem z B ↔ V.sub z T

def ExactSegment (V : ZFCModel.{0}) (i f B c e om : V.obj) :=
  ∃ C E A R, RecordColumns V i f C E A R ∧
    (∀ p, V.mem p c ↔ inSegment V i C E A B om p) ∧
    ∀ p q, V.atPair e p q ↔ V.mem p c ∧ V.mem q c ∧ extendsSegment V i E R p q

def NamedBy (V : ZFCModel.{0}) (φ ψ : Formula) (Z i c e a b : V.obj) :=
  (V.mem i Z → NamesOrder V φ c e a b) ∧ (¬V.mem i Z → NamesOrder V ψ c e a b)

def MeasureRule (V : ZFCModel.{0}) (φ ψ : Formula) : GroundStep V :=
  fun z i f y => ∃ H B c e a b, y = stageRecord V H B c e a b ∧ NameRoom V f H B ∧
    ValidOrder V c e ∧ V.mem (z 2) c ∧ ExactSegment V i f B c e (z 1) ∧
    NamedBy V φ ψ (z 0) i c e a b

theorem exactSegmentD (V : ZFCModel.{0}) (i f B c e om : ℕ) :
    V.D (fun z => ExactSegment V (z i) (z f) (z B) (z c) (z e) (z om)) := by
  unfold ExactSegment
  repeat' first | apply columnsD | apply dInSegment | apply dExtendsSegment |
    apply D.atom | apply D.atPair | apply D.every | apply D.some | apply D.both | apply D.iff

theorem measureRuleD (V : ZFCModel.{0}) (φ ψ : Formula) :
    StepCode V (MeasureRule V φ ψ) := by
  intro ι i f y
  unfold MeasureRule ValidOrder NameRoom NamedBy Sets.isTrans Sets.Product
  repeat' first | apply recordD | apply exactSegmentD | apply dNamesOrder | apply D.atom |
    apply D.atPair | apply D.orderedEq | apply D.sub | apply D.every | apply D.some |
    apply D.both | apply D.neg | apply D.imp | apply D.iff

def measureEnv (V : ZFCModel.{0}) (Z : V.obj) := push Z (push V.omega (V.env V.empty))
def MeasureHistory (V : ZFCModel.{0}) (φ ψ : Formula) (Z J f : V.obj) :=
  History V (MeasureRule V φ ψ) (measureEnv V Z) J f

theorem MeasureHistory.records (hist : MeasureHistory V φ ψ Z J f) : HasRecords V J f := by
  intro i mi
  obtain ⟨r,y,_,at',H,B,c,e,a,b,eq,_⟩ := hist.2 _ mi
  exact ⟨H,B,c,e,a,b,eq ▸ at'⟩

theorem MeasureHistory.read (hist : MeasureHistory V φ ψ Z J f)
    (mi : V.mem i J) (pre : Forcing.Prefix V.toSets f i r)
    (at' : V.atPair f i (stageRecord V H B c e a b)) :
    NameRoom V r H B ∧ ValidOrder V c e ∧ V.mem V.empty c ∧
      ExactSegment V i r B c e V.omega ∧ NamedBy V φ ψ Z i c e a b := by
  obtain ⟨_,mf⟩ := hist.1
  obtain ⟨h,u,v,w,x,y,eq,k⟩ := History.step hist mi pre
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj ((map_at mf at').symm.trans eq)
  exact k

end
end IU11121.Spectra.FreshRows
