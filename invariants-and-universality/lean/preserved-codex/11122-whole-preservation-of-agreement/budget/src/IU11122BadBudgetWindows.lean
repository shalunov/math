import IU11122LengthPrefixOrder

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

/-- A non-padding entry at a specified row and column is backed by
one of the queries in the window. -/
def SupportedRow (V : ZFCModel.{0}) (q W m k p : V.obj) :=
  ∀ j a, V.mem j k → V.atPair p j a → a ≠ openPad V → ∃ i, V.mem i W ∧ QueryAt V q i m j a

theorem dQuerySlot (V : ZFCModel.{0}) (q i m j a : Nat) :
    V.D (fun s => QueryAt V (s q) (s i) (s m) (s j) (s a)) := by
  unfold QueryAt
  repeat' first | apply liftatPair | apply tOrdered | apply tIndex

theorem dSupportedRow (V : ZFCModel.{0}) (q W m k p : Nat) :
    V.D (fun s => SupportedRow V (s q) (s W) (s m) (s k) (s p)) := by
  unfold SupportedRow openPad
  repeat' first | apply dQuerySlot | apply D.atom | apply D.atPair | apply D.neg | apply D.imp | apply D.every | apply D.some | apply D.both | apply lifteq | apply tIndex | apply tOrdered | apply tEmpty

def BudgetViolation (V : ZFCModel.{0}) (q J h W : V.obj) :=
  (∃ i j m n a b, V.mem i W ∧ V.mem j W ∧ QueryAt V q i m n a ∧
      QueryAt V q j m n b ∧ a ≠ b) ∨
  ∃ m k p s u, V.mem m V.omega ∧ m ≠ V.empty ∧ V.mem k V.omega ∧ V.Map p V.omega J ∧
    SupportedRow V q W m k p ∧ RawCharges V h p s ∧ V.atPair s k u ∧
    V.mem (V.ordered V.one m) u

theorem dBudgetViolation (V : ZFCModel.{0}) (q J h W : Nat) :
    V.D (fun z => BudgetViolation V (z q) (z J) (z h) (z W)) := by
  unfold BudgetViolation
  repeat' first | apply dQuerySlot | apply dSupportedRow | apply dRawCharges | apply D.atPair | apply D.atom | apply D.neg | apply D.either | apply liftgraph | apply D.both | apply D.some | apply lifteq | apply liftatom | apply tOrdered | apply tIndex | apply tEmpty | apply tOne | apply tOmega

def Fired (V : ZFCModel.{0}) (f i y : V.obj) := ∃ e, V.atPair f i e ∧ V.mem y e

def WindowFires (V : ZFCModel.{0}) (f W y : V.obj) :=
  ∀ i, V.mem i W → Fired V f i y

theorem dWindowFires (V : ZFCModel.{0}) (f W y : Nat) :
    V.D (fun z => WindowFires V (z f) (z W) (z y)) := by
  unfold WindowFires Fired
  int16410

theorem fired_iff (mf : V.Map f V.omega b) (mi : V.mem i V.omega) :
    Fired V f i y ↔ V.mem y (V.app f i) := by
  constructor
  · rintro ⟨e,t,h⟩
    rwa [map_at mf t]
  exact fun m => ⟨_,(mf.2 _ mi).2,m⟩

theorem finite_extend {L : V.obj}
    (fin : ∀ w, V.mem w L ↔ FiniteSubset V.toSets w V.omega)
    (mw : V.mem W L) (fire : WindowFires V f W y)
    (mi : V.mem i V.omega) (fi : Fired V f i y) :
    ∃ U, V.mem U L ∧ V.sub W U ∧ V.mem i U ∧ WindowFires V f U y := by
  obtain ⟨u,un⟩ := union_set V W (V.singleton i)
  have fw := (fin _).mp mw
  have fs := finite_singleton V.laws mi
  have fu : FiniteSubset V.toSets u V.omega :=
    ⟨fun z mz => ((un _).mp mz).elim (fw.1 z) (fs.1 z),finite_union fw.2 fs.2 un⟩
  exact ⟨u,(fin _).mpr fu,fun _ h => (un _).mpr (.inl h),
    (un _).mpr (.inr ((singleton_iff V.laws _ _).mpr rfl)),fun z mz =>
      ((un _).mp mz).elim (fire z) (fun m => by rw [(singleton_iff V.laws _ _).mp m]; exact fi)⟩

end
end IU11122
