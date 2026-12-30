import IU13BNativeRule5OriginalRoot
import IU13BNativeRule5OriginalMove
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 80000000
set_option maxRecDepth 10000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.RankClock.Rule5
open HistoryMark
variable {V : ZFCModel.{0}}

/-- Universal selected history law at the initial rank. -/
def RootLaw (V : ZFCModel.{0}) (Atoms : GStarAtoms V)
    (δ W θ Tower Tree T K Rank Sats νL Codes Free Largest Inside Inacc Stretch Payload Marks Raw
      Names F PP Par Var EncName namedδ : V.obj) : Prop :=
  ∀ PrevT LensT WordsT SubtypesT InputsT H Length Prev Lens Words Subtypes Inputs rankX SLow hist
      n prev lens words subtypes xs U S g,
    (V.Map Length H V.omega) →
    (V.Map Prev H PrevT) →
    (V.Map Lens H LensT) →
    (V.Map Words H WordsT) →
    (V.Map Subtypes H SubtypesT) →
    (V.Map Inputs H InputsT) →
    (V.mem hist H) →
    (V.atPair Length hist n) →
    (V.atPair Prev hist prev) →
    (V.atPair Lens hist lens) →
    (V.atPair Words hist words) →
    (V.atPair Subtypes hist subtypes) →
    (V.atPair Inputs hist xs) →
    (V.mem n V.omega) →
    (V.Map xs n Atoms.X) →
    (V.Map subtypes n Atoms.types) →
    (n ≠ V.empty → V.mem prev Atoms.types) →
    (V.atPair Rank (V.succ νL) U) →
    (V.atPair Sats (V.succ νL) S) →
    (V.Map g V.omega U) →
    (V.atPair g V.empty Tree) →
    (V.atPair g V.one νL) →
    (V.mem (V.succ νL) (V.succ θ)) →
    (V.mem δ νL) →
    (U = V.app Tower (V.succ νL)) →
    (V.atPair Rank νL (V.app Tower νL)) →
    (V.atPair Sats νL SLow) →
    (V.mem Tree (V.app Tower νL)) →
    (V.mem rankX δ) →
    (V.mem (emptyPackedRoot V) T) →
    (V.atPair K (emptyPackedRoot V) V.empty) →
    ∃ Moves Packets Ranked mark, HistoryMoves V Atoms.types Moves ∧
      HistoryPackets V Atoms.types Atoms.X Packets ∧
      V.Rel H Packets Ranked (HistoryPacketAt V Length Inputs Atoms.X) ∧
      V.atPair Marks (V.ordered V.empty V.empty) mark ∧
      Rule5FreeInPrefix V Free mark V.two ∧
      (V.atPair S mark g ↔ V.mem (V.ordered (emptyPackedRoot V) (V.ordered V.empty V.empty)) Tree) ∧
      V.mem (V.ordered (emptyPackedRoot V) (V.ordered V.empty V.empty)) Tree ∧
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V U δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y U) r nativeLargestFormula) ∧
    (∀ i, V.mem i V.one → ∃ y, V.mem y U ∧ V.mem (V.app g i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank νL (V.app Tower νL) ∧ V.atPair Sats νL SLow ∧
      NativePaddedDcpPrefix V (V.app Tower νL) V.omega V.empty V.one g a ∧
      (∀ i, V.mem i V.one → V.app a i = V.app g i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S g (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p V.one) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p V.one) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p V.one)) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S g (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app W δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ StrongBelow V δ Signed τ ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed τ (derivedCutoff V α) ∧
            DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F U (V.app Tower νL)
            S SLow Largest Inside u τ V.one (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E₀ ∧
            ScopedCanonicalPackedStrengthNames V U (V.app Tower νL) V.omega Par Var νL
              j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u V.two ∧
          u = token V τ V.one (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p V.two) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p V.one) ∧
          V.mem u Atoms.root ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free V.one (V.app Lq τ) S g Largest Inside Inacc Stretch) ∧
          V.mem (IITriple V V.empty V.empty u) Moves ∧
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n V.empty V.empty V.empty u w x V.empty) ∧
          V.mem mark (V.app L τ) ∧ Atoms.node u V.empty V.empty ∧
          Scope.OriginalStretch V U Par Var (V.app W V.omega) V.one τ (V.power PP)
            (Frame.child V) (Frame.masks V) EncName namedδ δ g ∧
          Scope.RankedTests V W τ V.one (V.app Lq τ) (V.app Bq τ) (V.app Payload u) S g
            Largest Inside Inacc Stretch ∧
          V.mem u Atoms.elastic ∧ V.atPair A hist (IITriple V V.empty V.empty u)

/-- Universal successor-arity law on the visible packed prefix.
The β+3 and β+1 assignments retain the same final ordinal β. -/
def MoveLaw (V : ZFCModel.{0}) (Atoms : GStarAtoms V)
    (δ W θ Tower Tree T Clock K Rank Sats Ranks Top Codes Free Largest Inside Inacc Stretch Payload
      Marks Lang Raw Names F PP Par Var EncName namedδ : V.obj) : Prop :=
  ∀ PrevT LensT WordsT SubtypesT InputsT H Length Prev Lens Words Subtypes Inputs rankX SLow hist
      n l k t s prev lens words subtypes xs i branch WordStock β Low High C₀ T₀ S₀ S₁ g h f Γ
      v m leftBits rightBits aux win pref trace,
    (V.Map Length H V.omega) →
    (V.Map Prev H PrevT) →
    (V.Map Lens H LensT) →
    (V.Map Words H WordsT) →
    (V.Map Subtypes H SubtypesT) →
    (V.Map Inputs H InputsT) →
    (V.mem hist H) →
    (V.atPair Length hist n) →
    (V.atPair Prev hist prev) →
    (V.atPair Lens hist lens) →
    (V.atPair Words hist words) →
    (V.atPair Subtypes hist subtypes) →
    (V.atPair Inputs hist xs) →
    (V.mem n V.omega) →
    (V.Map lens n V.omega) →
    (V.Map words n WordStock) →
    (V.Map subtypes n Atoms.types) →
    (V.atPair lens l i) →
    (k = V.succ i) →
    (V.Map (V.app words l) i V.omega) →
    (V.Map t k V.omega) →
    (V.Map branch V.omega V.omega) →
    (V.sub (V.app words l) branch) →
    (V.sub t branch) →
    (V.Map xs n Atoms.X) →
    (V.Map s k Atoms.X) →
    (V.sub s xs) →
    (V.atPair Atoms.arity (V.app subtypes l) (V.succ (V.succ i))) →
    (V.mem prev Atoms.types) →
    (V.Ordinal β) →
    (V.mem (V.succ β) Ranks) →
    (V.mem (V.succ (V.succ (V.succ β))) Ranks) →
    (V.sub Low Top) →
    (V.sub High Top) →
    (V.atPair Rank (V.succ β) Low) →
    (V.atPair Rank (V.succ (V.succ (V.succ β))) High) →
    (V.atPair Lang (V.app subtypes l) C₀) →
    (V.atPair Payload (V.app subtypes l) T₀) →
    (V.atPair Sats (V.succ (V.succ (V.succ β))) S₀) →
    (V.atPair Sats (V.succ β) S₁) →
    (V.Map g V.omega High) →
    (V.Map h V.omega Low) →
    (∀ c, V.mem c T₀ ↔ V.mem c C₀ ∧ V.atPair S₀ c g) →
    (V.Map f k Γ) →
    (NativeRule6Tuple V Tree f i β g) →
    (NativeRule6Tuple V Tree f k β h) →
    (V.mem (V.succ β) (V.succ θ)) →
    (V.mem δ β) →
    (Low = V.app Tower (V.succ β)) →
    (V.atPair Rank β (V.app Tower β)) →
    (V.atPair Sats β SLow) →
    (V.mem Tree (V.app Tower β)) →
    (∀ j, V.mem j k → V.mem (V.ordered j (V.app f j)) (V.app Tower β)) →
    (V.mem rankX δ) →
    (V.mem v (V.app W δ)) →
    (V.mem m V.omega) →
    (k = V.app Clock m) →
    (v = PackNode V m leftBits rightBits aux win pref trace) →
    (V.mem v T) →
    (V.atPair K v (V.app Clock m)) →
    (∀ i, V.mem i m →
      (V.app xs (V.app Clock i) = V.one ↔ V.mem i leftBits) ∧
      (V.app xs (V.succ (V.app Clock i)) = V.one ↔ V.mem i rightBits)) →
    ∃ Moves Packets Ranked mark, HistoryMoves V Atoms.types Moves ∧
      HistoryPackets V Atoms.types Atoms.X Packets ∧
      V.Rel H Packets Ranked (HistoryPacketAt V Length Inputs Atoms.X) ∧
      V.atPair Marks (V.ordered s t) mark ∧
      Rule5FreeInPrefix V Free mark (V.succ (V.succ k)) ∧
      (V.atPair S₁ mark h ↔ V.mem (V.ordered v (V.ordered k t)) Tree) ∧
      V.mem (V.ordered v (V.ordered k t)) Tree ∧
    ∃ A, V.Rel H Moves A (CodedHistoryII V V.omega V.empty Atoms.X Atoms.types Atoms.arity
      Atoms.domain Atoms.elastic Atoms.root Atoms.exceeds Payload Marks Ranked
      Length Prev Lens Words Subtypes Inputs rankX) ∧
      OriginalIIRowRead V Atoms hist Moves A Ranked Length rankX (V.app Prev hist)
        (V.app Lens hist) (V.app Words hist) (V.app Subtypes hist) (V.app Inputs hist) ∧
    RankInaccessibleAt V Low δ ∧
    (∀ r, sharpClassSat V.mem (fun y => V.mem y Low) r nativeLargestFormula) ∧
    (∀ i, V.mem i (V.succ k) → ∃ y, V.mem y Low ∧ V.mem (V.app h i) y) ∧
    ∃ a L B R P Lq Bq Lower Truth Cut Signed,
      V.atPair Rank β (V.app Tower β) ∧ V.atPair Sats β SLow ∧
      NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty (V.succ k) h a ∧
      (∀ i, V.mem i (V.succ k) → V.app a i = V.app h i) ∧
      V.Map L δ (V.power Codes) ∧ V.Map B δ (V.power Codes) ∧
      (∀ i, V.mem i δ → ∀ p, V.mem p (V.app L i) ↔
        V.mem p Codes ∧ ordinaryFrozenLanguagePair V (V.app W i) i p) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app L i) S₁ h (V.app B i)) ∧
      V.sub R Raw ∧ V.Product R Names P ∧
      (∀ p, V.mem p P ↔ V.mem p Codes ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
      V.Map Lq δ (V.power P) ∧ V.Map Bq δ (V.power P) ∧
      (∀ i, V.mem i δ →
        (∀ p, V.mem p (V.app Lq i) ↔ V.mem p (V.app L i) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
        (∀ p, V.mem p (V.app Bq i) ↔ V.mem p (V.app B i) ∧ Rule5FreeInPrefix V Free p (V.succ k))) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) S₁ h (V.app Bq i)) ∧
      V.Map Lower δ (V.power P) ∧
      (∀ i, V.mem i δ → typeTruth V (V.app Lq i) SLow a (V.app Lower i)) ∧
      (∀ p i, V.mem (V.ordered p i) Truth ↔
        V.mem i δ ∧ V.mem p (V.app Lq i) ∧ V.atPair SLow p a) ∧
      (∀ p, V.mem p Cut ↔ V.mem p P ∧ V.mem p (V.app W δ)) ∧
      FrozenTags V Cut Truth V.empty V.one Signed ∧ V.sub Signed (V.app W δ) ∧
      ∀ ζ, V.mem ζ δ →
        ∃ τ u, V.mem ζ τ ∧ V.mem τ δ ∧ Inaccessible V τ ∧ StrongBelow V δ Signed τ ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            V.mem (derivedCutoff V α) δ ∧ Strength V δ Signed τ (derivedCutoff V α) ∧
            DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀) ∧
          V.mem (V.app Lower τ) (V.app W δ) ∧
          Scope.SelectedDcpMinus V δ Atoms.types Codes Raw Names F Low (V.app Tower β)
            S₁ SLow Largest Inside u τ (V.succ k) (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) ∧
          (∀ j, V.mem j δ → ∃ α E₀, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
            DerivedLowerAt V Low δ W θ τ j α Signed Lq Lower E₀ ∧
            ScopedCanonicalPackedStrengthNames V Low (V.app Tower β) V.omega Par Var β
              j a τ α E₀ (V.power PP) (Frame.child V) (Frame.masks V) EncName namedδ δ) ∧
          V.mem u Atoms.types ∧ V.atPair Atoms.domain u τ ∧ V.atPair Atoms.arity u (V.succ (V.succ k)) ∧
          u = token V τ (V.succ k) (V.app Payload u) ∧
          (∀ p, V.mem p (V.app Payload u) ↔ V.mem p (V.app B τ) ∧ Rule5FreeInPrefix V Free p (V.succ (V.succ k))) ∧
          (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p (V.succ k)) ∧
          V.atPair Atoms.exceeds u (V.app subtypes l) ∧
          (V.mem u Atoms.elastic ↔ Rule5Tests V Free (V.succ k) (V.app Lq τ) S₁ h Largest Inside Inacc Stretch) ∧
          V.mem (IITriple V l t u) Moves ∧
            (∃ pkt w x, V.atPair Ranked hist pkt ∧ RoundFields V pkt n l k t u w x s) ∧
          V.mem mark (V.app L τ) ∧ Atoms.node u s t ∧
          Scope.OriginalStretch V Low Par Var (V.app W V.omega) (V.succ k) τ (V.power PP)
            (Frame.child V) (Frame.masks V) EncName namedδ δ h ∧
          Scope.RankedTests V W τ (V.succ k) (V.app Lq τ) (V.app Bq τ) (V.app Payload u) S₁ h
            Largest Inside Inacc Stretch ∧
          V.mem u Atoms.elastic ∧ V.atPair A hist (IITriple V l t u)

end IU13B1.RankClock.Rule5
