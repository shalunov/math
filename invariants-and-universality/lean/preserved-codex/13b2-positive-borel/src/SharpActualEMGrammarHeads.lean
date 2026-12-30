import SharpActualEMFingerprintPrelude
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The restricted grammar may use different tables and different
ranks. Its coverage requirement refers only to a rooted finite
fingerprint, without mentioning valuations or truth. -/
structure SharpEMParserRoots (V : ZFCModel.{0}) (C : V.obj) : Prop where
  valid : ∀ c, V.mem c C → ∃ P e k i,
    V.Product V.omega V.omega P ∧ V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
    V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
    sharpParserRanks V (sharpChildrenTags V) e k ∧ sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
    ∀ j, V.mem j V.omega → V.mem (V.ordered (V.ordered e k) j) C
  realize : ∀ P e k i B b D, V.Product V.omega V.omega P →
    V.Map e V.omega (V.power P) → V.Map k V.omega V.omega →
    sharpParserRanks V (sharpChildrenTags V) e k → sharpCodeGrammar V V.omega (sharpLiteralMasks V) e →
    sharpSyntaxFingerprint V e i B b D →
    ∃ e' k', sharpSyntaxFingerprint V e' i B b D ∧
      ∀ j, V.mem j B → V.mem (V.ordered (V.ordered e' k') j) C

/-- A grammar in the ordinary parameter slots of sharpFNewHistory.
Only rooted finite representatives are required. In particular the
syntactic stock need not contain every ambient real. -/
structure SharpEMGrammarAt (V : ZFCModel.{0}) (A : V.obj) (w : Nat → V.obj) (K : V.obj) : Prop where
  intro ::
  omega : w 1 = V.omega
  zero : w 2 = V.empty
  marked : w 8 = A
  tail : ∀ n, w (n+12) = V.empty
  codes : SharpEMParserRoots V (w 0)
  el : V.Rel (w 0) V.omega (w 3) (sharpRootRead V (sharpTag V 0))
  er : V.Rel (w 0) V.omega (w 4) (sharpRootRead V (sharpTag V 1))
  ml : V.Rel (w 0) V.omega (w 5) (sharpRootRead V (sharpTag V 2))
  mr : V.Rel (w 0) V.omega (w 6) (sharpRootRead V (sharpTag V 3))
  mk : V.Rel (w 0) V.omega (w 7) (sharpRootRead V (sharpTag V 4))
  fl : V.Rel (w 0) (w 0) (w 9) (sharpChildRead V (sharpTag V 5))
  fr : V.Rel (w 0) (w 0) (w 10) (sharpChildRead V (sharpTag V 6))
  body : V.Rel (w 0) (w 0) (w 11) (sharpChildRead V (sharpTag V 7))
  rank : V.Map K (w 0) V.omega
  lower : ∀ c d, V.mem c (w 0) → V.mem d (w 0) →
    V.atPair (w 9) c d ∨ V.atPair (w 10) c d ∨ V.atPair (w 11) c d →
    V.mem (V.app K d) (V.app K c)

def sharpEMMountedGrammar (V : ZFCModel.{0}) (A H F : V.obj) (v : Nat → V.obj) : Prop :=
  (∀ n, V.mem (v n) H) ∧ ∃ K, SharpEMGrammarAt V A (fun n => V.app F (v n)) K

end IU13B2.Dyadic.InternalTree.Loom
