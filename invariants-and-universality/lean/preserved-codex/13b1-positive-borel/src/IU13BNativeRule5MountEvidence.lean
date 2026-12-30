import IU13BNativeRule5MountSelection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {d : Book V}
variable {δ W θ Tower Tree T Clock K Sats νL x y Codes Free Largest Inside Inacc Stretch Payload
  Marks Lang Raw Names F PP Par Var EncName namedδ rankX Bound Pairs Real : V.obj}

/-- A single witness u simultaneously supplies the actual phase edge, its
typed readback, the registered tests, and both dcp computations. -/
def Evidence (V : ZFCModel.{0}) (b : GStarAtoms V) (d : Book V)
    (δ W θ Tower Sats Codes Free Largest Inside Inacc Stretch Payload Marks Raw Names F
      PP Par Var EncName namedδ rankX hist β h l k t s mark τ u : V.obj) : Prop :=
  let U := V.app Tower (V.succ β)
  let S := V.app Sats (V.succ β)
  let SLow := V.app Sats β
  let q := V.succ k
  V.mem u b.types ∧ V.atPair b.domain u τ ∧ V.atPair b.arity u (V.succ q) ∧
  u = Rule5.token V τ q (V.app Payload u) ∧
  V.atPair Marks (V.ordered s t) mark ∧ V.mem mark (V.app Payload u) ∧
  b.node u s t ∧ V.mem u b.elastic ∧
  V.mem (IITriple V l t u) d.Moves ∧ V.atPair d.A hist (IITriple V l t u) ∧
  (∃ w z, let r : GStarRound V := ⟨V.app d.Length hist,l,k,t,u,w,z,s⟩
          V.atPair d.Ranked hist (packet r) ∧
          GStarII b r rankX (V.app d.Prev hist) (V.app d.Lens hist)
            (V.app d.Words hist) (V.app d.Subtypes hist) (V.app d.Inputs hist)) ∧
  ∃ a Lq Bq Lower Signed,
    NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty q h a ∧
    (∀ i, V.mem i q → V.app a i = V.app h i) ∧
    typeTruth V (V.app Lq τ) S h (V.app Bq τ) ∧
    typeTruth V (V.app Lq τ) SLow a (V.app Lower τ) ∧
    V.mem (V.app Lower τ) (V.app W δ) ∧
    (∀ p, V.mem p (V.app Bq τ) ↔ V.mem p (V.app Payload u) ∧ Rule5FreeInPrefix V Free p q) ∧
    Rule5.Scope.SelectedDcpMinus V δ b.types Codes Raw Names F U (V.app Tower β)
      S SLow Largest Inside u τ q (V.app Lq τ) (V.app Bq τ) (V.app Lower τ) ∧
    Rule5.Scope.OriginalStretch V U Par Var (V.app W V.omega) q τ (V.power PP)
      (Rule5.Frame.child V) (Rule5.Frame.masks V) EncName namedδ δ h ∧
    Rule5.Scope.RankedTests V W τ q (V.app Lq τ) (V.app Bq τ) (V.app Payload u) S h
      Largest Inside Inacc Stretch ∧
    StrongBelow V δ Signed τ ∧
    ∀ j, V.mem j δ → ∃ α E, V.mem j α ∧ V.mem α δ ∧ V.mem τ α ∧ Inaccessible V α ∧
      Rule5.DerivedLowerAt V U δ W θ τ j α Signed Lq Lower E ∧
      ScopedCanonicalPackedStrengthNames V U (V.app Tower β) V.omega Par Var β
        j a τ α E (V.power PP) (Rule5.Frame.child V) (Rule5.Frame.masks V) EncName namedδ δ

end IU13B1.NativeGstar.Rule5Mount

