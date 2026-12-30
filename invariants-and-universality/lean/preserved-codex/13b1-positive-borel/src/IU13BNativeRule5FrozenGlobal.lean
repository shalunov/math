import IU13BNativeRule5FrozenDirect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock.Rule5.Scope
open HistoryMark _root_.IU13B1.RankClock.Rule5.Frame
variable {V : ZFCModel.{0}}

/-- The five operand decoders and three child decoders are shared
by all moving ranks. -/
def RawDecoders (V : ZFCModel.{0}) (Raw EL ER ML MR Mk Fl Fr Bdy : V.obj) :=
    (V.Rel Raw V.omega EL (fun c a => rootOperand V c (tag V 0) a)) ∧
    (V.Rel Raw V.omega ER (fun c a => rootOperand V c (tag V 1) a)) ∧
    (V.Rel Raw V.omega ML (fun c a => rootOperand V c (tag V 2) a)) ∧
    (V.Rel Raw V.omega MR (fun c a => rootOperand V c (tag V 3) a)) ∧
    (V.Rel Raw V.omega Mk (fun c a => rootOperand V c (tag V 4) a)) ∧
    (V.Rel Raw Raw Fl (fun c d => rootChild V c (tag V 5) d)) ∧
    (V.Rel Raw Raw Fr (fun c d => rootChild V c (tag V 6) d)) ∧
    (V.Rel Raw Raw Bdy (fun c d => rootChild V c (tag V 7) d))

/-- Primitive evaluation tables of frozen_global_packet_rank_bank.
Only the body target bound from sharpChildren is needed here.
The table S is specified before the auxiliary witnesses. -/
def FrozenGlobal (V : ZFCModel.{0})
    (H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S : V.obj) :=
  ∃ LF RF BF E D Atomic Left Right Q Body,
    (V.Rel Codes Codes LF (frozenPacketEdge V Fl)) ∧
    (V.Rel Codes Codes RF (frozenPacketEdge V Fr)) ∧
    (V.Rel Codes Codes BF (frozenPacketEdge V Bdy)) ∧
    (∀ g, V.mem g E ↔ V.Map g V.omega H) ∧
    (V.Product Codes E D) ∧
    (∀ p, V.mem p Atomic ↔ V.mem p D ∧ ∃ c m g,
        p = V.ordered (V.ordered c m) g ∧ globalFrozenAtomic V EL ER ML MR Mk Par Var Global m c g) ∧
    (V.Rel D D Left (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair LF c b)) ∧
    (V.Rel D D Right (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair RF c b)) ∧
    (∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c e b, p = V.ordered c e ∧ V.atPair BF c b)) ∧
    (∀ p q, V.mem p D → V.atPair Body p q → V.mem q D) ∧
    (∀ p q, V.mem p D → V.mem q D →
      (V.atPair Body p q ↔ ∃ c b e t x, p = V.ordered c e ∧ q = V.ordered b t ∧
        V.atPair BF c b ∧ V.mem x H ∧ sharpAssignmentPush V e t x)) ∧
    (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V Atomic Left Right Q Body S p)

variable {U H P Raw Names Part Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S : V.obj}

theorem FrozenGlobal.on_substock (ev : FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (sy : Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (prod : V.Product Raw Names Codes) (sub : V.sub Part Names)
    (valid : ∀ m, V.mem m Part → ∀ j x, V.atPair m j x ∨ V.atPair Global j x → V.mem x H)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy) :
    DirectTarski V U H (tag V 2) (tag V 3) (tag V 4) (tag V 5) (tag V 6) (tag V 7)
      Par Var Global Raw Part S := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,lf,rf,bf,env,nodes,atom,l,r,q,bound,body,truth⟩ := ev
  obtain ⟨el,er,ml,mr,mk,fl,fr,bd⟩ := rd
  exact direct_of_frozen sy tr ru prod sub valid el er ml mr mk fl fr bd lf rf bf
    env nodes atom l r q bound body truth

theorem FrozenGlobal.on_stock (ev : FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S)
    (sy : Syntax V P Raw) (tr : V.isTrans U) (ru : V.sub Raw U)
    (prod : V.Product Raw Names Codes)
    (valid : ∀ m, V.mem m Names → ∀ j x, V.atPair m j x ∨ V.atPair Global j x → V.mem x H)
    (rd : RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy) :
    DirectTarski V U H (tag V 2) (tag V 3) (tag V 4) (tag V 5) (tag V 6) (tag V 7)
      Par Var Global Raw Names S :=
  ev.on_substock sy tr ru prod (fun _ h => h) valid rd

theorem raw_decoders_exist (V : ZFCModel.{0}) (Raw : V.obj) :
    ∃ EL ER ML MR Mk Fl Fr Bdy, RawDecoders V Raw EL ER ML MR Mk Fl Fr Bdy := by
  have operands (t : V.obj) : ∃ A, V.Rel Raw V.omega A (fun c a => rootOperand V c t a) := by
    obtain ⟨A,r⟩ := V.relate Raw V.omega (V.env t)
      (fun s => rootOperand V (s 0) (s 2) (s 1)) (by unfold rootOperand edge; sets16410)
    exact ⟨A,r⟩
  have branches (t : V.obj) : ∃ A, V.Rel Raw Raw A (fun c a => rootChild V c t a) := by
    obtain ⟨A,r⟩ := V.relate Raw Raw (V.env t)
      (fun s => rootChild V (s 0) (s 2) (s 1)) (by unfold rootChild edge; sets16410)
    exact ⟨A,r⟩
  obtain ⟨_,el⟩ := operands (tag V 0)
  obtain ⟨_,er⟩ := operands (tag V 1)
  obtain ⟨_,ml⟩ := operands (tag V 2)
  obtain ⟨_,mr⟩ := operands (tag V 3)
  obtain ⟨_,mk⟩ := operands (tag V 4)
  obtain ⟨_,fl⟩ := branches (tag V 5)
  obtain ⟨_,fr⟩ := branches (tag V 6)
  obtain ⟨_,bd⟩ := branches (tag V 7)
  exact ⟨_,_,_,_,_,_,_,_,el,er,ml,mr,mk,fl,fr,bd⟩

end IU13B1.RankClock.Rule5.Scope
