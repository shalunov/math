import IU13BNativeMSReverseCandidateAssembly
import IU13BNativeMSOriginalAcceptedStream
import IU13BNativeMSWindowSchedule

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_original_weak_tree_branch_excludes_numeric_game
    {κ θ Ω J F d π i q T H l r U V q₀ Program A I₀ z₀ B D₀ L K x
      DI PI CP EI CE Vht : M.obj}
    (b : WeakRankBankOnOriginal M κ J F d π i q T H θ Ω)
    (on : M.Onto b.numeral M.omega b.keys)
    (height : M.Map b.height M.omega Vht)
    (pm : M.Map PI DI CP) (em : M.Map b.edge EI CE)
    (domains : ∀ j k, M.mem j M.omega → M.mem k M.omega →
      EarlierWeakCandidate M (M.app b.numeral j) (M.app b.numeral k) →
      M.mem (M.ordered j k) DI ∧ M.mem (M.ordered j k) EI)
    (factor : ∀ j k, M.mem (M.ordered j k) DI → M.mem (M.ordered j k) EI →
      ∀ D T L D' T' L',
      M.app b.op (M.app b.numeral j) = M.ordered D (M.ordered T L) →
      M.app b.op (M.app b.numeral k) = M.ordered D' (M.ordered T' L') →
      let p := M.app PI (M.ordered j k)
      let y := M.app b.label (M.app b.numeral k)
      M.Map p y (M.app b.label (M.app b.numeral j)) ∧
      (∀ h, M.mem h y → M.sub (M.app p h) h) ∧
      MeasuresBy M y (M.app b.label (M.app b.numeral j))
        (M.app b.mass (M.app b.numeral k)) (M.app b.mass (M.app b.numeral j)) p ∧
      NativeOrdinalFactorRecord M y T T' L L' p (M.app b.edge (M.ordered j k)))
    (mk : Measurable M κ) (hU : Ultra M κ U) (nu : NormalMeasure M κ U)
    (jm : M.Map J M.omega V)
    (start : M.app J M.empty = M.singleton (M.singleton M.empty))
    (step : ∀ n, M.mem n M.omega → ∃ X,
      (∀ t, M.mem t X ↔ M.Map t (M.succ n) κ) ∧
      FiniteSuccSpec M n U (M.app J n) X (M.app J (M.succ n)))
    (power : ∀ n, M.mem n M.omega → PowerScope M n κ (M.app J n) ∧
      CompleteOn M κ (M.app J n) ∧ LargePred M (M.app J n) (IncreasingWord M n) ∧
      ∃ X, (∀ t, M.mem t X ↔ M.Map t n κ) ∧
        PowerFilter M X (M.app J n) ∧ PowerDecision M X (M.app J n))
    (word : words M F) (dm : M.Map d F M.omega) (di : M.InjOn d F)
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (book : Codebook M A I₀ z₀ B D₀) (root : M.mem x A)
    (numeric : ∀ a b, real M a → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ Program false a b ↔ FrozenTest M A I₀ z₀ B D₀ L K x false a b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I₀ z₀ B D₀ n u s ∧ SignedPrefix M I₀ z₀ x s false))
    (hm : M.Map H M.omega M.omega) (loc : WeakRawRosterLocality M F d π i q T H)
    (branch : PackedGameBranch M Ω b.tree l r) :
    ¬NumericGame M π i q₀ Program l r := by
  rintro ⟨z,a,zr,ar,inp,accepted⟩
  let B := b.orig
  have readIn n a Q R C D (jw : M.mem n M.omega)
      (p : PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q)
      (r : M.Rel Q Q R (KBLtWord M)) (u : NumberCut M Q d n C) (v : OrderCut M R C D) :=
    B.read_candidate_cuts word loc hm jw p r u v
  obtain ⟨f,y,n,c,Q,VS,VO,VX,VP,SM,OM,Lg,X,PL,fm,ym,nm,cm,visible,_,_,sm,om,lm,xm,pr,tower,complete⟩ :=
    actual_original_accepted_real_has_complete_tower mk hU nu jm start step power word dm di grid iw
      pair book root numeric table ar accepted B.pair hm B.ym B.nm B.ym
      (fun s h => ⟨(B.fields _ h).1,(B.fields _ h).2.1⟩) readIn
  have read j (jw : M.mem j M.omega) :
      ∃ u, ExactBitPrefix M (M.app H j) a u ∧ M.app f j = M.ordered j u ∧
        M.app y j = M.app B.labels (M.ordered j u) ∧ M.app n j = M.app B.measure (M.ordered j u) := by
    obtain ⟨u,p,q,yr,nr,_⟩ := visible _ jw
    exact ⟨u,p,q,yr,nr⟩
  have filter j (jw : M.mem j M.omega) : PowerFilter M (M.app y j) (M.app n j) := by
    obtain ⟨u,_,e,yr,nr⟩ := read _ jw
    have k : M.mem (M.ordered j u) B.keys := e ▸ (fm.2 _ jw).1
    rw [yr,nr]
    exact (B.fields _ k).2.2.1
  obtain ⟨W,wm,window,inc⟩ := actual_prepared_window_schedule hm
  exact actual_old_accepted_tower_excludes_original_weak_branch b grid inp hm on pm em domains
    factor height wm inc window ym read sm om xm pr lm tower filter complete branch

end IU13B1.NativeProjection
