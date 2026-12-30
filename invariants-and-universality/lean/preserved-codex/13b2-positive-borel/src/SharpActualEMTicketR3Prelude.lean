import SharpActualEMTicketPrelude
import SharpPrefixAssignment
import SharpLiteralDefUnique
import SharpPairedFrameTruth
import SharpMarkedFiniteLex

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par A : V.obj}

-- Layer 13, SharpMarkedInnerDefRows.lean, lines 19–21.
def sharpFrameDefines (J : SharpTruthFrame V U Par) (c a B : V.obj) : Prop :=
  ∀ x, V.mem x B ↔ V.mem x U ∧
    ∃ t, V.mem t J.E ∧ sharpAssignmentPush V a t x ∧ V.mem (V.ordered c t) J.S

-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 150–178.
def sharpDefTicketObj (V : ZFCModel.{0}) (bound scope root rows env : V.obj) : V.obj :=
  V.ordered bound (V.ordered scope (V.ordered root (V.ordered rows env)))

def sharpDefTicketRows (V : ZFCModel.{0}) (R t u v : V.obj) : Prop :=
  V.atPair R (V.ordered t u) v

def sharpDefTicketRep (T : SharpTruthFrame V U A) (ticket e k a : V.obj) : Prop :=
  ∃ b C i R r, ticket = sharpDefTicketObj V b C i R r ∧
    V.mem b V.omega ∧ V.sub C b ∧ V.mem i C ∧ V.mem a T.E ∧
    V.Map r b U ∧ sharpAssignmentAgree V b a r ∧
    (∀ u, V.mem u C → V.mem (V.ordered (V.ordered e k) u) T.C) ∧
    (∀ t u v, V.mem u C → (sharpDefTicketRows V R t u v ↔ sharpTagAt V e t u v)) ∧
    (∀ t u v, V.mem u C → sharpDefTicketRows V R t u v →
      V.mem t (sharpTag V 8) ∧ V.mem v b ∧ (V.mem t (sharpChildrenTags V) → V.mem v C)) ∧
    (∀ q, V.mem q R → ∃ t u v, V.mem t (sharpTag V 8) ∧ V.mem u C ∧ V.mem v b ∧
      q = V.ordered (V.ordered t u) v)

def sharpDefTicketValue (T : SharpTruthFrame V U A) (ticket X : V.obj) : Prop :=
  ∃ b C i R r e k a, ticket = sharpDefTicketObj V b C i R r ∧
    sharpDefTicketRep T ticket e k a ∧ sharpFrameDefines T (V.ordered (V.ordered e k) i) a X

theorem sharp_def_ticket_fields {b C i R r b' C' i' R' r' : V.obj}
    (h : sharpDefTicketObj V b C i R r = sharpDefTicketObj V b' C' i' R' r') :
    b = b' ∧ C = C' ∧ i = i' ∧ R = R' ∧ r = r' := by
  obtain ⟨hb,h1⟩ := ordered_inj (M := V) h
  obtain ⟨hC,h2⟩ := ordered_inj (M := V) h1
  obtain ⟨hi,h3⟩ := ordered_inj (M := V) h2
  obtain ⟨hR,hr⟩ := ordered_inj (M := V) h3
  exact ⟨hb,hC,hi,hR,hr⟩

-- Layer 10, SharpActualCanonicalTermTickets.lean, lines 621–621.
def sharpActualBit (V : ZFCModel.{0}) : V.obj := V.succ (V.succ V.empty)

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 374–376.
def sharpDefTicketShapeAt (V : ZFCModel.{0}) (w b C i R r : V.obj) : Prop :=
  ∃ p q d, d = V.ordered R r ∧ q = V.ordered i d ∧
    p = V.ordered C q ∧ w = V.ordered b p

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 565–577.
def sharpNormalizedDefTicketAt (V : ZFCModel.{0}) (tags bit one b q code : V.obj) : Prop :=
  ∃ C i R r scope arr Words Matrices p w,
    sharpDefTicketShapeAt V q b C i R r ∧
    p = V.ordered arr r ∧ w = V.ordered scope p ∧ code = V.ordered i w ∧
    V.sub C b ∧
    (∀ q, V.mem q R → ∃ t u v p, V.mem t tags ∧ V.mem u C ∧ V.mem v b ∧
      p = V.ordered t u ∧ q = V.ordered p v) ∧
    V.Map scope b bit ∧
    (∀ u, V.mem u b → (V.mem u C ↔ V.atPair scope u one)) ∧
    (∀ w, V.mem w Words ↔ V.Map w b bit) ∧
    (∀ m, V.mem m Matrices ↔ V.Map m b Words) ∧ V.Map arr tags Matrices ∧
    ∀ t, V.mem t tags → ∀ u v, V.mem u b → V.mem v b →
      (sharpDefTicketRows V R t u v ↔ ∃ x y, V.atPair arr t x ∧ V.atPair x u y ∧ V.atPair y v one)

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 630–633.
def sharpInternalLexBy (V : ZFCModel.{0}) (n : V.obj)
    (rel : V.obj → V.obj → Prop) (f g : V.obj) : Prop :=
  ∃ i x y, V.mem i n ∧ sharpAssignmentAgree V i f g ∧
    V.atPair f i x ∧ V.atPair g i y ∧ rel x y

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 646–672.
theorem sharp_internal_lex_by_congr {n U f g : V.obj} (fm : V.Map f n U) (gm : V.Map g n U)
    {R S : V.obj → V.obj → Prop}
    (e : ∀ x y, V.mem x U → V.mem y U → (R x y ↔ S x y)) :
    sharpInternalLexBy V n R f g ↔ sharpInternalLexBy V n S f g := by
  unfold sharpInternalLexBy
  refine exists_congr fun i => exists_congr fun x => exists_congr fun y =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun hy =>
    e _ _ (pair_domain fm hx).2 (pair_domain gm hy).2

def sharpTicketScopeLess (V : ZFCModel.{0}) (b : V.obj) : V.obj → V.obj → Prop :=
  sharpInternalLexBy V b V.mem

def sharpTicketMatrixLess (V : ZFCModel.{0}) (b : V.obj) : V.obj → V.obj → Prop :=
  sharpInternalLexBy V b (sharpTicketScopeLess V b)

def sharpTicketSyntaxLess (V : ZFCModel.{0}) (tags b : V.obj) : V.obj → V.obj → Prop :=
  sharpInternalLexBy V tags (sharpTicketMatrixLess V b)

def sharpTicketCodeLess (V : ZFCModel.{0}) (tags b R x y : V.obj) : Prop :=
  ∃ i j scope scope' syn syn' env env' p p' q q',
    p = V.ordered syn env ∧ p' = V.ordered syn' env' ∧
    q = V.ordered scope p ∧ q' = V.ordered scope' p' ∧
    x = V.ordered i q ∧ y = V.ordered j q' ∧
    (V.mem i j ∨ i = j ∧
      (sharpTicketScopeLess V b scope scope' ∨ scope = scope' ∧
        (sharpTicketSyntaxLess V tags b syn syn' ∨ syn = syn' ∧
          sharpInternalLex V R b env env')))

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 720–738.
theorem sharp_ticket_code_less_read {tag b R i j f g p q r s : V.obj} :
    sharpTicketCodeLess V tag b R (V.ordered i (V.ordered f (V.ordered p r)))
      (V.ordered j (V.ordered g (V.ordered q s))) ↔
    (V.mem i j ∨ i = j ∧
      (sharpTicketScopeLess V b f g ∨ f = g ∧
        (sharpTicketSyntaxLess V tag b p q ∨ p = q ∧ sharpInternalLex V R b r s))) := by
  constructor
  · rintro ⟨i',j',f',g',p',q',r',s',l,l',m,m',el,el',em,em',h,k,e⟩
    subst l l' m m'
    obtain ⟨ei,h1⟩ := ordered_inj (M := V) h
    obtain ⟨ef,h2⟩ := ordered_inj (M := V) h1
    obtain ⟨ep,er⟩ := ordered_inj (M := V) h2
    obtain ⟨ej,k1⟩ := ordered_inj (M := V) k
    obtain ⟨eg,k2⟩ := ordered_inj (M := V) k1
    obtain ⟨eq,es⟩ := ordered_inj (M := V) k2
    subst i' j' f' g' p' q' r' s'
    exact e
  · intro e
    exact ⟨i,j,f,g,p,q,r,s,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,e⟩

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 959–960.
def sharpDefTicketBound (V : ZFCModel.{0}) (q b : V.obj) : Prop :=
  ∃ C i R r, q = sharpDefTicketObj V b C i R r

-- Layer 6, SharpActualCanonicalSuccessorSkolemR3.lean, lines 969–972.
def sharpTicketSameBoundLess (V : ZFCModel.{0}) (tags bit one Bound R x y : V.obj) : Prop :=
  ∃ b u v, V.atPair Bound x b ∧ V.atPair Bound y b ∧
    sharpNormalizedDefTicketAt V tags bit one b x u ∧
    sharpNormalizedDefTicketAt V tags bit one b y v ∧ sharpTicketCodeLess V tags b R u v

end IU13B2.Dyadic.InternalTree.Loom
