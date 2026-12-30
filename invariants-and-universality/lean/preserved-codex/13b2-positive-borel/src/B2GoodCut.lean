import B2BlockOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}

/-- The genuine marked language and its internal assignment table.
    This includes every coded formula, also at nonstandard depths. -/
def markedFrame (V : ZFCModel.{0}) {X B : V.obj} (s : SharpTruthFrame V X B) :=
  (∃ P, sharpLiteralSyntax V P s.C s.EL s.ER s.ML s.MR s.Mk s.Fl s.Fr s.Bdy) ∧
    ∀ g, V.mem g s.E ↔ V.Map g V.omega X

theorem markedFrame.exists_table (V : ZFCModel.{0}) (X B : V.obj) :
    ∃ s : SharpTruthFrame V X B, markedFrame V s := by
  obtain ⟨P,s,_,_,m,_,e,_⟩ := sharp_native_parser_frame V X B
  exact ⟨s,⟨P,m⟩,e⟩

def markedCut (V : ZFCModel.{0}) (B X i : V.obj) :=
  ∃ A Y, (∀ a, V.mem a A ↔ V.mem a B ∧ V.mem a i) ∧
    relativeLast V (sharpMarkedDefBase V A) i Y ∧ V.sub Y X ∧
    ∀ (s : SharpTruthFrame V Y A) (t : SharpTruthFrame V X B),
      markedFrame V s → markedFrame V t → ∀ c, V.mem c s.C → V.mem c t.C →
        ∀ g, V.Map g V.omega Y → (V.atPair s.S c g ↔ V.atPair t.S c g)

def markedTuple (V : ZFCModel.{0}) (J i n f : V.obj) :=
  V.Map f n J ∧ (∀ k, V.mem k n → ¬V.mem (V.app f k) i) ∧
    ∀ k l, V.mem k n → V.mem l n → V.mem k l → V.mem (V.app f k) (V.app f l)

def tupleAssignment (V : ZFCModel.{0}) (i n f g a b : V.obj) :=
  ∀ j, V.mem j V.omega → (V.app a j = V.app b j ∧ V.mem (V.app a j) i) ∨
    ∃ k, V.mem k n ∧ V.app a j = V.app f k ∧ V.app b j = V.app g k

def tailAgreement (V : ZFCModel.{0}) (B X J i : V.obj) :=
  ∀ s : SharpTruthFrame V X B, markedFrame V s → ∀ c, V.mem c s.C →
    ∀ n, V.mem n V.omega → ∀ f g, markedTuple V J i n f → markedTuple V J i n g →
      ∀ a b, V.Map a V.omega X → V.Map b V.omega X → tupleAssignment V i n f g a b →
        (V.atPair s.S c a ↔ V.atPair s.S c b)

structure goodMarkedSet (V : ZFCModel.{0}) (κ B X J : V.obj) : Prop where
  level : relativeLast V (sharpMarkedDefBase V B) κ X
  ordinals : V.sub J κ
  cuts : ∀ i, V.mem i J → markedCut V B X i
  tails : ∀ i, V.mem i J → tailAgreement V B X J i

theorem markedTuple.enlarge (l : markedTuple V J i n f) (h : V.sub J K) :
    markedTuple V K i n f :=
  ⟨⟨l.1.1,fun _ w => ⟨h _ (l.1.2 _ w).1,(l.1.2 _ w).2⟩⟩,l.2⟩

theorem goodMarkedSet.thin (l : goodMarkedSet V κ B X J) (h : V.sub K J) :
    goodMarkedSet V κ B X K :=
  ⟨l.level,fun _ w => l.ordinals _ (h _ w),fun _ w => l.cuts _ (h _ w),
    fun _ w s b c u n v f g q r => l.tails _ (h _ w) s b c u n v f g
      (q.enlarge h) (r.enlarge h)⟩


end IU13B2.Dyadic.InternalTree.Loom
