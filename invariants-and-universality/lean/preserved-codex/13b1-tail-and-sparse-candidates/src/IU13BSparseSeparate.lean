import IU13BSparseCompare
import IU13BSparseCountable

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


variable {O : IU11121.Forcing.Order V.toSets} (N : Presentation O) {h : V.obj}

def Apart (sys : System V P L T D φ ψ) (N : Presentation O) (A h p f r : V.obj) :=
  Blocks sys A h ∧ ∀ Q R, Cut V P V.empty Q → Cut V P (V.succ V.empty) R →
    ∀ a J, V.mem a V.omegaOne → V.mem V.empty a → ∀ k : Cut V P a J,
      let B := Cross.graph (cut_order sys.iter.orderOn k)
      ∀ f' U' p' r', BaseGraph B Q R f' → Evaluator B h V.empty (V.succ V.one) V.empty U' →
        Reliable B h p' r' → Divided N B p f r p' f' r'

theorem separate [Countable V.obj] (sys : System V P L T D φ ψ)
    (a : Pairing V h) (ev : Evaluator N h V.empty (V.succ V.one) V.empty U)
    (rel : Reliable N h p r) (tr : Short.Trace N A f U r p) :
    Apart sys N A h p f r ↔ ¬AtOne sys A := by
  refine ⟨fun w => (blocks_iff sys a).mp w.1,?_⟩
  intro no
  have b := blocks sys no h a
  exact ⟨b, fun _ _ c d _ _ ha nz k f' U' p' r' m e l =>
    divide N (Cross.graph _) a ev e rel l tr (b _ _ c d _ _ ha nz k f' U' p' r' m e l)⟩

end IU13B1.Sparse
