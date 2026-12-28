import IU13BSparsePromote
import IU13BSparseInvariance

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


def Blocks (sys : System V P L T D φ ψ) (A h : V.obj) :=
  ∀ Q R, Cut V P V.empty Q → Cut V P (V.succ V.empty) R →
    ∀ a J, V.mem a V.omegaOne → V.mem V.empty a → ∀ k : Cut V P a J,
      let N := Cross.graph (cut_order sys.iter.orderOn k)
      ∀ f U p r, BaseGraph N Q R f → Evaluator N h V.empty (V.succ V.one) V.empty U →
        Reliable N h p r → Reject N A f U p r

theorem blocks [Countable V.obj] (sys : System V P L T D φ ψ)
    (no : ¬AtOne sys A) : ∀ h, Pairing V h → Blocks sys A h := by
  intro h pair Q R c d a J ha nz k N f U p r b u v
  by_contra l
  exact no (promote sys c d ha nz k N b ((survival N pair u).mpr ⟨r,p,v,l⟩))

end IU13B1.Sparse
