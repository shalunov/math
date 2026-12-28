import IU13BTraceAssignment
import IU13BTraceZero
import RiseSuborder

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000

open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Reading
open IU13B2.Dyadic.InternalTree.Rise IU13B2.Dyadic.InternalTree.Construction
open IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge.Projective.Short
variable {π τ Z Q : M.obj} {φ ψ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- All later coordinates may be retained in the iteration. -/
theorem free_cut [Countable M.obj] (s : Cross.Stage M S L₀ T D Q R M.empty)
    (m : Mounted s X Y U W) (o : M.Ordinal a) (a₀ : M.mem M.empty a)
    (c : Cut M S a J) (N : Presentation (internalOrder (cut_order s.it.orderOn c)))
    (z : BaseGraph N Q R f) (hp : M.mem p J) :
    ∃ B, M.AtMost B M.omega ∧ M.sub B (IU13B2.Dyadic.C M) ∧ Short.Free N f p B := by
  have sub : M.sub (M.succ M.empty) a := by
    intro x hx
    rcases (M.mem_succ _ _).mp hx with l|rfl
    · exact (M.laws.empty_spec _ l).elim
    exact a₀
  obtain ⟨q,k⟩ := prefix_exists M p (M.succ M.empty)
  obtain ⟨u,_,_,l⟩ := (cut_projection s.it o c).restrict _ s.next _ _ hp k
  obtain ⟨B,h,b,w⟩ := change_slot s m ((s.right _).mpr ⟨((c _).mp u).1,prefix_early k⟩)
  refine ⟨B,h,b,?_⟩
  intro x y hx hy n
  obtain ⟨r,i,j,e⟩ := w _ _ hx hy n
  have t := cut_inside s.right c sub _ i
  obtain ⟨d,j₀,f₀,b₀⟩ := l _ t ((s.right _).mp i).2 j
  refine ⟨d,⟨j₀,hp,f₀⟩,?_⟩
  intro G g mem
  exact (z g _ _ hx hy).mpr ⟨_,g.weaker _ mem _ ⟨j₀,t,b₀⟩,e⟩

end IU13B1.TraceName
