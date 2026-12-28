import IU13BTraceCondition
import IU13BRunOriginal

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

open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Rank
open IU13B2.Dyadic.FirstTrace IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {J L₀ R₀ P₀ : M.obj}

/-- Evaluation in the empty prefix, not a transitivity assumption on M. -/
theorem root_name (s : Cross.Stage M S L₀ T D Q R M.empty)
    (g : Generic (internalOrder s.it.orderOn) G) :
    let e := checkInclusion s.site (s.before g)
    (∀ v, e.j (interpret M Q v) = (s.before g).name v) ∧ Function.Surjective e.j := by
  intro e
  have all : ∀ p, p ∈ segment M G Q ↔ M.mem p Q := by
    obtain ⟨p,h⟩ := (s.before g).nonempty
    exact fun t => ⟨fun u => u.2,fun u =>
      (show p = t from (null_unique s.it s.left h.2).trans (null_unique s.it s.left u).symm) ▸ h⟩
  have w : e.j Q = filterObj s.site (s.before g) := by
    apply (s.world g).laws.ext
    intro a
    exact (e.members _ _).trans ((exists_congr fun t =>
      and_congr (all t).symm Iff.rfl).trans (filter_mem s.site (s.before g) a).symm)
  have k (v) : e.j (interpret M Q v) = (s.before g).name v := by
    rw [interpret_lift,w]
    exact interpret_name s.site (s.before g) v
  refine ⟨k,?_⟩
  intro x
  obtain ⟨v,rfl⟩ := as_name (s.before g) x
  exact ⟨_,k v⟩

end IU13B1.TraceName
