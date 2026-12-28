import IU13BTraceAlter
import IU13BTraceMarked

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

theorem change_slot [Countable M.obj] (s : Cross.Stage M S L₀ T D Q R M.empty)
    (m : Mounted s X Y U W) (h : M.mem p R) :
    ∃ B, M.AtMost B M.omega ∧ M.sub B (IU13B2.Dyadic.C M) ∧
      ∀ x y, real M x → real M y → ¬ M.mem x B →
        ∃ r, M.mem r R ∧ M.atPair L₀ r p ∧ Mark M Q R r (M.ordered x y) := by
  obtain ⟨G,g,hp⟩ := generate (internalOrder s.it.orderOn) ((s.right _).mp h).1
  have hg : p ∈ segment M G R := ⟨hp,h⟩
  obtain ⟨A⟩ := stock_exists (s.world g)
  obtain ⟨N,_,_,tab,_⟩ := m.evaluated g A
  obtain ⟨u,a,_,link⟩ := s.find_slot g A tab hg N (U := N.carrier)
    ⟨fun _ t => t,fun _ t => ⟨_,t,(graph_order N).refl _ t⟩⟩
  let e := checkInclusion s.site (s.before g)
  obtain ⟨val,onto⟩ := root_name s g
  obtain ⟨B,c,b,w⟩ := alter e onto (tab.names _ a)
  refine ⟨B,c,b,?_⟩
  intro x y hx hy ne
  obtain ⟨i,j,step,atp⟩ := w x y hx hy ne
  obtain ⟨v,k,f⟩ := tab.full _ step.1
  have cmp (z) (d : M.atPair p M.empty z) :
      linked M D M.empty (segment M G Q) v z := by
    have l := s.slot g hg d
    have t := step.trans (show Refines (tripleOrder A) ((s.before g).name u)
        ((s.before g).name z) from ⟨step.2.1,tab.names _ l,(tab.compares _ _ a l).mpr (link z d)⟩)
    apply (tab.compares _ _ k l).mp
    rw [f]
    exact t.2.2
  obtain ⟨z,z₀⟩ := prefix_exists M p M.empty
  obtain ⟨r,_,i₀,l,_,_,_,g₀⟩ := s.supply g hg z₀ (s.restrict_mem g hg z₀) k cmp
  obtain ⟨i,rfl⟩ := onto i
  obtain ⟨j,rfl⟩ := onto j
  exact ⟨r,i₀,l,i₀,v,i,j,g₀,e.inj _ _ ((val v).trans (f.trans (e.ordered _ _).symm)),
    (e.graph _ _ _).mp atp⟩

end IU13B1.TraceName
