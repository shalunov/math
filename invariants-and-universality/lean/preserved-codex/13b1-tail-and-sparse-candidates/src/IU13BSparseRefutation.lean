import IU13BSparseAdmissible

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge TraceName

def Reject (L : Presentation P) (A f U p r : M.obj) :=
  ∃ x y, real M x ∧ real M y ∧ ∃ q, Refines P q p ∧
    ∀ {G}, ∀ g : Generic P G, q ∈ G →
      let E := extension L g
      E.atPair (g.name f) (check L g x) (check L g y) ∧
        ¬(E.atPair (g.name U) (g.name r) (check L g x) ↔ M.atPair A x y)

theorem refute (g : Generic P G) (i : p ∈ G)
    (a : (extension L g).atPair (g.name f) (check L g x) (check L g y))
    (hx : real M x) (hy : real M y)
    (d : ¬((extension L g).atPair (g.name U) (g.name r) (check L g x) ↔ M.atPair A x y)) :
    Reject L A f U p r := by
  classical
  obtain ⟨t,ht⟩ := labels_total M L.carrier M.empty
  obtain ⟨K,hk⟩ := labels_total M L.carrier M.omega
  let yes : Bool := decide (¬M.atPair A x y)
  have b (a : Prop) : sign yes a ↔ ¬(a ↔ M.atPair A x y) := by
    by_cases n : M.atPair A x y <;> simp [sign,yes,n]
  have j : Ask L g yes t K f U r x y := by
    refine ⟨?_,a,(b _).mpr d⟩
    rw [← check_eq L g ht,← check_eq L g hk]
    exact ((checkInclusion L g).mem _ _).mpr M.laws.infinity.1.1
  obtain ⟨c,h,l⟩ := Certificate.complete L g j
  obtain ⟨q,_,e,k⟩ := g.directed p i c h
  refine ⟨x,y,hx,hy,q,e,?_⟩
  intro Z z u
  have a₀ := Certificate.sound L z (z.weaker q u _ k) l
  exact ⟨a₀.2.1,(b _).mp a₀.2.2⟩

end IU13B1.Sparse
