import IU13BSparseOmegaOne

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

def Admits (L : Presentation P) (g : Generic P G) (h r : M.obj) :=
  let j := checkInclusion L g
  let E := extension L g
  real E (g.name r) ∧ SyntaxTree.Point E E.omega (j.j h) (j.j (M.succ M.one))
    (j.j M.empty) (g.name r) ∧
    ∃ W, SyntaxTree.Represents E E.omega (E.power E.omega) (j.j h) (j.j M.empty)
      (j.j (M.succ M.one)) (j.j M.empty) (g.name r) W

theorem code_event (g : Generic P G) (i : Admits L g h r)
    (ev : Evaluator L h M.empty (M.succ M.one) M.empty U) :
    let E := extension L g
    ∃ t B W, (∀ z, E.mem z t ↔ CantorOpen E z) ∧ Generated E (E.power E.omega) t B ∧
      E.mem W B ∧ ∀ x, real M x →
        (E.atPair (g.name U) (g.name r) (check L g x) ↔ E.mem (check L g x) W) := by
  intro E
  obtain ⟨m,k,W,v⟩ := i
  obtain ⟨t,B,top,s⟩ := cantor_events E
  obtain ⟨R,n,a,b,l,u⟩ := id v
  obtain ⟨H,t₀,c,j⟩ := SyntaxTree.support b.2.2.2 b.1 l
  exact ⟨t,B,W,top,s,SyntaxTree.borel top s t₀ c j u,fun _ hx =>
    (ev g _ _ m (real_image (checkInclusion L g) hx)).trans (SyntaxTree.eval_iff k v)⟩

theorem admits (g : Generic P G) (a : Pairing M h)
    {T' B' W' : (extension L g).obj}
    (top : ∀ z, (extension L g).mem z T' ↔ CantorOpen (extension L g) z)
    (s : Generated (extension L g) (IU13B2.Dyadic.C (extension L g)) T' B')
    (b : (extension L g).mem W' B') :
    let E := extension L g
    let j := checkInclusion L g
    ∃ r, Admits L g h r ∧ SyntaxTree.Represents E E.omega (E.power E.omega) (j.j h)
      (j.j M.empty) (j.j (M.succ M.one)) (j.j M.empty) (g.name r) W' := by
  intro E j
  obtain ⟨r,i,t,k⟩ := SyntaxTree.pointed (pairing_image j a) (Candidate.tags E)
    ((SyntaxTree.characterization top s _).mp b)
  obtain ⟨r,rfl⟩ := as_name g r
  refine ⟨r,?_,?_⟩
  · unfold Admits
    dsimp only
    unfold Sets.one
    rw [j.succ,j.succ,j.zero]
    exact ⟨i,t,W',k⟩
  unfold Sets.one
  rw [j.succ,j.succ,j.zero]
  exact k

end IU13B1.Sparse
