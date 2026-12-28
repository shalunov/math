import IU13BTraceLocal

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

theorem one_event (sys : System M S L₀ T D φ ψ) (k : Cut M S M.omegaOne J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    {T' B' W' : (extension N g).obj}
    (top : ∀ V, (extension N g).mem V T' ↔ CantorOpen (extension N g) V)
    (sigma : Generated (extension N g) ((extension N g).power (extension N g).omega) T' B')
    (m : (extension N g).mem W' B') :
    ∃ a U, M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ l : Cut M S a U,
      ∃ z : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment M G U),
      let O := Cross.graph (cut_order sys.iter.orderOn l)
      let K := extension O z
      ∃ t b W, (∀ D, K.mem D t ↔ CantorOpen K D) ∧ Generated K (IU13B2.Dyadic.C K) t b ∧
        K.mem W b ∧ ∀ x, real M x →
          ((extension N g).mem (check N g x) W' ↔ K.mem (check O z x) W) := by
  let E := extension N g
  let e := checkInclusion N g
  obtain ⟨H,p⟩ := pairing_exists M
  obtain ⟨r,h,f⟩ := SyntaxTree.encode (pairing_image e p) (Candidate.tags E)
    ((SyntaxTree.characterization top sigma _).mp m)
  obtain ⟨a,U,i,j,l,z,v,d,u,_,rfl⟩ := one_real sys k N g h
  let O := Cross.graph (cut_order sys.iter.orderOn l)
  let w := checkInclusion O z
  obtain ⟨t,b,W,y,s,k₀,n⟩ := RealRun.recover w e v d p f
  refine ⟨a,U,i,j,l,z,t,b,W,y,s,k₀,?_⟩
  intro x hx
  have u₀ := n _ (real_image w hx)
  rw [d] at u₀
  exact u₀

end IU13B1.TraceName
