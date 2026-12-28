import IU13BSparseBetween
import IU13BSparseWitnessCode

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


def LaterCode (X : (s₀.world g).obj) :=
  let K := s₀.world g
  ∃ d, V.mem a d ∧ V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J,
      ∃ b : Generic (internalOrder (cut_order s₀.it.orderOn t)) (segment V G J),
        let O := Cross.graph (cut_order s₀.it.orderOn t)
        let E := extension O b
        CH E ∧ ∃ u : Inclusion K E, ∃ B : Presentation (tripleOrder A₀),
        ∃ j : Inclusion (extension B z₀) E, (∀ x, j.j ((checkInclusion B z₀).j x) = u.j x) ∧
        ∀ h, Pairing K h →
          (∃ r, Spells u A₀ z₀ h X r) ∧
          (TripleEvent K A₀ z₀ B X ↔ ∃ r, Spells u A₀ z₀ h X (j.j r))

theorem later_code {X₀ : (s₀.world g).obj} (l : RealRun.Later s₀ g A₀ z₀ X₀) :
    LaterCode s₀ g A₀ z₀ X₀ := by
  obtain ⟨d,i,d₀,cf,J,t,h,w,ch,p,_,T',B',W,top,s,event,tr⟩ := l
  obtain ⟨B⟩ := triple_presentation A₀
  obtain ⟨u,eq,j,k⟩ := active_middle s₀ g A₀ z₀ i d₀ t h B w p
  refine ⟨d,i,d₀,cf,J,t,h,ch,u,B,j,k,?_⟩
  intro b a
  obtain ⟨r,q,z⟩ := SyntaxTree.encode (pairing_image u a) (Candidate.tags _)
    ((SyntaxTree.characterization top s _).mp event)
  refine ⟨⟨r,q,W,z,?_⟩,spell_iff z₀ B u j k a⟩
  intro x y hx _ e
  rw [eq x hx]
  exact tr x y e

end IU13B1.Sparse
