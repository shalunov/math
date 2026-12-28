import IU13BTraceTrace
import IU13BTraceExact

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

open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

/-- At any nonempty or empty countable cut of the actual shared
system, convert a single true Borel trace into a forcing condition
and a same-hull master strengthening, with no exception for other
generics through that strengthening. -/
theorem trace_reader_at (sys : System M S R T D φ ψ) (i : M.mem a M.omegaTwo)
    (k : Cut M S a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    {G : Set M.obj} (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (c : Count M a) (l : List Formula) (params : List M.obj)
    {T' B' W' : (extension N g).obj}
    (top : ∀ V, (extension N g).mem V T' ↔ CantorOpen (extension N g) V)
    (sigma : Generated (extension N g) ((extension N g).power (extension N g).omega) T' B')
    (m : (extension N g).mem W' B')
    (j : ∀ x y, real M x → real M y →
      (extension N g).atPair (g.name f) (check N g x) (check N g y) →
      ((extension N g).mem (check N g x) W' ↔ M.atPair A x y)) :
    ∃ h U τ p q t K y, Pairing M h ∧ Evaluator N h M.empty (M.succ M.one) M.empty U ∧
      p ∈ G ∧ Short.Trace N A f U τ p ∧ Reads N t K y τ p q ∧
      (∀ x, real (extension N g) x →
        ((extension N g).atPair (g.name U) (g.name τ) x ↔ (extension N g).mem x W')) ∧
      ∃ H A₀ V f₀ b π d r v X Y Z, Setup N H A₀ V f₀ a b π τ d r v X Y Z l ∧
        (∀ x ∈ params, M.mem x A₀) ∧ Ready M S R A₀ ∧ Resolved N A₀ b π τ d r v X Y p q t K y := by
  obtain ⟨h,z⟩ := pairing_exists M
  obtain ⟨U,w⟩ := evaluator N h M.empty (M.succ M.one) M.empty
  obtain ⟨τ,_,b,p,e,u,o⟩ := exact_cone N g z w top sigma m j
  obtain ⟨H,A₀,V,f₀,b₀,π,d,r,v,X,Y,Z,q,t,K,y,s,d',a',m'⟩ :=
    cut_names sys i k N c (g.valid _ e) l params o
  exact ⟨h,U,τ,p,q,t,K,y,z,w,e,u,m'.2.1,b,H,A₀,V,f₀,b₀,π,d,r,v,X,Y,Z,s,d',a',m'⟩

end IU13B1.TraceName
