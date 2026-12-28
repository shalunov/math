import IU13BTraceBorel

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

/-- For each countable initial segment and any real name below p,
the fixed-hull master gives actual ground names for the Borel reader. -/
theorem exact_reader (sys : System M S R T D φ ψ) (i : M.mem a M.omegaTwo)
    (k : Cut M S a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (c : Count M a) (hp : M.mem p Q) (l : List Formula) (params : List M.obj)
    (real : ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G, p ∈ G →
      (extension N g).mem (g.name τ) (IU13B2.Dyadic.C (extension N g))) :
    ∃ H A U f b π d r v X Y Z q t K y n, Setup N H A U f a b π τ d r v X Y Z l ∧
      (∀ x ∈ params, M.mem x A) ∧ Ready M S R A ∧
      Resolved N A b π τ d r v X Y p q t K y ∧ Reads N t K y τ p q ∧
      M.mem n M.omega ∧ M.app b n = p ∧
      (∃ D F, ReaderData M π d r X Y v n D F) ∧
      ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G,
        let E := extension N g
        let j := checkInclusion N g
        E.mem (g.name t) (IU13B2.Dyadic.C E) ∧
          ∃ F, ReaderData E (j.j π) (j.j d) (j.j r) (j.j X) (j.j Y) (j.j v) (j.j n)
            (g.name K) F ∧ E.app F (g.name t) = g.name y := by
  obtain ⟨H,A,U,f,b,π,d,r,v,X,Y,Z,q,t,K,y,w,h,ready,s⟩ := cut_names sys i k N c hp l params real
  obtain ⟨n,e⟩ := genuine_borel N s w.read.tags
  exact ⟨H,A,U,f,b,π,d,r,v,X,Y,Z,q,t,K,y,n,w,h,ready,s,s.2.1,e⟩

end IU13B1.TraceName
