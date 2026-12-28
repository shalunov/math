import IU13BTraceRead
import RiseSameHull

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

def Resolved (L : Presentation P) (A b π τ d r v X Y p q t K y : M.obj) :=
  Serves L A b π τ d r v X Y p q ∧ Reads L t K y τ p q ∧
  ∃ n, M.mem n M.omega ∧ M.app b n = p ∧
    ∀ {G}, ∀ g : Generic P G,
      Transport (checkInclusion L g) (Stream M b G) (SetOf (extension L g) (g.name t)) ∧
      (∀ u, g.mem u (g.name K) ↔
        (extension L g).mem u ((extension L g).power (extension L g).omega) ∧
        OnTrace (extension L g) (check L g π) (check L g d)
          (check L g r) (check L g X) (check L g Y) (check L g n) (SetOf (extension L g) u)) ∧
      (extension L g).mem (g.name y) ((extension L g).power (extension L g).omega) ∧
      ∀ i, M.mem i M.omega → (g.mem (check L g i) (g.name y) ↔ Scan M π v (Stream M b G) i)

theorem resolve (m : M.Map b M.omega A) (s : Serves L A b π τ d r v X Y p q)
    (real : ∀ {G}, ∀ g : Generic P G, p ∈ G →
      (extension L g).mem (g.name τ) ((extension L g).power (extension L g).omega)) :
    ∃ t K y, Resolved L A b π τ d r v X Y p q t K y := by
  obtain ⟨n,h,e,w⟩ := s.2.2
  obtain ⟨t,K,y,c,l⟩ := names L (n := n) (π := π) (d := d) (r := r) (v := v) (X := X) (Y := Y)
    m s.2.1 real (fun g => ⟨(w g).1,fun z => ((w g).2.1.mp z).1,(w g).2.2⟩)
  exact ⟨t,K,y,s,c,n,h,e,l⟩

theorem cut_names (sys : System M S R T D φ ψ) (i : M.mem a M.omegaTwo)
    (k : Cut M S a Q) (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (c : Count M a) (hp : M.mem p Q) (l : List Formula) (params : List M.obj)
    (real : ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G, p ∈ G →
      (extension N g).mem (g.name τ) (IU13B2.Dyadic.C (extension N g))) :
    ∃ H A U f b π d r v X Y Z q t K y, Setup N H A U f a b π τ d r v X Y Z l ∧
      (∀ x ∈ params, M.mem x A) ∧ Ready M S R A ∧
      Resolved N A b π τ d r v X Y p q t K y := by
  obtain ⟨_,_,H,A,U,f,b,π,d,r,v,X,Y,Z,_,m,u,w,_,serve⟩ :=
    cut_reader sys i k N a τ c l (p :: params)
  obtain ⟨q,s⟩ := serve p hp (u _ (by simp))
  obtain ⟨t,K,y,h⟩ := resolve N m.read.domain s real
  exact ⟨H,A,U,f,b,π,d,r,v,X,Y,Z,q,t,K,y,m,fun _ j => u _ (List.mem_cons_of_mem _ j),w,h⟩

end IU13B1.TraceName
