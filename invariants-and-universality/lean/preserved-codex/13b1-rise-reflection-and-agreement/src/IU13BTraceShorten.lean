import IU13BTraceOneEvent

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

def TestData (N : Presentation P) (S L₀ a Q R A f U τ p q t K y B : M.obj)
    (l : List Formula) (params : List M.obj) :=
  BaseGraph N Q R f ∧
  (∃ h, Pairing M h ∧ Evaluator N h M.empty (M.succ M.one) M.empty U) ∧
  Short.Trace N A f U τ p ∧ Reads N t K y τ p q ∧
  M.AtMost B M.omega ∧ M.sub B (IU13B2.Dyadic.C M) ∧ Short.Free N f q B ∧
  ∃ H A₀ V f₀ b π d r v X Y Z, Setup N H A₀ V f₀ a b π τ d r v X Y Z l ∧
     (∀ x ∈ params, M.mem x A₀) ∧ Ready M S L₀ A₀ ∧ Resolved N A₀ b π τ d r v X Y p q t K y

/-- The second half of the shortening argument. Only a genuine
omega-one witness is needed. It need not have a specified support
or an externally supplied Borel rank, code, master or exception list. -/

theorem shorten_from_one [Countable M.obj] (sys : System M S L₀ T D φ ψ) (k : Cut M S M.omegaOne J)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (c : Cut M S M.empty Q) (u : Cut M S (M.succ M.empty) R)
    {T' B' W' : (extension N g).obj}
    (top : ∀ V, (extension N g).mem V T' ↔ CantorOpen (extension N g) V)
    (sigma : Generated (extension N g) ((extension N g).power (extension N g).omega) T' B')
    (m : (extension N g).mem W' B')
    (f₀ : BaseGraph N Q R f)
    (j : ∀ x y, real M x → real M y →
      (extension N g).atPair (g.name f) (check N g x) (check N g y) →
      ((extension N g).mem (check N g x) W' ↔ M.atPair A x y))
    (l : List Formula) (params : List M.obj) :
    ∃ a V, M.mem a M.omegaOne ∧ M.mem M.empty a ∧ ∃ k₀ : Cut M S a V,
      let O := Cross.graph (cut_order sys.iter.orderOn k₀)
      ∃ f U τ p q t K y B, p ∈ segment M G V ∧ TestData O S L₀ a Q R A f U τ p q t K y B l params := by
  obtain ⟨a,V,i,n,k₀,z,t',b',W,e,d,w,agree⟩ := one_event sys k N g top sigma m
  let O := Cross.graph (cut_order sys.iter.orderOn k₀)
  obtain ⟨r,graph⟩ := base_graph O Q R
  have t (x y) (hx : real M x) (hy : real M y)
      (atp : (extension O z).atPair (z.name r) (check O z x) (check O z y)) :
      (extension O z).mem (check O z x) W ↔ M.atPair A x y := by
    obtain ⟨r₀,p,mark⟩ := (graph z _ _ hx hy).mp atp
    exact (agree x hx).symm.trans (j x y hx hy ((f₀ g _ _ hx hy).mpr ⟨r₀,p.1,mark⟩))
  have o := M.laws.omegaTwo_spec.1.1
  have i₂ := o.1 _ M.laws.omegaTwo_spec.2.1 _ i
  obtain ⟨h,U,τ,p,q,t,K,y,h',ev,pg,tr,rd,_,res⟩ :=
    trace_reader_at sys i₂ k₀ O z (below_one i) l params e d w t
  obtain ⟨s,_,_,_,_,a'⟩ := mount sys (o.1 _ i₂ _ n) c u
  obtain ⟨B,b₁,b₂,b₃⟩ := free_cut s a' (ord_mem o i₂) n k₀ O graph rd.1.1
  exact ⟨a,V,i,n,k₀,r,U,τ,p,q,t,K,y,B,pg,graph,⟨h,h',ev⟩,tr,rd,b₁,b₂,b₃,res⟩

end IU13B1.TraceName
