import RiseReadTrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

def Serves (M : Presentation O) (A b π τ d r v X Y p q : V.obj) :=
  Reading.Master V M.carrier M.edges A q ∧ Refines O q p ∧
  ∃ n, V.mem n V.omega ∧ V.app b n = p ∧
    ∀ {G} (g : Generic O G),
      let I := Stream V b G
      (q ∈ G → OnTrace V π d r X Y n I) ∧
      (OnTrace V π d r X Y n I ↔ p ∈ G ∧ Hits V M.carrier M.edges A G) ∧
      (OnTrace V π d r X Y n I → ∀ i, V.mem i V.omega →
        ((extension M g).mem (IU11121.Extension.check M g i) (g.name τ) ↔ Scan V π v I i))

theorem serve {M : Presentation O} (w : Setup M H A U f a b π τ d r v X Y Z forms)
    (m : Reading.Master V M.carrier M.edges A q) (i : V.mem p A) (h : Refines O q p) :
    Serves M A b π τ d r v X Y p q := by
  obtain ⟨n,t,e⟩ := w.read.full _ i
  refine ⟨m,h,n,t,e,?_⟩
  intro G g I
  have l : OnTrace V π d r X Y n I ↔ p ∈ G ∧ Hits V M.carrier M.edges A G :=
    and_congr (show n ∈ I ↔ p ∈ G from ⟨fun u => e ▸ u.2,fun u => ⟨t,e.symm ▸ u⟩⟩)
      (true_test w.read w.masks w.old w.tests g)
  exact ⟨fun k => l.mpr ⟨g.weaker _ k _ h,master_hits M m g k⟩,l,
    fun k => w.read.digit g ((w.read.test G).mpr (l.mp k).2)⟩

theorem full_reader (sys : System V P L T D₀ φ₀ ψ₀)
    (M : Presentation (internalOrder sys.iter.orderOn)) (a τ : V.obj) (c : Count V a)
    (l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f a b π τ d r v X Y Z l ∧ (∀ x ∈ params, V.mem x A) ∧
      Ready V P L A ∧ (∀ i, V.mem i V.omegaTwo → V.mem i A → Works V P L A i) ∧
      ∀ p, V.mem p P → V.mem p A → ∃ q, Serves M A b π τ d r v X Y p q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,e,j⟩ := prepare_full sys M a τ c l params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,j,e,fun _ i m => every_cut sys e i m,?_⟩
  intro p i m
  obtain ⟨q,t,s⟩ := master sys e i m
  exact ⟨q,serve w ((master_graph _ M).mpr s) m ⟨s.1,i,t⟩⟩

theorem cut_reader (sys : System V P L T D₀ φ₀ ψ₀) (i : V.mem a V.omegaTwo)
    (k : Cut V P a Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (S τ : V.obj) (c : Count V S) (l : List Formula) (params : List V.obj) :
    ∃ k χ H A U f b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U f S b π τ d r v X Y Z l ∧ (∀ x ∈ params, V.mem x A) ∧
      Ready V P L A ∧ V.mem a A ∧
      ∀ p, V.mem p Q → V.mem p A → ∃ q, Serves M A b π τ d r v X Y p q := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,e,j⟩ := prepare_full sys M S τ c l (a :: params)
  have a₀ := j a (by simp)
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,w,fun _ x => j _ (List.mem_cons_of_mem _ x),e,a₀,?_⟩
  intro p p₀ p₁
  obtain ⟨q,t,s⟩ := every_cut sys e i a₀ Q k p p₀ p₁
  exact ⟨q,serve w ((master_graph _ M).mpr s) p₁ ⟨s.1,p₀,t⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
