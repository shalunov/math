import RiseBound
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

theorem cut_projection (it : Iteration V P L T D₀) (o : V.Ordinal J)
    (k : Cut V P J Q) : Projections V Q L := by
  constructor
  intro a i p q m h
  obtain ⟨p₀,e⟩ := (k _).mp m
  obtain ⟨x,y,z,v⟩ := it.projections.restrict a i p q p₀ h
  have l : V.mem q Q := (k _).mpr ⟨x,by
    rintro t ⟨w,u⟩
    exact e _ ⟨_,((restrict_pair h _ _).mp u).1⟩⟩
  exact ⟨l,y,fun _ b => z _ ((k _).mp b).1,fun _ b f g =>
    restrict_common it o k m b (v _ ((k _).mp b).1 f g)⟩

theorem earlier_generic (it : Iteration V P L T D₀) (o : V.Ordinal J)
    (k : Cut V P J Q) (l : Cut V P a R) (s : V.sub a J) (a₀ : V.mem a V.omegaTwo)
    (g : Generic (internalOrder (cut_order it.orderOn k)) G) :
    Generic (internalOrder (cut_order it.orderOn l)) (segment V G R) := by
  have r : Cut V Q a R := fun p => ⟨fun i => ⟨cut_inside l k s _ i,((l _).mp i).2⟩,
    fun h => (l _).mpr ⟨((k _).mp h.1).1,h.2⟩⟩
  exact (meeting_iff _).mpr (Bank13B2.project (cut_projection it o k) a₀ r ((meeting_iff _).mp g))

theorem reader_inside (sys : System V P L T D₀ φ₀ ψ₀)
    (j : J = V.omegaOne ∨ J = V.omegaTwo) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (τ : V.obj) (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    ∃ a R, V.mem a J ∧ Cut V P a R ∧
      ∃ A b π d r v, Reader M A b π τ d r v ∧ Hits V M.carrier M.edges A G ∧
        Stream V b G = Stream V b (segment V G R) := by
  obtain ⟨T,u⟩ := Cross.digits M V.omega τ
  obtain ⟨f,_,S,s⟩ := schedule V M.carrier M.edges T
  have t : V.mem J V.omegaTwo ∨ J = V.omegaTwo := by
    rcases j with rfl|rfl
    · exact .inl V.laws.omegaTwo_spec.2.1
    exact .inr rfl
  obtain ⟨A,c,n,y,z,h⟩ := all_readers sys t k M S s.2.2.1 g
  obtain ⟨a,i,e⟩ := trace_bound j c z k
  obtain ⟨R,l⟩ := cut_exists V P a
  obtain ⟨b,b₀,b₁⟩ := onto_of_small c ⟨_,n⟩
  obtain ⟨_,_,_,_,w⟩ := reader M u s y b₀ b₁
  refine ⟨_,_,i,l,_,_,_,_,_,_,w,h,?_⟩
  ext x
  refine ⟨fun m => ⟨m.1,m.2,?_⟩,fun m => ⟨m.1,m.2.1⟩⟩
  have q : V.mem (V.app b x) Q := g.valid _ m.2
  exact (l _).mpr ⟨((k _).mp q).1,e _ (b₀.2 _ m.1).1 q⟩

end IU13B2.Dyadic.InternalTree.Rise
