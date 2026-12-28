import WeftFitFormula
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}

def demands (M : Presentation O) (D τ p : V.obj) :=
  O.valid p ∧ ∀ {G : Set V.obj}, ∀ g : Generic O G, p ∈ G →
    fits (extension M g) ((checkInclusion M g).j D) (g.name τ)

theorem force_fit (M : Presentation O) (g : Generic O G)
    (h : fits (extension M g) ((checkInclusion M g).j D) (g.name τ)) :
    ∃ p ∈ G, demands M D τ p := by
  obtain ⟨_,_,_,_,_,a⟩ := fit_names M D τ
  obtain ⟨p,v,t⟩ := (a g).mp h
  exact ⟨p,v,g.valid _ v,fun {_} z i => (a z).mpr ⟨_,i,t⟩⟩

theorem above_nonzero (b : V.mem a V.omegaOne) :
    ∃ J, V.mem J V.omegaOne ∧ V.mem V.empty J ∧ V.sub a J := by
  have o := V.laws.omegaOne_spec
  have p := V.laws.infinity.1.1
  rcases o.1.1.2.2 _ _ b o.2.1 with rfl|e|e
  · exact ⟨_,o.2.1,p,refl _⟩
  · exact ⟨_,o.2.1,p,V.omega_ord.1 _ e⟩
  exact ⟨_,b,(ord_mem o.1.1 b).1 _ e _ p,refl _⟩

theorem nonempty_reader (sys : System V P L T D₀ φ ψ) (k : Cut V P V.omegaOne Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (τ : V.obj) (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    ∃ a R, V.mem a V.omegaOne ∧ V.mem V.empty a ∧ Cut V P a R ∧
      ∃ A b π d r v, Reader M A b π τ d r v ∧ Hits V M.carrier M.edges A G ∧
        Stream V b G = Stream V b (segment V G R) := by
  obtain ⟨i,X,j,l,A,b,π,d,r,v,w,h,t⟩ := reader_inside sys (.inl rfl) k M τ g
  obtain ⟨a,e,c,u⟩ := above_nonzero j
  obtain ⟨R,f⟩ := cut_exists V P a
  refine ⟨a,R,e,c,f,A,b,π,d,r,v,w,h,?_⟩
  ext n
  constructor
  · intro m
    have y : n ∈ Stream V b (segment V G X) := t ▸ m
    exact ⟨m.1,m.2,cut_inside l f u _ y.2.2⟩
  exact fun m => ⟨m.1,m.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
