import WeftTape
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

def GivenName (sys : System V P L T D₀ φ ψ) (c : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c))) (p τ : V.obj) :=
  ∃ q A b π B k π₀ d r X Y v n X₁ Y₁ T₁ S θ ζ Γ,
    Refines (internalOrder (cut_order sys.iter.orderOn c)) q p ∧
    Reading.Master V M.carrier M.edges A q ∧
    V.Map b V.omega A ∧ V.Onto b V.omega A ∧ V.sub J A ∧
    Grid V π ∧ Grid V π₀ ∧ Network V ζ Γ Q b X₁ Y₁ T₁ S ∧
    Workbook V φ θ P L π k Γ ∧ Watcher V ζ π Γ P B ∧
    (∃ K u, OutputTest V π X₁ Y₁ T₁ S π₀ d r X Y v n K u) ∧
  ∀ {G} (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G),
    let E := extension M g
    let e := checkInclusion M g
    let test := OutputTest E (e.j π) (e.j X₁) (e.j Y₁) (e.j T₁) (e.j S)
      (e.j π₀) (e.j d) (e.j r) (e.j X) (e.j Y) (e.j v) (e.j n)
    (∃ K u, test K u) ∧
    ∃ s, Collects E (e.j V.omegaTwo) (e.j B) (filterObj M g) s ∧
      (∃ I, ∃ h : Generic (internalOrder sys.iter.orderOn) I, segment V I Q = G ∧
        ∀ a, V.mem a J → LiteralAt sys h e k a (E.app s (e.j a))) ∧
      (∀ a, V.mem a V.omegaTwo → ¬ V.mem a J → E.app s (e.j a) = E.empty) ∧
      (∃ t, E.mem t (C E) ∧ TapeOf E (e.j π) (e.j b) s t) ∧
      ∀ t, E.mem t (C E) → TapeOf E (e.j π) (e.j b) s t → ∀ K u, test K u →
        (q ∈ G → E.mem t K) ∧ (E.mem t K → p ∈ G ∧ g.name τ = E.app u t)

theorem given_name [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (c : Cut V P J Q) (j : V.mem J V.omegaOne)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn c))) (p₀ : V.mem p Q)
    (real : ∀ {G} (g : Generic (internalOrder (cut_order sys.iter.orderOn c)) G),
      p ∈ G → (extension M g).mem (g.name τ) (C (extension M g))) :
    GivenName sys c M p τ := by
  have j₀ := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ j
  obtain ⟨π,_,k,Γ,θ,ζ,B,y,_,h,_,w,v,l⟩ := prefix_reading sys c j₀ (below_one j) M
  obtain ⟨_,_,_,A,_,_,b,π₀,d,r,x,y',_,_,_,u,_,_,a,i,_,X,Y,T₁,S,net,l₀⟩ := l τ [] [p]
  obtain ⟨q,n,m,_,_,out,o⟩ := l₀ _ p₀ (a _ (by simp))
  obtain ⟨_,it⟩ := truncation sys.iter c
  have narrow := cut_narrow (prior_signals sys w h c (ord_mem V.laws.omegaTwo_spec.1.1 j₀) ζ) net
  refine ⟨q,A,b,π,B,k,π₀,d,r,_,_,_,n,X,Y,T₁,S,θ,ζ,Γ,m.2.1,m.1,u.read.domain,u.read.full,i,
    y,u.read.grid,net,w,v,out,?_⟩
  intro G g E e test
  obtain ⟨ex,s,t,z,agree,o',_,t₀,t₁,z'⟩ := o g
  refine ⟨ex,s,z,agree,o',⟨t,t₀,t₁⟩,?_⟩
  intro t' t₂ t₃ K f f₀
  have b₀ := lift_map e u.read.domain
  rw [e.natural] at b₀
  obtain ⟨a',k'⟩ := tape_congr b₀ (narrow_up narrow e)
    (network_rank it u.read.domain net e) f₀ t₀ t₂ t₁ t₃
  obtain ⟨s₀,s₁,s₂⟩ := z' K f f₀
  refine ⟨fun x => a'.mp (s₀ x),?_⟩
  intro t₄
  have p₁ := (s₁.mp (a'.mpr t₄)).1
  exact ⟨p₁,(s₂ (a'.mpr t₄) (real g p₁)).trans k'⟩

end IU13B2.Dyadic.InternalTree.Loom
