import RiseBounded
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

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

theorem bounded_cf (cf : V.Cofinality V.omegaOne J) (o : V.Ordinal J)
    (s : V.sub S J) (c : Count V S) : ∃ a, V.mem a J ∧ V.sub S a := by
  by_contra n
  apply cf.2.2 _ V.laws.omegaOne_spec.2.1
  have t (x) (h : V.mem x J) : ∃ y, V.mem y S ∧ (x = y ∨ V.mem x y) := by
    by_contra b
    apply n
    refine ⟨_,h,?_⟩
    intro z i
    exact ((o.2.2 _ _ h (s _ i)).resolve_left (fun e => b ⟨_,i,.inl e⟩)).resolve_left
      (fun e => b ⟨_,i,.inr e⟩)
  obtain ⟨_,f,_⟩ := cf.2.1
  obtain ⟨y,i,_⟩ := t _ (f.2 _ V.laws.omegaOne_spec.2.1).1
  obtain ⟨g,m,r⟩ := onto_of_small c ⟨_,i⟩
  refine ⟨g,⟨?_,fun _ k => ⟨s _ (m.2 _ k).1,(m.2 _ k).2⟩⟩,?_⟩
  · exact m.1
  intro x h
  obtain ⟨y,a,l⟩ := t x h
  obtain ⟨z,z₀,rfl⟩ := r _ a
  exact ⟨_,z₀,l⟩

theorem cf_reader (sys : System V P L T D₀ φ₀ ψ₀)
    (j : V.mem J V.omegaTwo) (cf : V.Cofinality V.omegaOne J) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (τ : V.obj) (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    ∃ a R, V.mem a J ∧ Cut V P a R ∧
      ∃ A b π d r v, Reader M A b π τ d r v ∧ Hits V M.carrier M.edges A G ∧
        Stream V b G = Stream V b (segment V G R) := by
  obtain ⟨T,u⟩ := Cross.digits M V.omega τ
  obtain ⟨f,_,S,s⟩ := schedule V M.carrier M.edges T
  obtain ⟨A,c,n,y,z,h⟩ := all_readers sys (.inl j) k M S s.2.2.1 g
  obtain ⟨B,e⟩ := V.cut A (V.env J) (fun s => V.mem (s 0) (s 1)) (by int16410)
  obtain ⟨a,i,d⟩ := bounded_cf cf (ord_mem V.laws.omegaTwo_spec.1.1 j)
    (S := B) (fun _ h => ((e _).mp h).2) (trans (sub_bound (fun _ h => ((e _).mp h).1)) c)
  obtain ⟨R,l⟩ := cut_exists V P a
  obtain ⟨b,b₀,b₁⟩ := onto_of_small c ⟨_,n⟩
  obtain ⟨_,_,_,_,w⟩ := reader M u s y b₀ b₁
  refine ⟨_,_,i,l,_,_,_,_,_,_,w,h,?_⟩
  ext x
  refine ⟨fun m => ⟨m.1,m.2,?_⟩,fun m => ⟨m.1,m.2.1⟩⟩
  have q : V.mem (V.app b x) Q := g.valid _ m.2
  obtain ⟨p,r⟩ := (k _).mp q
  exact (l _).mpr ⟨p,fun _ a => d _ ((e _).mpr ⟨z _ _ p (b₀.2 _ m.1).1 a,r _ a⟩)⟩

end IU13B2.Dyadic.InternalTree.Rise
