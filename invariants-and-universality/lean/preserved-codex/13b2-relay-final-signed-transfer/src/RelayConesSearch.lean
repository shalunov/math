import RelayConesFinite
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
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem StrongSection.paths (s : StrongSection V U H π (l.map coreCut))
    (j : ∀ φ ∈ searchRequests, φ ∈ l) : PathOps V H := by
  have h := s.basic.1
  refine ⟨⟨s.basis,s.columns j,h.product,fun x _ => s.finite_family x,?_,?_⟩,?_,?_⟩
  · intro B X S a f d r x u m n t
    exact s.accept (ciNode 1 2 3 4 5 6 0) (j _ (by simp [searchRequests])) _ r
      (push V.omega (push X (push S (push a (push f (V.env d))))))
      (in_push _ (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => t) n) m) u) x) h.omega)
  · intro T i
    apply cell_cut (J := fun V _ r => InternalTree.Step V (r 1) (r 0)) h i i _ (V.env T) (fun _ => i)
    exact s.accept (ciCell (ciStep 1 0)) (j _ (by simp [searchRequests]))
  · intro X T L m i a
    obtain ⟨Y,n,t⟩ := s.accept (ciTrails 1 2 3 0) (j _ (by simp [searchRequests]))
      _ m (push V.omega (push T (V.env L))) (in_push _ (in_push _ (fun _ => a) i) h.omega)
    exact ⟨Y,n,fun _ => (t _).trans (and_congr Iff.rfl trails_exact)⟩
  intro Y i
  apply cell_cut (J := fun V _ r => Append V (r 1) (r 0)) h i i _ (V.env Y) (fun _ => i)
  exact s.accept (ciCell (ciAppend 1 0)) (j _ (by simp [searchRequests]))

theorem StrongSection.packet (s : StrongSection V U H π (l.map coreCut))
    (j : ∀ φ ∈ searchRequests, φ ∈ l) : reflectsPackets V H := by
  have o := s.paths j
  refine ⟨o,s.stages,fun W => ?_⟩
  obtain ⟨X,P,r,_⟩ := s.first
  obtain ⟨S,K,Q,k,i,p,m,q,n,c⟩ := s.stages.2 W
  exact ⟨_,_,_,_,_,r,k,i,p,m,q,n,c,fun _ _ a y z => same_candidate o r k i q a y z⟩

end IU13B2.Dyadic.InternalTree.Loom
